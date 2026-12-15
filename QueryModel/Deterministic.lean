module

public import Mathlib

/-!
# The Deterministic Query Model

Formal definitions for `QueryModel/deterministic.md`.  Only definitions are given here;
the lemmas (1-3) and Proposition 4 of the markdown file are deliberately *not* stated or
proved yet.

## Design choices

* `Fin n` plays the role of `[n]`; an input `x ∈ {0,1}ⁿ` is `Fin n → Bool`.
* A *state* (a partial function `[n] ⇀ {0,1}`) is `Fin n → Option Bool`
  (`none` = not remembered).  This representation is a `Fintype` and has decidable
  equality, and `dom S` is a `Finset`.
* The infinite run of an algorithm is represented as a total sequence `ℕ → State n` that
  becomes constant once the algorithm halts (the successor of a halting action is the
  state itself).  The halting time, output and all counters are then read off this
  sequence, so that the "trace" of the markdown file is exactly the prefix
  `S₀, …, S_T` (or the whole sequence when the algorithm never halts).
* `⊥` (non-termination) is `none : Option Bool`; infinite counters live in `ℕ∞`.
* Resource names follow the markdown: `qry`, `fgt`, `tim`, `wid`.
-/

@[expose] public section

open scoped ENat

namespace QueryModel.Deterministic

variable {n : ℕ}

/-! ## 0. Conventions -/

/-- An input `x ∈ {0,1}ⁿ`, indexed `x₀, …, x_{n-1}`. -/
abbrev Input (n : ℕ) := Fin n → Bool

/-- The length-`n` slice `Lₙ = L ∩ {0,1}ⁿ` of a language, as a set of inputs. -/
def langSlice (L : Language Bool) (n : ℕ) : Set (Input n) :=
  {x | List.ofFn x ∈ L}

/-! ## 1. Objects -/

/-! ### States -/

/-- A state on `n` bits: a partial function `[n] ⇀ {0,1}`
(`S i = none` means `i ∉ dom S`). -/
abbrev State (n : ℕ) := Fin n → Option Bool

namespace State

/-- The empty state `∅`. -/
def empty : State n := fun _ => none

/-- `dom S`, the set of remembered positions. -/
def dom (S : State n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (S i).isSome

/-- `|S| = |dom S|`. -/
def size (S : State n) : ℕ := S.dom.card

/-- `Σₙ^{≤ s} = {S : |S| ≤ s}`. -/
def statesLE (n s : ℕ) : Set (State n) := {S | S.size ≤ s}

/-- `Σₙ = Σₙ^{≤ n}`. -/
def states (n : ℕ) : Set (State n) := statesLE n n

/-- An input `x` is *consistent* with `S` (`x ⊨ S`) iff `xᵢ = S(i)` for all `i ∈ dom S`. -/
def Consistent (x : Input n) (S : State n) : Prop :=
  ∀ i ∈ S.dom, S i = some (x i)

end State

/-! ### Actions -/

/-- `Actₙ`: query a bit, forget a bit, accept, or reject. -/
inductive Action (n : ℕ) where
  | query (i : Fin n)
  | forget (i : Fin n)
  | accept
  | reject
  deriving DecidableEq

namespace Action

/-- `a ∈ Actₙ(S)`: `query i` needs `i ∉ dom S`, `forget i` needs `i ∈ dom S`,
and `accept`/`reject` are always applicable. -/
def Applicable (S : State n) : Action n → Prop
  | query i => i ∉ S.dom
  | forget i => i ∈ S.dom
  | accept => True
  | reject => True

/-- The set `Actₙ(S)` of actions applicable at `S`. -/
def applicable (S : State n) : Set (Action n) := {a | a.Applicable S}

/-- Halting actions: `accept` and `reject`. -/
def isHalting : Action n → Bool
  | accept => true
  | reject => true
  | _ => false

/-- Query actions. -/
def isQuery : Action n → Bool
  | query _ => true
  | _ => false

/-- Forget actions. -/
def isForget : Action n → Bool
  | forget _ => true
  | _ => false

/-- The successor `a ·ₓ S`.
`query i ·ₓ S = S ∪ {(i, xᵢ)}`, `forget i ·ₓ S = S ↾ (dom S \ {i})`.
For the halting actions (where the successor is not defined in the markdown) we return
`S` itself, so that a run stays constant after halting. -/
def step (x : Input n) (S : State n) : Action n → State n
  | query i => Function.update S i (some (x i))
  | forget i => Function.update S i none
  | accept => S
  | reject => S

end Action

/-! ## 2. Deterministic algorithms -/

/-- An algorithm on `n` bits: a function `δₙ : Σₙ → Actₙ` with `δₙ(S) ∈ Actₙ(S)`. -/
structure Algorithm (n : ℕ) where
  /-- The transition function `δₙ`. -/
  act : State n → Action n
  /-- `δₙ(S) ∈ Actₙ(S)` for all `S`. -/
  applicable : ∀ S, (act S).Applicable S

/-- A family of algorithms `A = (δₙ)ₙ`. -/
abbrev Family := (n : ℕ) → Algorithm n

/-- Injective encoding of actions into `ℕ` (used only to phrase uniformity). -/
def Action.encode : Action n → ℕ
  | .query i => 4 * i.val
  | .forget i => 4 * i.val + 1
  | .accept => 2
  | .reject => 3

/-- Decode a state on `n` bits from a list of its entries (missing entries are `none`). -/
def State.ofList (n : ℕ) (l : List (Option Bool)) : State n :=
  fun i => l.getD i.val none

/-- A family is *uniform* iff `(n, S) ↦ δₙ(S)` is computable, where a state is given as
the list of its `n` entries and an action is given by its `ℕ`-encoding. -/
def Family.Uniform (A : Family) : Prop :=
  Computable₂ fun (n : ℕ) (l : List (Option Bool)) =>
    ((A n).act (State.ofList n l)).encode

/-! ### Running an algorithm -/

namespace Algorithm

variable (δ : Algorithm n) (x : Input n)

/-- The states `S₀, S₁, …` of the run of `δ` on `x`:
`S₀ = ∅` and `S_{t+1} = δ(S_t) ·ₓ S_t`.  After the algorithm halts the sequence is
constant; the genuine trace is the prefix up to `haltTime` (or the whole sequence). -/
def state : ℕ → State n
  | 0 => State.empty
  | t + 1 => Action.step x (state t) (δ.act (state t))

/-- The halting time `T`: the least `t` with `δ(S_t) ∈ {accept, reject}`, or `none` if
there is none (infinite trace). -/
noncomputable def haltTime : Option ℕ :=
  open Classical in
  if h : ∃ t, (δ.act (δ.state x t)).isHalting = true then some (Nat.find h) else none

/-- `δ` halts on `x`. -/
def Halts : Prop := (δ.haltTime x).isSome

/-- The output `δ(x)`: `some true` (=1) if the trace ends in accept, `some false` (=0) if
it ends in reject, and `none` (=⊥) if the trace is infinite. -/
noncomputable def output : Option Bool :=
  match δ.haltTime x with
  | none => none
  | some t =>
    match δ.act (δ.state x t) with
    | Action.accept => some true
    | _ => some false

/-- The length of the trace as an extended natural: `T` if finite, `∞` otherwise. -/
noncomputable def horizon : ℕ∞ :=
  match δ.haltTime x with
  | none => ⊤
  | some t => (t : ℕ∞)

/-! #### Counters `δ(x).tim`, `δ(x).qry`, `δ(x).fgt`, `δ(x).wid` -/

/-- `δ(x).tim`: the number of steps (`T`, or `∞`). -/
noncomputable def tim : ℕ∞ := δ.horizon x

/-- `δ(x).qry`: the number of steps `t < T` at which `δ(S_t)` is a query. -/
noncomputable def qry : ℕ∞ :=
  {t : ℕ | (t : ℕ∞) < δ.horizon x ∧ (δ.act (δ.state x t)).isQuery = true}.encard

/-- `δ(x).fgt`: the number of steps `t < T` at which `δ(S_t)` is a forget. -/
noncomputable def fgt : ℕ∞ :=
  {t : ℕ | (t : ℕ∞) < δ.horizon x ∧ (δ.act (δ.state x t)).isForget = true}.encard

/-- `δ(x).wid = sup_t |S_t|` (always `≤ n`, so a natural number). -/
noncomputable def wid : ℕ := ⨆ t, (δ.state x t).size

end Algorithm

/-! ## 3. Correctness -/

/-- `decides δ Lₙ`: `δ(x) = 𝟙[x ∈ L]` for every `x ∈ {0,1}ⁿ`
(it must answer correctly *and* halt). -/
def Algorithm.Decides (δ : Algorithm n) (Ln : Set (Input n)) : Prop :=
  ∀ x : Input n,
    (x ∈ Ln → δ.output x = some true) ∧ (x ∉ Ln → δ.output x = some false)

/-- `decides (A, L)`: each `δₙ` decides `Lₙ`. -/
def Family.Decides (A : Family) (L : Language Bool) : Prop :=
  ∀ n, (A n).Decides (langSlice L n)

/-! ## 4. Complexity measures -/

namespace Algorithm

variable (δ : Algorithm n)

/-- Query complexity `D^qry(δ) = max_x δ(x).qry`. -/
noncomputable def Dqry : ℕ∞ := ⨆ x : Input n, δ.qry x

/-- Forget complexity `D^fgt(δ) = max_x δ(x).fgt`. -/
noncomputable def Dfgt : ℕ∞ := ⨆ x : Input n, δ.fgt x

/-- Time complexity `D^tim(δ) = max_x δ(x).tim`. -/
noncomputable def Dtim : ℕ∞ := ⨆ x : Input n, δ.tim x

/-- Width `D^wid(δ) = max_x δ(x).wid = max_x sup_t |S_t|`. -/
noncomputable def Dwid : ℕ := ⨆ x : Input n, δ.wid x

/-- `δ` is `s`-bounded iff `D^wid(δ) ≤ s`. -/
def IsBounded (s : ℕ) : Prop := δ.Dwid ≤ s

end Algorithm

/-- The three resources that can be minimised: queries, forgets, time. -/
inductive Resource
  | qry
  | fgt
  | tim

/-- The measure `D^res(δ)` of an algorithm for a resource. -/
noncomputable def Resource.cost : Resource → Algorithm n → ℕ∞
  | .qry, δ => δ.Dqry
  | .fgt, δ => δ.Dfgt
  | .tim, δ => δ.Dtim

/-- `D^res_s(L)(n) = min { D^res(δ) : decides(δ, Lₙ), D^wid(δ) ≤ s } ∈ ℕ ∪ {∞}`,
with `min ∅ = ∞` (the infimum in `ℕ∞` of an empty family is `⊤`). -/
noncomputable def Dres (r : Resource) (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ :=
  ⨅ δ : {δ : Algorithm n // δ.Decides (langSlice L n) ∧ δ.IsBounded s}, r.cost δ.val

/-- Width-bounded query complexity `D^qry_s(L)(n)`: the query/width tradeoff curve. -/
noncomputable def Dqry_s (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ := Dres .qry s L n

/-- Width-bounded forget complexity `D^fgt_s(L)(n)`. -/
noncomputable def Dfgt_s (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ := Dres .fgt s L n

/-- Width-bounded time complexity `D^tim_s(L)(n)`. -/
noncomputable def Dtim_s (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ := Dres .tim s L n

/-- Unrestricted versions: `D^res(L)(n) = D^res_n(L)(n)`. -/
noncomputable def DresFree (r : Resource) (L : Language Bool) (n : ℕ) : ℕ∞ :=
  Dres r n L n

/-- `D^qry(L)(n)`. -/
noncomputable def DqryL (L : Language Bool) (n : ℕ) : ℕ∞ := DresFree .qry L n

/-- `D^fgt(L)(n)`. -/
noncomputable def DfgtL (L : Language Bool) (n : ℕ) : ℕ∞ := DresFree .fgt L n

/-- `D^tim(L)(n)`. -/
noncomputable def DtimL (L : Language Bool) (n : ℕ) : ℕ∞ := DresFree .tim L n

/-- Width of a language: `D^wid(L)(n) = min { D^wid(δ) : decides(δ, Lₙ) }`
(valued in `ℕ∞`, so that it is `∞` if no algorithm decides `Lₙ`). -/
noncomputable def DwidL (L : Language Bool) (n : ℕ) : ℕ∞ :=
  ⨅ δ : {δ : Algorithm n // δ.Decides (langSlice L n)}, (δ.val.Dwid : ℕ∞)

/-! ## Relation to standard query complexity: decision trees -/

/-- (Binary) decision trees on `n` variables. -/
inductive DecisionTree (n : ℕ) where
  /-- A leaf labelled with an output bit. -/
  | leaf (b : Bool)
  /-- A node querying `xᵢ`; `lo` is followed if `xᵢ = false`, `hi` if `xᵢ = true`. -/
  | node (i : Fin n) (lo hi : DecisionTree n)

namespace DecisionTree

/-- Evaluation of a decision tree on an input. -/
def eval (x : Input n) : DecisionTree n → Bool
  | leaf b => b
  | node i lo hi => if x i then hi.eval x else lo.eval x

/-- Depth of a decision tree. -/
def depth : DecisionTree n → ℕ
  | leaf _ => 0
  | node _ lo hi => max lo.depth hi.depth + 1

/-- The tree computes the indicator function of `Ln`. -/
def Computes (T : DecisionTree n) (Ln : Set (Input n)) : Prop :=
  ∀ x, T.eval x = true ↔ x ∈ Ln

end DecisionTree

/-- Usual deterministic decision-tree complexity `DT(Lₙ)`: the least depth of a decision
tree computing `Lₙ`. -/
noncomputable def DT (Ln : Set (Input n)) : ℕ :=
  sInf {d | ∃ T : DecisionTree n, T.Computes Ln ∧ T.depth = d}

end QueryModel.Deterministic
