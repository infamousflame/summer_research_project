module

public import QueryModel.Deterministic

/-!
# The Nondeterministic Query Model

Formal definitions for `QueryModel/nondeterministic.md`.  Only definitions are given here;
the lemmas and propositions of the markdown file are deliberately *not* stated or proved.
The only proofs are those needed to build the structures `Algorithm` and `Run`.

## Design choices

* Inputs, states, actions and resources are reused from `QueryModel.Deterministic`.
* `Δₙ(S)` is a `Finset (Action n)`, bundled with its nonemptiness and applicability.
* As in the deterministic file, a run is a total sequence that becomes constant once it
  halts.  A run is determined by its sequence of actions `ℕ → Action n` (the states are
  computed from it); after the first halting action, that action is repeated forever, so
  that each run of the markdown file has exactly one representative.
* Acceptance is a proposition (`Algorithm.Accepts`); there is no `⊥`.
* Counters and measures live in `ℕ∞`, so that `min ∅ = ∞` and `max ∅ = 0` are the
  infimum and supremum of an empty family.  This includes width.
-/

@[expose] public section

open scoped ENat

namespace QueryModel.Nondeterministic

open QueryModel.Deterministic (Input State Action Resource langSlice)

variable {n : ℕ}

/-! ## 2. Nondeterministic algorithms -/

/-- An algorithm on `n` bits: a function `Δₙ : Σₙ → 𝒫⁺(Actₙ)` with `Δₙ(S) ⊆ Actₙ(S)`. -/
structure Algorithm (n : ℕ) where
  /-- The transition function `Δₙ`. -/
  acts : State n → Finset (Action n)
  /-- `Δₙ(S)` is nonempty. -/
  nonempty : ∀ S, (acts S).Nonempty
  /-- `Δₙ(S) ⊆ Actₙ(S)` for all `S`. -/
  applicable : ∀ S, ∀ a ∈ acts S, a.Applicable S

/-- A family of algorithms `A = (Δₙ)ₙ`. -/
abbrev Family := (n : ℕ) → Algorithm n

/-- A family is *uniform* iff `(n, S) ↦ Δₙ(S)` is computable, where a state is given as
the list of its `n` entries and a set of actions as the sorted list of their
`ℕ`-encodings. -/
def Family.Uniform (A : Family) : Prop :=
  Computable₂ fun (n : ℕ) (l : List (Option Bool)) =>
    (((A n).acts (State.ofList n l)).image Action.encode).sort (· ≤ ·)

/-- A deterministic algorithm `δₙ`, seen as the algorithm `S ↦ {δₙ(S)}`. -/
def Algorithm.ofDeterministic (δ : Deterministic.Algorithm n) : Algorithm n where
  acts S := {δ.act S}
  nonempty _ := Finset.singleton_nonempty _
  applicable S a ha := by
    rw [Finset.mem_singleton] at ha
    exact ha ▸ δ.applicable S

/-! ### Running an algorithm -/

/-- The states `S₀, S₁, …` produced on `x` by a sequence of actions:
`S₀ = ∅` and `S_{t+1} = a_t ·ₓ S_t`. -/
def stateSeq (x : Input n) (a : ℕ → Action n) : ℕ → State n
  | 0 => State.empty
  | t + 1 => Action.step x (stateSeq x a t) (a t)

/-- A run of `Δ` on `x`. -/
structure Run (Δ : Algorithm n) (x : Input n) where
  /-- The actions `a₀, a₁, …`. -/
  act : ℕ → Action n
  /-- `a_t ∈ Δ(S_t)`. -/
  mem : ∀ t, act t ∈ Δ.acts (stateSeq x act t)
  /-- A halting action is repeated forever. -/
  stays : ∀ t, (act t).isHalting = true → act (t + 1) = act t

namespace Run

variable {Δ : Algorithm n} {x : Input n} (ρ : Run Δ x)

/-- The state `S_t` of the run. -/
def state (t : ℕ) : State n := stateSeq x ρ.act t

/-- The halting time `T`: the least `t` with `a_t ∈ {accept, reject}`, or `none` if the
run is infinite. -/
noncomputable def haltTime : Option ℕ :=
  open Classical in
  if h : ∃ t, (ρ.act t).isHalting = true then some (Nat.find h) else none

/-- `ρ` is accepting: it is finite and ends in accept.  (By `stays`, `accept` occurs
somewhere in the sequence exactly when it is the first halting action.) -/
def Accepting : Prop := ∃ t, ρ.act t = Action.accept

/-- The length of the run as an extended natural: `T` if finite, `∞` otherwise. -/
noncomputable def horizon : ℕ∞ :=
  match ρ.haltTime with
  | none => ⊤
  | some t => (t : ℕ∞)

/-! #### Run counters `ρ.tim`, `ρ.qry`, `ρ.fgt`, `ρ.wid` -/

/-- `ρ.tim`: the number of steps (`T`, or `∞`). -/
noncomputable def tim : ℕ∞ := ρ.horizon

/-- `ρ.qry`: the number of steps `t < T` at which `a_t` is a query. -/
noncomputable def qry : ℕ∞ :=
  {t : ℕ | (t : ℕ∞) < ρ.horizon ∧ (ρ.act t).isQuery = true}.encard

/-- `ρ.fgt`: the number of steps `t < T` at which `a_t` is a forget. -/
noncomputable def fgt : ℕ∞ :=
  {t : ℕ | (t : ℕ∞) < ρ.horizon ∧ (ρ.act t).isForget = true}.encard

/-- `ρ.wid = max_t |S_t|`. -/
noncomputable def wid : ℕ := ⨆ t, (ρ.state t).size

/-- The run certificate `κ(ρ) = ⋃ₜ S_t`: each position takes its value from the first
state that remembers it.  (On a single input all states agree, by Lemma 1.) -/
noncomputable def certificate : State n := fun i =>
  open Classical in
  if h : ∃ t, (ρ.state t i).isSome = true then ρ.state (Nat.find h) i else none

end Run

namespace Algorithm

variable (Δ : Algorithm n) (x : Input n)

/-- `Δ(x) = 1`: there is an accepting run of `Δ` on `x`. -/
def Accepts : Prop := ∃ ρ : Run Δ x, ρ.Accepting

/-- The output `Δ(x) ∈ {0,1}`. -/
noncomputable def output : Bool :=
  open Classical in decide (Δ.Accepts x)

/-! #### Input counters: minima over accepting runs -/

/-- `Δ(x).qry`. -/
noncomputable def qry : ℕ∞ := ⨅ ρ : {ρ : Run Δ x // ρ.Accepting}, ρ.val.qry

/-- `Δ(x).fgt`. -/
noncomputable def fgt : ℕ∞ := ⨅ ρ : {ρ : Run Δ x // ρ.Accepting}, ρ.val.fgt

/-- `Δ(x).tim`. -/
noncomputable def tim : ℕ∞ := ⨅ ρ : {ρ : Run Δ x // ρ.Accepting}, ρ.val.tim

/-- `Δ(x).wid`. -/
noncomputable def wid : ℕ∞ := ⨅ ρ : {ρ : Run Δ x // ρ.Accepting}, (ρ.val.wid : ℕ∞)

end Algorithm

/-! ## 3. Correctness -/

/-- *Completeness*: every `x ∈ Lₙ` has an accepting run. -/
def Algorithm.Complete (Δ : Algorithm n) (Ln : Set (Input n)) : Prop :=
  ∀ x ∈ Ln, Δ.Accepts x

/-- *Soundness*: no `x ∉ Lₙ` has an accepting run. -/
def Algorithm.Sound (Δ : Algorithm n) (Ln : Set (Input n)) : Prop :=
  ∀ x ∉ Ln, ¬ Δ.Accepts x

/-- `decides Δ Lₙ`: `Δ` is complete and sound for `Lₙ`. -/
def Algorithm.Decides (Δ : Algorithm n) (Ln : Set (Input n)) : Prop :=
  Δ.Complete Ln ∧ Δ.Sound Ln

/-- `decides (A, L)`: each `Δₙ` decides `Lₙ`. -/
def Family.Decides (A : Family) (L : Language Bool) : Prop :=
  ∀ n, (A n).Decides (langSlice L n)

/-! ## 4. Complexity measures -/

namespace Algorithm

variable (Δ : Algorithm n)

/-- Query complexity `N^qry(Δ) = max_x Δ(x).qry`, over accepted `x`. -/
noncomputable def Nqry : ℕ∞ := ⨆ x : {x // Δ.Accepts x}, Δ.qry x.val

/-- Forget complexity `N^fgt(Δ)`. -/
noncomputable def Nfgt : ℕ∞ := ⨆ x : {x // Δ.Accepts x}, Δ.fgt x.val

/-- Time complexity `N^tim(Δ)`. -/
noncomputable def Ntim : ℕ∞ := ⨆ x : {x // Δ.Accepts x}, Δ.tim x.val

/-- Width `N^wid(Δ)`. -/
noncomputable def Nwid : ℕ∞ := ⨆ x : {x // Δ.Accepts x}, Δ.wid x.val

/-! ### Width-bounded complexity -/

/-- `Δ` is `s`-bounded iff every state of *every* run on every input has size `≤ s`. -/
def IsBounded (s : ℕ) : Prop :=
  ∀ (x : Input n) (ρ : Run Δ x) (t : ℕ), (ρ.state t).size ≤ s

/-- The actions kept by pruning: no queries at states of size `≥ s`. -/
def prunedActs (s : ℕ) (S : State n) : Finset (Action n) :=
  (Δ.acts S).filter fun a => s ≤ S.size → a.isQuery = false

/-- The pruned algorithm `Δ^{≤ s}` of Lemma 5; `reject` if no action remains. -/
def prune (s : ℕ) : Algorithm n where
  acts S := if (Δ.prunedActs s S).Nonempty then Δ.prunedActs s S else {Action.reject}
  nonempty S := by
    split
    · assumption
    · exact Finset.singleton_nonempty _
  applicable S a ha := by
    split at ha
    · exact Δ.applicable S a (Finset.mem_filter.mp ha).1
    · rw [Finset.mem_singleton] at ha
      subst ha
      trivial

end Algorithm

/-- The measure `N^res(Δ)` of an algorithm for a resource. -/
noncomputable def cost : Resource → Algorithm n → ℕ∞
  | .qry, Δ => Δ.Nqry
  | .fgt, Δ => Δ.Nfgt
  | .tim, Δ => Δ.Ntim

/-- `N^res_s(L)(n) = min { N^res(Δ) : decides(Δ, Lₙ), Δ is s-bounded } ∈ ℕ ∪ {∞}`. -/
noncomputable def Nres (r : Resource) (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ :=
  ⨅ Δ : {Δ : Algorithm n // Δ.Decides (langSlice L n) ∧ Δ.IsBounded s}, cost r Δ.val

/-- Width-bounded query complexity `N^qry_s(L)(n)`: the query/width tradeoff curve. -/
noncomputable def Nqry_s (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ := Nres .qry s L n

/-- Width-bounded forget complexity `N^fgt_s(L)(n)`. -/
noncomputable def Nfgt_s (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ := Nres .fgt s L n

/-- Width-bounded time complexity `N^tim_s(L)(n)`. -/
noncomputable def Ntim_s (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ := Nres .tim s L n

/-- Unrestricted versions: `N^res(L)(n) = N^res_n(L)(n)`. -/
noncomputable def NresFree (r : Resource) (L : Language Bool) (n : ℕ) : ℕ∞ :=
  Nres r n L n

/-- `N^qry(L)(n)`. -/
noncomputable def NqryL (L : Language Bool) (n : ℕ) : ℕ∞ := NresFree .qry L n

/-- `N^fgt(L)(n)`. -/
noncomputable def NfgtL (L : Language Bool) (n : ℕ) : ℕ∞ := NresFree .fgt L n

/-- `N^tim(L)(n)`. -/
noncomputable def NtimL (L : Language Bool) (n : ℕ) : ℕ∞ := NresFree .tim L n

/-- Width of a language: `N^wid(L)(n) = min { N^wid(Δ) : decides(Δ, Lₙ) }`. -/
noncomputable def NwidL (L : Language Bool) (n : ℕ) : ℕ∞ :=
  ⨅ Δ : {Δ : Algorithm n // Δ.Decides (langSlice L n)}, Δ.val.Nwid

/-! ### Two-sided complexity -/

/-- `C^res_s(L)(n) = max { N^res_s(L)(n), N^res_s(Lᶜ)(n) }`. -/
noncomputable def Cres (r : Resource) (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ :=
  max (Nres r s L n) (Nres r s Lᶜ n)

/-- `C^qry_s(L)(n)`. -/
noncomputable def Cqry_s (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ := Cres .qry s L n

/-- `C^fgt_s(L)(n)`. -/
noncomputable def Cfgt_s (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ := Cres .fgt s L n

/-- `C^tim_s(L)(n)`. -/
noncomputable def Ctim_s (s : ℕ) (L : Language Bool) (n : ℕ) : ℕ∞ := Cres .tim s L n

/-- `C^qry(L)(n)`. -/
noncomputable def CqryL (L : Language Bool) (n : ℕ) : ℕ∞ := Cres .qry n L n

/-- `C^fgt(L)(n)`. -/
noncomputable def CfgtL (L : Language Bool) (n : ℕ) : ℕ∞ := Cres .fgt n L n

/-- `C^tim(L)(n)`. -/
noncomputable def CtimL (L : Language Bool) (n : ℕ) : ℕ∞ := Cres .tim n L n

/-- `C^wid(L)(n) = max { N^wid(L)(n), N^wid(Lᶜ)(n) }`. -/
noncomputable def CwidL (L : Language Bool) (n : ℕ) : ℕ∞ :=
  max (NwidL L n) (NwidL Lᶜ n)

/-! ## Relation to standard certificate complexity -/

/-- `σ` is a 1-certificate for `Lₙ`: every `y ⊨ σ` lies in `Lₙ`. -/
def IsOneCertificate (Ln : Set (Input n)) (σ : State n) : Prop :=
  ∀ y, State.Consistent y σ → y ∈ Ln

/-- `σ` is a 0-certificate for `Lₙ`: a 1-certificate for the complement. -/
def IsZeroCertificate (Ln : Set (Input n)) (σ : State n) : Prop :=
  IsOneCertificate Lnᶜ σ

/-- `σ` is a certificate for `x`: consistent with `x`, and every `y ⊨ σ` agrees with `x`
on membership in `Lₙ`. -/
def IsCertificateFor (Ln : Set (Input n)) (x : Input n) (σ : State n) : Prop :=
  State.Consistent x σ ∧ ∀ y, State.Consistent y σ → (y ∈ Ln ↔ x ∈ Ln)

/-- `C_x(Lₙ)`: the least size of a certificate for `x`. -/
noncomputable def certAt (Ln : Set (Input n)) (x : Input n) : ℕ :=
  sInf {k | ∃ σ : State n, IsCertificateFor Ln x σ ∧ σ.size = k}

/-- `C₁(Lₙ) = max_{x ∈ Lₙ} C_x(Lₙ)`. -/
noncomputable def cert1 (Ln : Set (Input n)) : ℕ :=
  open Classical in (Finset.univ.filter fun x => x ∈ Ln).sup (certAt Ln)

/-- `C₀(Lₙ) = max_{x ∉ Lₙ} C_x(Lₙ)`. -/
noncomputable def cert0 (Ln : Set (Input n)) : ℕ :=
  open Classical in (Finset.univ.filter fun x => x ∉ Ln).sup (certAt Ln)

/-- Certificate complexity `C(Lₙ) = max { C₀(Lₙ), C₁(Lₙ) }`. -/
noncomputable def cert (Ln : Set (Input n)) : ℕ :=
  max (cert0 Ln) (cert1 Ln)

end QueryModel.Nondeterministic
