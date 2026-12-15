import QueryModel.Deterministic

/-!
# Proofs for the Deterministic Query Model

Statements from `QueryModel/deterministic.md`, for the definitions in
`QueryModel/Deterministic.lean`.

* Lemma 1: `Algorithm.lemma1`.
* Lemma 2: `Algorithm.lemma2_iff`, `Algorithm.lemma2_distinct`.  A halted run is
  constant in Lean, so "occurs twice in the trace" is phrased as `s < t ≤ horizon`.
* Lemma 3: `Algorithm.lemma3`, `Algorithm.lemma3_qry`.
* §4 bullets: `Algorithm.Dwid_le`, `Algorithm.tim_eq_qry_add_fgt`,
  `Algorithm.Dtim_le_Dqry_add_Dfgt`.
* Tradeoff curve: `Dqry_s_antitone`, `Dqry_s_eq_top`, `prop4_3`.
* Proposition 4: `prop4_1`, `prop4_2`, `prop4_3`, `prop4_4`.
-/

open scoped ENat

namespace QueryModel.Deterministic

variable {n : ℕ}

/-! ## Facts about states -/

namespace State

theorem mem_dom {S : State n} {i : Fin n} : i ∈ S.dom ↔ S i ≠ none := by
  unfold State.dom
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : S i <;> simp

theorem dom_update_some (S : State n) (i : Fin n) (b : Bool) :
    State.dom (Function.update S i (some b)) = insert i S.dom := by
  ext j
  simp only [mem_dom, Finset.mem_insert]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

theorem dom_update_none (S : State n) (i : Fin n) :
    State.dom (Function.update S i none) = S.dom.erase i := by
  ext j
  simp only [mem_dom, Finset.mem_erase]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

theorem size_update_some (S : State n) (i : Fin n) (b : Bool) (hi : i ∉ S.dom) :
    State.size (Function.update S i (some b)) = S.size + 1 := by
  unfold State.size
  rw [dom_update_some]
  exact Finset.card_insert_of_notMem hi

theorem size_update_none (S : State n) (i : Fin n) (hi : i ∈ S.dom) :
    State.size (Function.update S i none) + 1 = S.size := by
  unfold State.size
  rw [dom_update_none]
  exact Finset.card_erase_add_one hi

theorem size_le (S : State n) : S.size ≤ n := by
  change S.dom.card ≤ n
  have h := Finset.card_le_univ S.dom
  simpa using h

/-- A state consistent with `x` is determined by its domain. -/
theorem eq_of_dom_eq {x : Input n} {S S' : State n} (hS : State.Consistent x S)
    (hS' : State.Consistent x S') (h : S.dom = S'.dom) : S = S' := by
  funext i
  by_cases hi : i ∈ S.dom
  · have hi' : i ∈ S'.dom := by rw [← h]; exact hi
    rw [hS i hi, hS' i hi']
  · have hi' : i ∉ S'.dom := by rw [← h]; exact hi
    have h1 : S i = none := by
      by_contra hc
      exact hi (mem_dom.mpr hc)
    have h2 : S' i = none := by
      by_contra hc
      exact hi' (mem_dom.mpr hc)
    rw [h1, h2]

end State

/-! ## Facts about actions -/

namespace Action

@[simp] theorem step_query (x : Input n) (S : State n) (i : Fin n) :
    (Action.query i).step x S = Function.update S i (some (x i)) := rfl

@[simp] theorem step_forget (x : Input n) (S : State n) (i : Fin n) :
    (Action.forget i).step x S = Function.update S i none := rfl

theorem step_of_isHalting (x : Input n) (S : State n) {a : Action n}
    (h : a.isHalting = true) : a.step x S = S := by
  cases a with
  | query i => simp [Action.isHalting] at h
  | forget i => simp [Action.isHalting] at h
  | accept => rfl
  | reject => rfl

theorem step_congr {x x' : Input n} {S : State n} {a : Action n}
    (h : ∀ i, a = Action.query i → x' i = x i) : a.step x' S = a.step x S := by
  cases a with
  | query i =>
    change Function.update S i (some (x' i)) = Function.update S i (some (x i))
    rw [h i rfl]
  | forget i => rfl
  | accept => rfl
  | reject => rfl

theorem consistent_step {x : Input n} {S : State n} {a : Action n}
    (hS : State.Consistent x S) (ha : a.Applicable S) :
    State.Consistent x (a.step x S) := by
  cases a with
  | query i =>
    change State.Consistent x (Function.update S i (some (x i)))
    intro j hj
    rw [State.dom_update_some, Finset.mem_insert] at hj
    rcases eq_or_ne j i with rfl | hne
    · simp
    · have hj' : j ∈ S.dom := hj.resolve_left hne
      rw [Function.update_apply, ite_eq_right hne]
      exact hS j hj'
  | forget i =>
    change State.Consistent x (Function.update S i none)
    intro j hj
    rw [State.dom_update_none, Finset.mem_erase] at hj
    rw [Function.update_apply, ite_eq_right hj.1]
    exact hS j hj.2
  | accept => exact hS
  | reject => exact hS

theorem eq_query_or_forget_of_not_halting {a : Action n} (h : a.isHalting = false) :
    (∃ i, a = Action.query i) ∨ (∃ i, a = Action.forget i) := by
  cases a with
  | query i => exact Or.inl ⟨i, rfl⟩
  | forget i => exact Or.inr ⟨i, rfl⟩
  | accept => simp [Action.isHalting] at h
  | reject => simp [Action.isHalting] at h

theorem isHalting_eq_false_of_isQuery {a : Action n} (h : a.isQuery = true) :
    a.isHalting = false := by
  cases a with
  | query i => rfl
  | forget i => simp [Action.isQuery] at h
  | accept => simp [Action.isQuery] at h
  | reject => simp [Action.isQuery] at h

theorem not_isQuery_and_isForget {a : Action n} (h1 : a.isQuery = true)
    (h2 : a.isForget = true) : False := by
  cases a <;> simp_all [Action.isQuery, Action.isForget]

end Action

/-! ## Basic facts about runs; Lemma 1 -/

namespace Algorithm

theorem state_succ (δ : Algorithm n) (x : Input n) (t : ℕ) :
    δ.state x (t + 1) = Action.step x (δ.state x t) (δ.act (δ.state x t)) := rfl

theorem state_succ_of_halting (δ : Algorithm n) (x : Input n) {t : ℕ}
    (h : (δ.act (δ.state x t)).isHalting = true) : δ.state x (t + 1) = δ.state x t := by
  rw [state_succ, Action.step_of_isHalting _ _ h]

/-- Lemma 1, part 1: every state of a run is consistent with the input. -/
theorem consistent_state (δ : Algorithm n) (x : Input n) (t : ℕ) :
    State.Consistent x (δ.state x t) := by
  induction t with
  | zero =>
    intro i hi
    exact ((State.mem_dom.mp hi) rfl).elim
  | succ t ih =>
    rw [state_succ]
    exact Action.consistent_step ih (δ.applicable _)

/-- Lemma 1, part 2: a query step increases `|S|` by one. -/
theorem size_state_succ_query (δ : Algorithm n) (x : Input n) {t : ℕ} {i : Fin n}
    (h : δ.act (δ.state x t) = Action.query i) :
    (δ.state x (t + 1)).size = (δ.state x t).size + 1 := by
  have happ := δ.applicable (δ.state x t)
  rw [h] at happ
  have hi : i ∉ (δ.state x t).dom := happ
  rw [state_succ, h]
  exact State.size_update_some _ i _ hi

/-- Lemma 1, part 3: a forget step decreases `|S|` by one. -/
theorem size_state_succ_forget (δ : Algorithm n) (x : Input n) {t : ℕ} {i : Fin n}
    (h : δ.act (δ.state x t) = Action.forget i) :
    (δ.state x (t + 1)).size + 1 = (δ.state x t).size := by
  have happ := δ.applicable (δ.state x t)
  rw [h] at happ
  have hi : i ∈ (δ.state x t).dom := happ
  rw [state_succ, h]
  exact State.size_update_none _ i hi

/-- **Lemma 1** (consistency). -/
theorem lemma1 (δ : Algorithm n) (x : Input n) (t : ℕ) :
    State.Consistent x (δ.state x t) ∧
    (∀ i, δ.act (δ.state x t) = Action.query i →
      (δ.state x (t + 1)).size = (δ.state x t).size + 1) ∧
    (∀ i, δ.act (δ.state x t) = Action.forget i →
      (δ.state x (t + 1)).size + 1 = (δ.state x t).size) :=
  ⟨consistent_state δ x t, fun _ h => size_state_succ_query δ x h,
    fun _ h => size_state_succ_forget δ x h⟩

end Algorithm

/-! ## Halting time -/

namespace Algorithm

theorem haltTime_eq_some (δ : Algorithm n) (x : Input n) (T : ℕ) :
    δ.haltTime x = some T ↔
      (δ.act (δ.state x T)).isHalting = true ∧
        ∀ t < T, ¬ (δ.act (δ.state x t)).isHalting = true := by
  classical
  unfold haltTime
  split
  next h =>
    rw [Option.some.injEq, Nat.find_eq_iff]
  next h =>
    constructor
    · intro hc
      cases hc
    · intro hT
      exact (h ⟨T, hT.1⟩).elim

theorem haltTime_eq_none (δ : Algorithm n) (x : Input n) :
    δ.haltTime x = none ↔ ∀ t, ¬ (δ.act (δ.state x t)).isHalting = true := by
  classical
  unfold haltTime
  split
  next h =>
    constructor
    · intro hc
      cases hc
    · intro hn
      obtain ⟨t, ht⟩ := h
      exact (hn t ht).elim
  next h =>
    exact ⟨fun _ t ht => h ⟨t, ht⟩, fun _ => rfl⟩

theorem horizon_of_some {δ : Algorithm n} {x : Input n} {T : ℕ}
    (h : δ.haltTime x = some T) : δ.horizon x = (T : ℕ∞) := by
  unfold horizon
  rw [h]

theorem horizon_of_none {δ : Algorithm n} {x : Input n}
    (h : δ.haltTime x = none) : δ.horizon x = ⊤ := by
  unfold horizon
  rw [h]

theorem not_halting_of_lt_horizon (δ : Algorithm n) (x : Input n) {t : ℕ}
    (ht : (t : ℕ∞) < δ.horizon x) : ¬ (δ.act (δ.state x t)).isHalting = true := by
  cases h : δ.haltTime x with
  | none => exact (haltTime_eq_none δ x).mp h t
  | some T =>
    rw [horizon_of_some h, Nat.cast_lt] at ht
    exact ((haltTime_eq_some δ x T).mp h).2 t ht

/-- Queries only happen strictly before the horizon. -/
theorem lt_horizon_of_isQuery (δ : Algorithm n) (x : Input n) {u : ℕ}
    (hu : (δ.act (δ.state x u)).isQuery = true) : (u : ℕ∞) < δ.horizon x := by
  cases h : δ.haltTime x with
  | none =>
    rw [horizon_of_none h]
    exact ENat.natCast_lt_top u
  | some T =>
    rw [horizon_of_some h, Nat.cast_lt]
    by_contra hc
    have hT := ((haltTime_eq_some δ x T).mp h).1
    have hconst : ∀ k, δ.state x (T + k) = δ.state x T := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← Nat.add_assoc, state_succ, ih, Action.step_of_isHalting _ _ hT]
    have hu' : δ.state x u = δ.state x T := by
      have h1 := hconst (u - T)
      rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt hc)] at h1
    rw [hu'] at hu
    rw [Action.isHalting_eq_false_of_isQuery hu] at hT
    exact Bool.false_ne_true hT

/-! ## Lemma 2 -/

theorem state_add_of_eq (δ : Algorithm n) (x : Input n) {s t : ℕ}
    (h : δ.state x s = δ.state x t) (k : ℕ) : δ.state x (s + k) = δ.state x (t + k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, state_succ, state_succ, ih]

/-- **Lemma 2**, second part: the states of a finite trace are pairwise distinct. -/
theorem lemma2_distinct (δ : Algorithm n) (x : Input n) (h : δ.Halts x) :
    Set.InjOn (δ.state x) {t : ℕ | (t : ℕ∞) ≤ δ.horizon x} := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
  have hmin := (haltTime_eq_some δ x T).mp hT
  have key : ∀ s t, s < t → t ≤ T → δ.state x s ≠ δ.state x t := by
    intro s t hst htT heq
    have h1 := state_add_of_eq δ x heq (T - t)
    rw [Nat.add_sub_cancel' htT] at h1
    exact hmin.2 (s + (T - t)) (by omega) (by rw [h1]; exact hmin.1)
  intro s hs t ht heq
  rw [Set.mem_ofPred_eq, horizon_of_some hT, Nat.cast_le] at hs ht
  rcases lt_trichotomy s t with hlt | he | hlt
  · exact (key s t hlt ht heq).elim
  · exact he
  · exact (key t s hlt hs heq.symm).elim

/-- **Lemma 2**, first part: the trace is infinite iff some state occurs twice in it. -/
theorem lemma2_iff (δ : Algorithm n) (x : Input n) :
    ¬ δ.Halts x ↔
      ∃ s t : ℕ, s < t ∧ (t : ℕ∞) ≤ δ.horizon x ∧ δ.state x s = δ.state x t := by
  constructor
  · intro h
    have hnone : δ.haltTime x = none := by
      cases hh : δ.haltTime x with
      | none => rfl
      | some T => exact (h (by unfold Halts; rw [hh]; rfl)).elim
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (δ.state x)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, b, hlt, by rw [horizon_of_none hnone]; exact le_top, heq⟩
    · exact ⟨b, a, hlt, by rw [horizon_of_none hnone]; exact le_top, heq.symm⟩
  · rintro ⟨s, t, hst, ht, heq⟩ h
    have hs : (s : ℕ∞) ≤ δ.horizon x := le_trans (Nat.cast_le.mpr hst.le) ht
    exact hst.ne (lemma2_distinct δ x h hs ht heq)

/-! ## Counters -/

theorem encard_lt_enat (h : ℕ∞) : {t : ℕ | (t : ℕ∞) < h}.encard = h := by
  induction h using ENat.recTopCoe with
  | top =>
    have : {t : ℕ | (t : ℕ∞) < ⊤} = Set.univ := by
      ext t
      simp
    rw [this, Set.encard_univ]
    exact ENat.card_eq_top_of_infinite
  | coe T =>
    have : {t : ℕ | (t : ℕ∞) < (T : ℕ∞)} = ↑(Finset.range T) := by
      ext t
      simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- `δ(x).tim = δ(x).qry + δ(x).fgt`, for finite and infinite traces. -/
theorem tim_eq_qry_add_fgt (δ : Algorithm n) (x : Input n) :
    δ.tim x = δ.qry x + δ.fgt x := by
  unfold tim qry fgt
  rw [← Set.encard_union_eq]
  · conv_lhs => rw [← encard_lt_enat (δ.horizon x)]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro ht
      have hn := not_halting_of_lt_horizon δ x ht
      rcases Action.eq_query_or_forget_of_not_halting
          (Bool.eq_false_iff.mpr hn) with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨ht, by rw [hi]; rfl⟩
      · exact Or.inr ⟨ht, by rw [hi]; rfl⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  · rw [Set.disjoint_left]
    intro t h1 h2
    exact Action.not_isQuery_and_isForget h1.2 h2.2

theorem qry_le_tim (δ : Algorithm n) (x : Input n) : δ.qry x ≤ δ.tim x := by
  rw [tim_eq_qry_add_fgt]
  exact le_self_add

theorem size_le_wid (δ : Algorithm n) (x : Input n) (t : ℕ) :
    (δ.state x t).size ≤ δ.wid x := by
  refine le_ciSup (f := fun t => (δ.state x t).size) ⟨n, ?_⟩ t
  rintro _ ⟨u, rfl⟩
  exact State.size_le _

theorem wid_le (δ : Algorithm n) (x : Input n) : δ.wid x ≤ n :=
  ciSup_le fun _ => State.size_le _

theorem wid_le_Dwid (δ : Algorithm n) (x : Input n) : δ.wid x ≤ δ.Dwid :=
  le_ciSup (f := fun x => δ.wid x) (Set.finite_range _).bddAbove x

/-- §4: `D^wid(δ) ≤ n`, even for non-halting `δ`. -/
theorem Dwid_le (δ : Algorithm n) : δ.Dwid ≤ n :=
  ciSup_le fun x => wid_le δ x

/-- §4: `D^tim(δ) ≤ D^qry(δ) + D^fgt(δ)`. -/
theorem Dtim_le_Dqry_add_Dfgt (δ : Algorithm n) : δ.Dtim ≤ δ.Dqry + δ.Dfgt := by
  refine iSup_le fun x => ?_
  rw [tim_eq_qry_add_fgt]
  exact add_le_add (le_iSup (fun x => δ.qry x) x) (le_iSup (fun x => δ.fgt x) x)

/-! ## Lemma 3 -/

/-- **Lemma 3** (step bound). -/
theorem lemma3 (δ : Algorithm n) (x : Input n) (h : δ.Halts x) :
    δ.tim x ≤ (((∑ k ∈ Finset.range (δ.wid x + 1), n.choose k) - 1 : ℕ) : ℕ∞) := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
  unfold tim
  rw [horizon_of_some hT, Nat.cast_le]
  let B : Finset (Finset (Fin n)) :=
    (Finset.range (δ.wid x + 1)).biUnion fun k => Finset.univ.powersetCard k
  have hB : B.card = ∑ k ∈ Finset.range (δ.wid x + 1), n.choose k := by
    rw [Finset.card_biUnion]
    · simp [Finset.card_powersetCard]
    · intro a _ b _ hab
      exact Finset.pairwise_disjoint_powersetCard _ hab
  have hle : (Finset.range (T + 1)).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun t => (δ.state x t).dom) ?_ ?_
    · intro t _
      have hw : (δ.state x t).dom.card ≤ δ.wid x := size_le_wid δ x t
      simp only [B, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨_, Nat.lt_succ_of_le hw, Finset.subset_univ _, rfl⟩
    · intro a ha b hb hab
      have hmem : ∀ t ∈ (Finset.range (T + 1) : Set ℕ), (t : ℕ∞) ≤ δ.horizon x := by
        intro t ht
        rw [horizon_of_some hT, Nat.cast_le]
        exact Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      exact lemma2_distinct δ x h (hmem a ha) (hmem b hb)
        (State.eq_of_dom_eq (consistent_state δ x a) (consistent_state δ x b) hab)
  rw [Finset.card_range, hB] at hle
  omega

/-- **Lemma 3**, for queries. -/
theorem lemma3_qry (δ : Algorithm n) (x : Input n) (h : δ.Halts x) :
    δ.qry x ≤ (((∑ k ∈ Finset.range (δ.wid x + 1), n.choose k) - 1 : ℕ) : ℕ∞) :=
  le_trans (qry_le_tim δ x) (lemma3 δ x h)

theorem halts_of_output {δ : Algorithm n} {x : Input n} {b : Bool}
    (h : δ.output x = some b) : δ.Halts x := by
  unfold Halts
  unfold output at h
  cases hh : δ.haltTime x with
  | none =>
    rw [hh] at h
    cases h
  | some T => rfl

theorem halts_of_decides {δ : Algorithm n} {Ln : Set (Input n)} (h : δ.Decides Ln)
    (x : Input n) : δ.Halts x := by
  by_cases hx : x ∈ Ln
  · exact halts_of_output ((h x).1 hx)
  · exact halts_of_output ((h x).2 hx)

theorem output_of_haltTime {δ : Algorithm n} {x : Input n} {T : ℕ}
    (h : δ.haltTime x = some T) :
    δ.output x = some (decide (δ.act (δ.state x T) = Action.accept)) := by
  have hT := ((haltTime_eq_some δ x T).mp h).1
  unfold output
  rw [h]
  dsimp only
  cases ha : δ.act (δ.state x T) with
  | query i => rw [ha] at hT; simp [Action.isHalting] at hT
  | forget i => rw [ha] at hT; simp [Action.isHalting] at hT
  | accept => simp
  | reject => simp

end Algorithm

/-! ## Decision tree → algorithm -/

namespace DecisionTree

/-- Replay the tree on the remembered answers; query the first unknown bit. -/
def act : DecisionTree n → State n → Action n
  | leaf b, _ => if b then Action.accept else Action.reject
  | node i lo hi, S =>
    match S i with
    | none => Action.query i
    | some true => hi.act S
    | some false => lo.act S

/-- The depth of the part of the tree not yet determined by `S`. -/
def rem : DecisionTree n → State n → ℕ
  | leaf _, _ => 0
  | node i lo hi, S =>
    match S i with
    | none => max lo.depth hi.depth + 1
    | some true => hi.rem S
    | some false => lo.rem S

theorem rem_le_depth (T : DecisionTree n) (S : State n) : T.rem S ≤ T.depth := by
  induction T with
  | leaf b => simp [rem, depth]
  | node i lo hi ihlo ihhi =>
    simp only [rem, depth]
    split <;> omega

theorem act_spec (x : Input n) (S : State n) (hS : State.Consistent x S)
    (T : DecisionTree n) :
    (∃ i, T.act S = Action.query i ∧ S i = none) ∨
      T.act S = (if T.eval x then Action.accept else Action.reject) := by
  induction T with
  | leaf b => exact Or.inr rfl
  | node i lo hi ihlo ihhi =>
    cases h : S i with
    | none => exact Or.inl ⟨i, by simp [act, h], h⟩
    | some b =>
      have hi' : i ∈ S.dom := State.mem_dom.mpr (by rw [h]; simp)
      have hx : x i = b := by
        have h1 := hS i hi'
        rw [h] at h1
        exact (Option.some.inj h1).symm
      cases b with
      | true => simpa [act, eval, h, hx] using ihhi
      | false => simpa [act, eval, h, hx] using ihlo

theorem unknown_of_act_eq_query {S : State n} {i : Fin n} (T : DecisionTree n)
    (h : T.act S = Action.query i) : S i = none := by
  induction T with
  | leaf b => cases b <;> simp [act] at h
  | node j lo hi ihlo ihhi =>
    cases hj : S j with
    | none =>
      simp [act, hj] at h
      rw [← h]
      exact hj
    | some c =>
      cases c with
      | true => exact ihhi (by simpa [act, hj] using h)
      | false => exact ihlo (by simpa [act, hj] using h)

theorem rem_update_lt {S : State n} {i : Fin n} (b : Bool) (T : DecisionTree n)
    (h : T.act S = Action.query i) :
    T.rem (Function.update S i (some b)) < T.rem S := by
  induction T with
  | leaf c => cases c <;> simp [act] at h
  | node j lo hi ihlo ihhi =>
    cases hj : S j with
    | none =>
      have hji : j = i := by simpa [act, hj] using h
      subst hji
      have h1 := rem_le_depth hi (Function.update S j (some b))
      have h2 := rem_le_depth lo (Function.update S j (some b))
      cases b <;> simp [rem, hj] <;> omega
    | some c =>
      have hi0 : S i = none := unknown_of_act_eq_query _ h
      have hne : j ≠ i := by
        intro he
        rw [he, hi0] at hj
        cases hj
      cases c with
      | true =>
        have h' : hi.act S = Action.query i := by simpa [act, hj] using h
        simpa [rem, hj, hne] using ihhi h'
      | false =>
        have h' : lo.act S = Action.query i := by simpa [act, hj] using h
        simpa [rem, hj, hne] using ihlo h'

theorem act_applicable (T : DecisionTree n) (S : State n) : (T.act S).Applicable S := by
  cases h : T.act S with
  | query i =>
    change i ∉ S.dom
    rw [State.mem_dom, not_not]
    exact unknown_of_act_eq_query T h
  | forget i =>
    exfalso
    induction T with
    | leaf b => cases b <;> simp [act] at h
    | node j lo hi ihlo ihhi =>
      cases hj : S j with
      | none => simp [act, hj] at h
      | some c =>
        cases c with
        | true => exact ihhi (by simpa [act, hj] using h)
        | false => exact ihlo (by simpa [act, hj] using h)
  | accept => trivial
  | reject => trivial

def toAlgorithm (T : DecisionTree n) : Algorithm n :=
  ⟨T.act, T.act_applicable⟩

theorem size_add_rem_le (T : DecisionTree n) (x : Input n) (t : ℕ) :
    (T.toAlgorithm.state x t).size + T.rem (T.toAlgorithm.state x t) ≤ T.depth := by
  induction t with
  | zero =>
    have h0 : (State.empty : State n).size = 0 := by
      simp [State.size, State.dom, State.empty]
    change (State.empty : State n).size + T.rem State.empty ≤ T.depth
    have h1 := rem_le_depth T State.empty
    omega
  | succ t ih =>
    have hc := Algorithm.consistent_state T.toAlgorithm x t
    rw [Algorithm.state_succ]
    change (Action.step x _ (T.act _)).size + T.rem (Action.step x _ (T.act _)) ≤ _
    rcases act_spec x _ hc T with ⟨i, hi, hnone⟩ | hhalt
    · rw [hi, Action.step_query, State.size_update_some]
      · have := rem_update_lt (x i) T hi
        omega
      · rw [State.mem_dom, not_not]
        exact hnone
    · have : (T.act (T.toAlgorithm.state x t)).isHalting = true := by
        rw [hhalt]
        split <;> rfl
      rw [Action.step_of_isHalting _ _ this]
      exact ih

theorem exists_haltTime (T : DecisionTree n) (x : Input n) :
    ∃ H, T.toAlgorithm.haltTime x = some H ∧ H ≤ T.depth ∧
      T.act (T.toAlgorithm.state x H) =
        (if T.eval x then Action.accept else Action.reject) := by
  cases h : T.toAlgorithm.haltTime x with
  | none =>
    exfalso
    have hn := (Algorithm.haltTime_eq_none _ x).mp h
    have hsize : ∀ t, (T.toAlgorithm.state x t).size = t := by
      intro t
      induction t with
      | zero => simp [Algorithm.state, State.size, State.dom, State.empty]
      | succ t ih =>
        rcases act_spec x _ (Algorithm.consistent_state T.toAlgorithm x t) T with
          ⟨i, hi, _⟩ | hhalt
        · rw [Algorithm.size_state_succ_query T.toAlgorithm x (i := i) hi, ih]
        · refine (hn t ?_).elim
          change (T.act _).isHalting = true
          rw [hhalt]
          split <;> rfl
    have h1 := size_add_rem_le T x (T.depth + 1)
    rw [hsize] at h1
    omega
  | some H =>
    have hH := (Algorithm.haltTime_eq_some _ x H).mp h
    have hquery : ∀ t ≤ H, (T.toAlgorithm.state x t).size = t := by
      intro t
      induction t with
      | zero => intro _; simp [Algorithm.state, State.size, State.dom, State.empty]
      | succ t ih =>
        intro ht
        rcases act_spec x _ (Algorithm.consistent_state T.toAlgorithm x t) T with
          ⟨i, hi, _⟩ | hhalt
        · rw [Algorithm.size_state_succ_query T.toAlgorithm x (i := i) hi,
            ih (by omega)]
        · refine (hH.2 t (by omega) ?_).elim
          change (T.act _).isHalting = true
          rw [hhalt]
          split <;> rfl
    refine ⟨H, rfl, ?_, ?_⟩
    · have h1 := size_add_rem_le T x H
      rw [hquery H le_rfl] at h1
      omega
    · rcases act_spec x _ (Algorithm.consistent_state T.toAlgorithm x H) T with
        ⟨i, hi, _⟩ | hhalt
      · have h1 := hH.1
        change (T.act _).isHalting = true at h1
        rw [hi] at h1
        simp [Action.isHalting] at h1
      · exact hhalt

theorem toAlgorithm_decides {T : DecisionTree n} {Ln : Set (Input n)}
    (hT : T.Computes Ln) : T.toAlgorithm.Decides Ln := by
  intro x
  obtain ⟨H, hH, _, hact⟩ := exists_haltTime T x
  have hout : T.toAlgorithm.output x = some (T.eval x) := by
    rw [Algorithm.output_of_haltTime hH]
    change some (decide (T.act _ = Action.accept)) = _
    rw [hact]
    cases T.eval x <;> simp
  constructor
  · intro hx
    rw [hout, (hT x).mpr hx]
  · intro hx
    rw [hout, Bool.eq_false_iff.mpr (fun h => hx ((hT x).mp h))]

theorem toAlgorithm_Dqry_le (T : DecisionTree n) :
    T.toAlgorithm.Dqry ≤ (T.depth : ℕ∞) := by
  refine iSup_le fun x => ?_
  obtain ⟨H, hH, hle, _⟩ := exists_haltTime T x
  refine le_trans (Algorithm.qry_le_tim _ x) ?_
  unfold Algorithm.tim
  rw [Algorithm.horizon_of_some hH, Nat.cast_le]
  exact hle

theorem toAlgorithm_Dwid_le (T : DecisionTree n) : T.toAlgorithm.Dwid ≤ T.depth := by
  refine ciSup_le fun x => ciSup_le fun t => ?_
  have := size_add_rem_le T x t
  omega

/-- The full tree querying the variables in `l`, with other values taken from `y`. -/
def full (f : Input n → Bool) : List (Fin n) → Input n → DecisionTree n
  | [], y => leaf (f y)
  | i :: l, y =>
    node i (full f l (Function.update y i false)) (full f l (Function.update y i true))

theorem eval_full (f : Input n → Bool) (x : Input n) (l : List (Fin n)) (y : Input n) :
    (full f l y).eval x = f (fun j => if j ∈ l then x j else y j) := by
  induction l generalizing y with
  | nil => simp [full, eval]
  | cons i l ih =>
    have step : (full f (i :: l) y).eval x
        = (full f l (Function.update y i (x i))).eval x := by
      cases h : x i <;> simp [full, eval, h]
    rw [step, ih]
    congr 1
    funext j
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hji : j = i
      · subst hji
        simp [hj]
      · simp [hj, hji]

theorem exists_computes (Ln : Set (Input n)) : ∃ T : DecisionTree n, T.Computes Ln := by
  classical
  refine ⟨full (fun x => decide (x ∈ Ln)) (List.finRange n) (fun _ => false), fun x => ?_⟩
  rw [eval_full]
  simp

end DecisionTree

theorem exists_optimal_tree (Ln : Set (Input n)) :
    ∃ T : DecisionTree n, T.Computes Ln ∧ T.depth = DT Ln := by
  have hne : {d | ∃ T : DecisionTree n, T.Computes Ln ∧ T.depth = d}.Nonempty := by
    obtain ⟨T, hT⟩ := DecisionTree.exists_computes Ln
    exact ⟨T.depth, T, hT, rfl⟩
  exact Nat.sInf_mem hne

/-! ## Algorithm → decision tree -/

namespace Algorithm

/-- Unroll `δ` for `f` steps from state `S`, where `K` records every bit ever queried. -/
def toTree (δ : Algorithm n) : ℕ → State n → State n → DecisionTree n
  | 0, S, _ => .leaf (decide (δ.act S = Action.accept))
  | f + 1, S, K =>
    match δ.act S with
    | .accept => .leaf true
    | .reject => .leaf false
    | .forget i => δ.toTree f (Function.update S i none) K
    | .query i =>
      match K i with
      | some b => δ.toTree f (Function.update S i (some b)) K
      | none =>
        .node i
          (δ.toTree f (Function.update S i (some false)) (Function.update K i (some false)))
          (δ.toTree f (Function.update S i (some true)) (Function.update K i (some true)))

/-- `x` agrees with everything recorded in `K`. -/
def Agrees (x : Input n) (K : State n) : Prop := ∀ i b, K i = some b → x i = b

theorem agrees_of_agrees_update {x : Input n} {K : State n} {i : Fin n} {b : Bool}
    (hK : K i = none) (h : Agrees x (Function.update K i (some b))) :
    Agrees x K ∧ x i = b := by
  refine ⟨fun j c hj => h j c ?_, h i b (by simp)⟩
  have hne : j ≠ i := by
    intro he
    rw [he, hK] at hj
    cases hj
  rw [Function.update_apply, ite_eq_right hne]
  exact hj

theorem eval_toTree (δ : Algorithm n) (x : Input n) {T : ℕ} (hT : δ.haltTime x = some T)
    (f t : ℕ) (S K : State n) (hx : Agrees x K)
    (hS : ∀ y, Agrees y K → δ.state y t = S) (htT : t ≤ T) (hf : T - t ≤ f) :
    (δ.toTree f S K).eval x = decide (δ.act (δ.state x T) = Action.accept) := by
  induction f generalizing t S K with
  | zero =>
    have : t = T := by omega
    subst this
    rw [hS x hx]
    rfl
  | succ f ih =>
    have hmin := (haltTime_eq_some δ x T).mp hT
    have hSx := hS x hx
    have halted : (δ.act S).isHalting = true → t = T := by
      intro h
      by_contra hc
      exact hmin.2 t (by omega) (by rw [hSx]; exact h)
    have later : (δ.act S).isHalting = false → t + 1 ≤ T := by
      intro h
      by_contra hc
      have : t = T := by omega
      rw [← this, hSx, h] at hmin
      exact Bool.false_ne_true hmin.1
    cases ha : δ.act S with
    | accept =>
      have := halted (by rw [ha]; rfl)
      subst this
      simp [toTree, ha, hSx, DecisionTree.eval]
    | reject =>
      have := halted (by rw [ha]; rfl)
      subst this
      simp [toTree, ha, hSx, DecisionTree.eval]
    | forget i =>
      have h1 := later (by rw [ha]; rfl)
      simp only [toTree, ha]
      refine ih (t + 1) _ K hx (fun y hy => ?_) h1 (by omega)
      rw [state_succ, hS y hy, ha, Action.step_forget]
    | query i =>
      have h1 := later (by rw [ha]; rfl)
      cases hK : K i with
      | some b =>
        simp only [toTree, ha, hK]
        refine ih (t + 1) _ K hx (fun y hy => ?_) h1 (by omega)
        rw [state_succ, hS y hy, ha, Action.step_query, hy i b hK]
      | none =>
        have branch : ∀ b, x i = b →
            (δ.toTree f (Function.update S i (some b))
              (Function.update K i (some b))).eval x
              = decide (δ.act (δ.state x T) = Action.accept) := by
          intro b hb
          refine ih (t + 1) _ _ ?_ (fun y hy => ?_) h1 (by omega)
          · intro j c hj
            by_cases hji : j = i
            · subst hji
              rw [Function.update_self] at hj
              rw [hb]
              exact Option.some.inj hj
            · rw [Function.update_apply, ite_eq_right hji] at hj
              exact hx j c hj
          · obtain ⟨hyK, hyi⟩ := agrees_of_agrees_update hK hy
            rw [state_succ, hS y hyK, ha, Action.step_query, hyi]
        simp only [toTree, ha, hK, DecisionTree.eval]
        cases hxi : x i with
        | true => simpa using branch true hxi
        | false => simpa using branch false hxi

/-- The number of query steps of the run on `x` among times `t, …, t+f-1`. -/
def queriesFrom (δ : Algorithm n) (x : Input n) (t f : ℕ) : ℕ :=
  ((Finset.Ico t (t + f)).filter fun u => (δ.act (δ.state x u)).isQuery = true).card

theorem queriesFrom_succ_le (δ : Algorithm n) (x : Input n) (t f : ℕ) :
    δ.queriesFrom x (t + 1) f ≤ δ.queriesFrom x t (f + 1) := by
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  intro u hu
  rw [Finset.mem_Ico] at hu ⊢
  omega

theorem queriesFrom_query (δ : Algorithm n) (x : Input n) (t f : ℕ)
    (h : (δ.act (δ.state x t)).isQuery = true) :
    δ.queriesFrom x (t + 1) f + 1 = δ.queriesFrom x t (f + 1) := by
  have hI : Finset.Ico t (t + (f + 1)) = insert t (Finset.Ico (t + 1) (t + 1 + f)) := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  unfold queriesFrom
  rw [hI, Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem]
  simp

theorem depth_toTree (δ : Algorithm n) (f t : ℕ) (S K : State n)
    (hne : ∃ x, Agrees x K) (hS : ∀ y, Agrees y K → δ.state y t = S) :
    ∃ x, Agrees x K ∧ (δ.toTree f S K).depth ≤ δ.queriesFrom x t f := by
  induction f generalizing t S K with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp [toTree, DecisionTree.depth]⟩
  | succ f ih =>
    cases ha : δ.act S with
    | accept =>
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, by simp [toTree, ha, DecisionTree.depth]⟩
    | reject =>
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, by simp [toTree, ha, DecisionTree.depth]⟩
    | forget i =>
      obtain ⟨x, hx, hd⟩ := ih (t + 1) (Function.update S i none) K hne
        (fun y hy => by rw [state_succ, hS y hy, ha, Action.step_forget])
      refine ⟨x, hx, ?_⟩
      simp only [toTree, ha]
      exact le_trans hd (queriesFrom_succ_le δ x t f)
    | query i =>
      have hq : ∀ y, Agrees y K → (δ.act (δ.state y t)).isQuery = true := by
        intro y hy
        rw [hS y hy, ha]
        rfl
      cases hK : K i with
      | some b =>
        obtain ⟨x, hx, hd⟩ := ih (t + 1) (Function.update S i (some b)) K hne
          (fun y hy => by rw [state_succ, hS y hy, ha, Action.step_query, hy i b hK])
        refine ⟨x, hx, ?_⟩
        simp only [toTree, ha, hK]
        exact le_trans hd (queriesFrom_succ_le δ x t f)
      | none =>
        have branch : ∀ b, ∃ x, Agrees x K ∧
            (δ.toTree f (Function.update S i (some b))
              (Function.update K i (some b))).depth + 1 ≤ δ.queriesFrom x t (f + 1) := by
          intro b
          have hne' : ∃ x, Agrees x (Function.update K i (some b)) := by
            obtain ⟨x, hx⟩ := hne
            refine ⟨Function.update x i b, fun j c hj => ?_⟩
            by_cases hji : j = i
            · subst hji
              rw [Function.update_self] at hj ⊢
              exact Option.some.inj hj
            · rw [Function.update_apply, ite_eq_right hji] at hj ⊢
              exact hx j c hj
          obtain ⟨x, hx, hd⟩ := ih (t + 1) (Function.update S i (some b)) _ hne'
            (fun y hy => by
              obtain ⟨hyK, hyi⟩ := agrees_of_agrees_update hK hy
              rw [state_succ, hS y hyK, ha, Action.step_query, hyi])
          have hxK := (agrees_of_agrees_update hK hx).1
          refine ⟨x, hxK, ?_⟩
          rw [← queriesFrom_query δ x t f (hq x hxK)]
          omega
        obtain ⟨x0, hx0, h0⟩ := branch false
        obtain ⟨x1, hx1, h1⟩ := branch true
        simp only [toTree, ha, hK, DecisionTree.depth]
        rcases le_total
            (δ.toTree f (Function.update S i (some false))
              (Function.update K i (some false))).depth
            (δ.toTree f (Function.update S i (some true))
              (Function.update K i (some true))).depth with h | h
        · exact ⟨x1, hx1, by omega⟩
        · exact ⟨x0, hx0, by omega⟩

theorem queriesFrom_le_qry (δ : Algorithm n) (x : Input n) (t f : ℕ) :
    (δ.queriesFrom x t f : ℕ∞) ≤ δ.qry x := by
  unfold queriesFrom qry
  rw [← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard fun u hu => ?_
  rw [Finset.coe_filter] at hu
  exact ⟨lt_horizon_of_isQuery δ x hu.2, hu.2⟩

/-- Every deciding algorithm yields a decision tree no deeper than its query complexity. -/
theorem DT_le_Dqry (δ : Algorithm n) {Ln : Set (Input n)} (h : δ.Decides Ln) :
    (DT Ln : ℕ∞) ≤ δ.Dqry := by
  let F : ℕ := Finset.univ.sup fun x => (δ.haltTime x).getD 0
  let tree := δ.toTree F State.empty State.empty
  have hstart : ∀ y : Input n, Agrees y State.empty → δ.state y 0 = State.empty :=
    fun _ _ => rfl
  have hany : ∀ x : Input n, Agrees x State.empty := by
    intro x i b hb
    cases hb
  have hcomp : tree.Computes Ln := by
    intro x
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (halts_of_decides h x)
    have hF : T ≤ F := by
      have := Finset.le_sup (f := fun x => (δ.haltTime x).getD 0) (Finset.mem_univ x)
      simpa [hT] using this
    have heval : tree.eval x = decide (δ.act (δ.state x T) = Action.accept) :=
      eval_toTree δ x hT F 0 _ _ (hany x) hstart (Nat.zero_le _) (by omega)
    have hout := output_of_haltTime hT
    rw [← heval] at hout
    constructor
    · intro he
      by_contra hx
      rw [(h x).2 hx, he] at hout
      cases hout
    · intro hx
      rw [(h x).1 hx] at hout
      exact (Option.some.inj hout).symm
  have hDT : DT Ln ≤ tree.depth := Nat.sInf_le ⟨tree, hcomp, rfl⟩
  obtain ⟨x, _, hd⟩ := depth_toTree δ F 0 State.empty State.empty
    ⟨fun _ => false, hany _⟩ hstart
  calc (DT Ln : ℕ∞) ≤ (δ.queriesFrom x 0 F : ℕ∞) := Nat.cast_le.mpr (le_trans hDT hd)
    _ ≤ δ.qry x := queriesFrom_le_qry δ x 0 F
    _ ≤ δ.Dqry := le_iSup (fun x => δ.qry x) x

end Algorithm

/-! ## Proposition 4 and the tradeoff curve -/

/-- **Proposition 4.1**: `D^qry(L)(n) = DT(Lₙ)`. -/
theorem prop4_1 (L : Language Bool) (n : ℕ) : DqryL L n = (DT (langSlice L n) : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨T, hT, hd⟩ := exists_optimal_tree (langSlice L n)
    rw [← hd]
    exact iInf_le_of_le
      ⟨T.toAlgorithm, DecisionTree.toAlgorithm_decides hT, Algorithm.Dwid_le _⟩
      (DecisionTree.toAlgorithm_Dqry_le T)
  · exact le_iInf fun δ => Algorithm.DT_le_Dqry δ.val δ.property.1

/-- **Proposition 4.2**: `D^wid(L)(n) ≤ D^qry(L)(n)`. -/
theorem prop4_2 (L : Language Bool) (n : ℕ) : DwidL L n ≤ DqryL L n := by
  rw [prop4_1]
  obtain ⟨T, hT, hd⟩ := exists_optimal_tree (langSlice L n)
  rw [← hd]
  exact iInf_le_of_le ⟨T.toAlgorithm, DecisionTree.toAlgorithm_decides hT⟩
    (Nat.cast_le.mpr (DecisionTree.toAlgorithm_Dwid_le T))

/-- **Proposition 4.3**: `D^qry_s(L)(n) = D^qry(L)(n)` for `s ≥ D^qry(L)(n)`. -/
theorem prop4_3 (L : Language Bool) (n s : ℕ) (hs : DqryL L n ≤ (s : ℕ∞)) :
    Dqry_s s L n = DqryL L n := by
  apply le_antisymm
  · rw [prop4_1] at hs ⊢
    obtain ⟨T, hT, hd⟩ := exists_optimal_tree (langSlice L n)
    rw [← hd] at hs ⊢
    exact iInf_le_of_le
      ⟨T.toAlgorithm, DecisionTree.toAlgorithm_decides hT,
        le_trans (DecisionTree.toAlgorithm_Dwid_le T) (Nat.cast_le.mp hs)⟩
      (DecisionTree.toAlgorithm_Dqry_le T)
  · exact le_iInf fun δ =>
      iInf_le_of_le ⟨δ.val, δ.property.1, Algorithm.Dwid_le _⟩ le_rfl

/-- **Proposition 4.4**: the step bound for deciding algorithms. -/
theorem prop4_4 (δ : Algorithm n) (Ln : Set (Input n)) (h : δ.Decides Ln) :
    δ.Dqry ≤ (((∑ k ∈ Finset.range (δ.Dwid + 1), n.choose k) - 1 : ℕ) : ℕ∞) := by
  refine iSup_le fun x => ?_
  refine le_trans (Algorithm.lemma3_qry δ x (Algorithm.halts_of_decides h x)) ?_
  refine Nat.cast_le.mpr (Nat.sub_le_sub_right ?_ 1)
  refine Finset.sum_le_sum_of_subset (Finset.range_mono ?_)
  exact Nat.succ_le_succ (Algorithm.wid_le_Dwid δ x)

/-- The tradeoff curve `s ↦ D^qry_s(L)(n)` is non-increasing. -/
theorem Dqry_s_antitone (L : Language Bool) (n : ℕ) :
    Antitone fun s => Dqry_s s L n := by
  intro a b hab
  exact le_iInf fun δ =>
    iInf_le_of_le ⟨δ.val, δ.property.1, le_trans δ.property.2 hab⟩ le_rfl

/-- The tradeoff curve is `∞` below the width of the language. -/
theorem Dqry_s_eq_top (L : Language Bool) (n s : ℕ) (hs : (s : ℕ∞) < DwidL L n) :
    Dqry_s s L n = ⊤ := by
  refine iInf_eq_top.mpr fun δ => ?_
  have h1 : DwidL L n ≤ (δ.val.Dwid : ℕ∞) :=
    iInf_le_of_le ⟨δ.val, δ.property.1⟩ le_rfl
  have h2 : (δ.val.Dwid : ℕ∞) ≤ (s : ℕ∞) := Nat.cast_le.mpr δ.property.2
  exact absurd (lt_of_lt_of_le hs (le_trans h1 h2)) (lt_irrefl _)

end QueryModel.Deterministic
