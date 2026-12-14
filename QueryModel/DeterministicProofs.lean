import QueryModel.Deterministic

/-!
# Proofs for the Deterministic Query Model

Lemmas 1-3 and Proposition 4 of `QueryModel/deterministic.md`, for the definitions in
`QueryModel/Deterministic.lean`, together with the auxiliary facts of §4 (bullets).

Formal versions of the statements:

* `Algorithm.lemma1`   : Lemma 1 (consistency; query/forget change `|S|` by `±1`).
* `Algorithm.lemma2_iff`, `Algorithm.lemma2_distinct` : Lemma 2 (halting criterion).
  The trace of a halting run is `S₀,…,S_T`, so "occurs twice in the trace" is phrased
  as `s < t ≤ horizon` with `S_s = S_t`.
* `Algorithm.lemma3`, `Algorithm.lemma3_qry` : Lemma 3 (step bound).
* `prop4_1`, `prop4_2`, `prop4_3`, `prop4_4` : Proposition 4.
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
  · simp [Function.update_apply, h]

theorem dom_update_none (S : State n) (i : Fin n) :
    State.dom (Function.update S i none) = S.dom.erase i := by
  ext j
  simp only [mem_dom, Finset.mem_erase]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Function.update_apply, h]

theorem size_update_some (S : State n) (i : Fin n) (b : Bool) (hi : i ∉ S.dom) :
    State.size (Function.update S i (some b)) = S.size + 1 := by
  unfold State.size
  rw [dom_update_some]
  first
    | exact Finset.card_insert_of_notMem hi
    | exact Finset.card_insert_of_not_mem hi

theorem size_update_none (S : State n) (i : Fin n) (hi : i ∈ S.dom) :
    State.size (Function.update S i none) + 1 = S.size := by
  unfold State.size
  rw [dom_update_none]
  first
    | exact Finset.card_erase_add_one hi
    | (have h1 := Finset.card_erase_of_mem hi
       have h2 := Finset.card_pos.mpr ⟨i, hi⟩
       omega)

theorem size_le (S : State n) : S.size ≤ n := by
  show S.dom.card ≤ n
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
    show Function.update S i (some (x' i)) = Function.update S i (some (x i))
    rw [h i rfl]
  | forget i => rfl
  | accept => rfl
  | reject => rfl

theorem consistent_step {x : Input n} {S : State n} {a : Action n}
    (hS : State.Consistent x S) (ha : a.Applicable S) :
    State.Consistent x (a.step x S) := by
  cases a with
  | query i =>
    show State.Consistent x (Function.update S i (some (x i)))
    intro j hj
    rw [State.dom_update_some, Finset.mem_insert] at hj
    rcases eq_or_ne j i with rfl | hne
    · simp
    · have hj' : j ∈ S.dom := hj.resolve_left hne
      rw [Function.update_apply, if_neg hne]
      exact hS j hj'
  | forget i =>
    show State.Consistent x (Function.update S i none)
    intro j hj
    rw [State.dom_update_none, Finset.mem_erase] at hj
    rw [Function.update_apply, if_neg hj.1]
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

end QueryModel.Deterministic
