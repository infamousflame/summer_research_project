import QueryModel.Nondeterministic
import QueryModel.DeterministicProofs

/-!
# Proofs for the Nondeterministic Query Model

Statements from `QueryModel/nondeterministic.md`, for the definitions in
`QueryModel/Nondeterministic.lean`.

* Lemma 1: `Run.lemma1`.
* Lemma 2 (loop removal): `Run.cut` (one cut), `Run.lemma2`.
* Lemma 3 (step bound): `Algorithm.lemma3`, `Algorithm.lemma3_qry`, `Algorithm.lemma3_fgt`
  (via `Run.tim_le_of_injOn`).  `w` is any bound `Δ.wid x ≤ w`, since `Δ.wid x : ℕ∞`.
* Lemma 4 (run certificates): `Run.lemma4`.
* Lemma 5 (pruning): `Algorithm.lemma5`, `Algorithm.prune_decides`.  The identification
  "accepting runs of `Δ^{≤ s}` = accepting runs of `Δ` of width `≤ s`" is by action sequence.
* §4 bullets: `Algorithm.Nwid_le_n`, `Algorithm.Nqry_le_Ntim`, `Run.tim_eq_qry_add_fgt`,
  `Algorithm.Nwid_le_of_isBounded`.
* Proposition 6: `prop6_1`, `prop6_2`, `prop6_3`, `prop6_4`, `prop6_4'`, `prop6_5`
  (guess-and-verify algorithm: `guessVerify`; lower bound: `cert1_le_Nqry`).
* Tradeoff curve: `Nqry_s_antitone`, `Nqry_s_eq_top`, `Nqry_s_lt_top`.
* Proposition 7: `prop7_1`, `prop7_2`, `cert_le_DT`
  (bridge: `Run.ofDet`, `Algorithm.ofDet_*`; complements: `swapAlg`).
* Proposition 8 (the language `andLang`, `n ≥ 2`): `prop8`, with the pieces `cert1_andLang`,
  `cert0_andLang`, `andLang_NwidL`, `andLang_Nqry_s`, `andLang_Nfgt_s`, `andLang_Ntim_s`;
  the sliding-window algorithm is `andAlg`, deciding `andLang` by `andAlg_decides`.
-/

open scoped ENat

namespace QueryModel.Nondeterministic

open QueryModel.Deterministic (Input State Action Resource langSlice DT)

variable {n : ℕ}

/-! ## Basic facts about runs; Lemma 1 -/

namespace Run

variable {Δ : Algorithm n} {x : Input n} (ρ : Run Δ x)

theorem state_zero : ρ.state 0 = State.empty := rfl

theorem state_succ (t : ℕ) :
    ρ.state (t + 1) = Action.step x (ρ.state t) (ρ.act t) := rfl

theorem applicable (t : ℕ) : (ρ.act t).Applicable (ρ.state t) :=
  Δ.applicable _ _ (ρ.mem t)

theorem state_succ_of_halting {t : ℕ} (h : (ρ.act t).isHalting = true) :
    ρ.state (t + 1) = ρ.state t := by
  rw [state_succ, Deterministic.Action.step_of_isHalting _ _ h]

theorem act_add_of_halting {t : ℕ} (h : (ρ.act t).isHalting = true) (k : ℕ) :
    ρ.act (t + k) = ρ.act t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, ρ.stays _ (by rw [ih]; exact h), ih]

theorem state_add_of_halting {t : ℕ} (h : (ρ.act t).isHalting = true) (k : ℕ) :
    ρ.state (t + k) = ρ.state t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, state_succ, ih, act_add_of_halting ρ h k,
      Deterministic.Action.step_of_isHalting _ _ h]

/-- Lemma 1, part 1: every state of a run is consistent with the input. -/
theorem consistent_state (t : ℕ) : State.Consistent x (ρ.state t) := by
  induction t with
  | zero =>
    intro i hi
    exact ((Deterministic.State.mem_dom.mp hi) rfl).elim
  | succ t ih =>
    rw [state_succ]
    exact Deterministic.Action.consistent_step ih (ρ.applicable t)

/-- Lemma 1, part 2: a query step increases `|S|` by one. -/
theorem size_state_succ_query {t : ℕ} {i : Fin n} (h : ρ.act t = Action.query i) :
    (ρ.state (t + 1)).size = (ρ.state t).size + 1 := by
  have happ := ρ.applicable t
  rw [h] at happ
  have hi : i ∉ (ρ.state t).dom := happ
  rw [state_succ, h]
  exact Deterministic.State.size_update_some _ i _ hi

/-- Lemma 1, part 3: a forget step decreases `|S|` by one. -/
theorem size_state_succ_forget {t : ℕ} {i : Fin n} (h : ρ.act t = Deterministic.Action.forget i) :
    (ρ.state (t + 1)).size + 1 = (ρ.state t).size := by
  have happ := ρ.applicable t
  rw [h] at happ
  have hi : i ∈ (ρ.state t).dom := happ
  rw [state_succ, h]
  exact Deterministic.State.size_update_none _ i hi

/-- **Lemma 1** (consistency). -/
theorem lemma1 (t : ℕ) :
    State.Consistent x (ρ.state t) ∧
    (∀ i, ρ.act t = Action.query i → (ρ.state (t + 1)).size = (ρ.state t).size + 1) ∧
    (∀ i, ρ.act t = Deterministic.Action.forget i → (ρ.state (t + 1)).size + 1 = (ρ.state t).size) :=
  ⟨consistent_state ρ t, fun _ h => size_state_succ_query ρ h,
    fun _ h => size_state_succ_forget ρ h⟩

end Run

/-! ## Halting time, accepting runs and counters -/

namespace Run

variable {Δ : Algorithm n} {x : Input n} (ρ : Run Δ x)

theorem haltTime_eq_some (T : ℕ) :
    ρ.haltTime = some T ↔
      (ρ.act T).isHalting = true ∧ ∀ t < T, ¬ (ρ.act t).isHalting = true := by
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

theorem haltTime_eq_none :
    ρ.haltTime = none ↔ ∀ t, ¬ (ρ.act t).isHalting = true := by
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

theorem horizon_of_some {T : ℕ} (h : ρ.haltTime = some T) : ρ.horizon = (T : ℕ∞) := by
  unfold horizon
  rw [h]

theorem horizon_of_none (h : ρ.haltTime = none) : ρ.horizon = ⊤ := by
  unfold horizon
  rw [h]

/-- An accepting run is finite, and its first halting action is `accept`. -/
theorem Accepting.exists_T {ρ : Run Δ x} (h : ρ.Accepting) :
    ∃ T, ρ.haltTime = some T ∧ ρ.act T = Action.accept := by
  obtain ⟨t, ht⟩ := h
  have hhalt : (ρ.act t).isHalting = true := by rw [ht]; rfl
  cases hh : ρ.haltTime with
  | none => exact absurd hhalt ((haltTime_eq_none ρ).mp hh t)
  | some T =>
    refine ⟨T, rfl, ?_⟩
    have hmin := (haltTime_eq_some ρ T).mp hh
    have hTt : T ≤ t := by
      by_contra hc
      exact hmin.2 t (by omega) hhalt
    have := act_add_of_halting ρ hmin.1 (t - T)
    rw [Nat.add_sub_cancel' hTt] at this
    rw [← this, ht]

theorem accepting_of {T : ℕ} (_hT : ρ.haltTime = some T) (ha : ρ.act T = Action.accept) :
    ρ.Accepting := ⟨T, ha⟩

theorem not_halting_of_lt {T t : ℕ} (hT : ρ.haltTime = some T) (ht : t < T) :
    ¬ (ρ.act t).isHalting = true :=
  ((haltTime_eq_some ρ T).mp hT).2 t ht

theorem state_eq_of_ge {T t : ℕ} (hT : ρ.haltTime = some T) (ht : T ≤ t) :
    ρ.state t = ρ.state T := by
  have h := state_add_of_halting ρ ((haltTime_eq_some ρ T).mp hT).1 (t - T)
  rwa [Nat.add_sub_cancel' ht] at h

theorem act_eq_of_ge {T t : ℕ} (hT : ρ.haltTime = some T) (ht : T ≤ t) :
    ρ.act t = ρ.act T := by
  have h := act_add_of_halting ρ ((haltTime_eq_some ρ T).mp hT).1 (t - T)
  rwa [Nat.add_sub_cancel' ht] at h

/-! #### Counters of a finite run -/

theorem tim_eq {T : ℕ} (hT : ρ.haltTime = some T) : ρ.tim = (T : ℕ∞) := by
  unfold tim
  exact horizon_of_some ρ hT

theorem qry_eq {T : ℕ} (hT : ρ.haltTime = some T) :
    ρ.qry = (((Finset.range T).filter fun t => (ρ.act t).isQuery = true).card : ℕ∞) := by
  unfold qry
  rw [horizon_of_some ρ hT, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext t
  simp

theorem fgt_eq {T : ℕ} (hT : ρ.haltTime = some T) :
    ρ.fgt = (((Finset.range T).filter fun t => (ρ.act t).isForget = true).card : ℕ∞) := by
  unfold fgt
  rw [horizon_of_some ρ hT, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext t
  simp

/-- For a finite run, `ρ.tim = ρ.qry + ρ.fgt`. -/
theorem tim_eq_qry_add_fgt {T : ℕ} (hT : ρ.haltTime = some T) :
    ρ.tim = ρ.qry + ρ.fgt := by
  rw [tim_eq ρ hT, qry_eq ρ hT, fgt_eq ρ hT, ← Nat.cast_add, Nat.cast_inj,
    ← Finset.card_union_of_disjoint]
  · conv_lhs => rw [← Finset.card_range T]
    congr 1
    ext t
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      have hn := not_halting_of_lt ρ hT ht
      rcases Deterministic.Action.eq_query_or_forget_of_not_halting
          (Bool.eq_false_iff.mpr hn) with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨ht, by rw [hi]; rfl⟩
      · exact Or.inr ⟨ht, by rw [hi]; rfl⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  · rw [Finset.disjoint_left]
    intro t h1 h2
    exact Deterministic.Action.not_isQuery_and_isForget (Finset.mem_filter.mp h1).2
      (Finset.mem_filter.mp h2).2

theorem qry_le_tim {T : ℕ} (hT : ρ.haltTime = some T) : ρ.qry ≤ ρ.tim := by
  rw [tim_eq_qry_add_fgt ρ hT]
  exact le_self_add

theorem fgt_le_tim {T : ℕ} (hT : ρ.haltTime = some T) : ρ.fgt ≤ ρ.tim := by
  rw [tim_eq_qry_add_fgt ρ hT]
  exact le_add_self

/-- A finite run has finite counters. -/
theorem tim_ne_top {T : ℕ} (hT : ρ.haltTime = some T) : ρ.tim ≠ ⊤ := by
  rw [tim_eq ρ hT]
  exact ENat.natCast_ne_top T

theorem size_le_wid (t : ℕ) : (ρ.state t).size ≤ ρ.wid := by
  refine le_ciSup (f := fun t => (ρ.state t).size) ⟨n, ?_⟩ t
  rintro _ ⟨u, rfl⟩
  exact Deterministic.State.size_le _

theorem wid_le_of {w : ℕ} (h : ∀ t, (ρ.state t).size ≤ w) : ρ.wid ≤ w :=
  ciSup_le h

theorem wid_le : ρ.wid ≤ n :=
  ciSup_le fun _ => Deterministic.State.size_le _

end Run

/-! ## Lemma 2 (loop removal) -/

namespace Run

variable {Δ : Algorithm n} {x : Input n}

/-- Cutting out a loop `S_i = S_j` of an accepting run gives a shorter accepting run
with no larger counters. -/
theorem cut (ρ : Run Δ x) {T i j : ℕ} (hT : ρ.haltTime = some T) (hacc : ρ.Accepting)
    (hij : i < j) (hjT : j ≤ T) (heq : ρ.state i = ρ.state j) :
    ∃ ρ' : Run Δ x, ρ'.Accepting ∧ ρ'.haltTime = some (T - (j - i)) ∧
      ρ'.qry ≤ ρ.qry ∧ ρ'.fgt ≤ ρ.fgt ∧ ρ'.wid ≤ ρ.wid := by
  have hmin := (haltTime_eq_some ρ T).mp hT
  obtain ⟨T0, hT0, hacc0⟩ := Accepting.exists_T hacc
  rw [hT] at hT0
  cases hT0
  set d := j - i with hd
  let σ : ℕ → ℕ := fun t => if t < i then t else t + d
  let a' : ℕ → Action n := fun t => ρ.act (σ t)
  have hstate : ∀ t, stateSeq x a' t = ρ.state (σ t) := by
    intro t
    induction t with
    | zero =>
      show State.empty = ρ.state (σ 0)
      by_cases h0 : 0 < i
      · have : σ 0 = 0 := by simp only [σ]; split <;> omega
        rw [this]; rfl
      · have : σ 0 = j := by simp only [σ]; split <;> omega
        rw [this, ← heq]
        have hi0 : i = 0 := by omega
        rw [hi0]; rfl
    | succ t ih =>
      show Action.step x (stateSeq x a' t) (a' t) = _
      rw [ih]
      show Action.step x (ρ.state (σ t)) (ρ.act (σ t)) = ρ.state (σ (t + 1))
      by_cases h1 : t + 1 < i
      · have e1 : σ t = t := by simp only [σ]; split <;> omega
        have e2 : σ (t + 1) = t + 1 := by simp only [σ]; split <;> omega
        rw [e1, e2]; rfl
      · by_cases h2 : t + 1 = i
        · have e1 : σ t = t := by simp only [σ]; split <;> omega
          have e2 : σ (t + 1) = j := by simp only [σ]; split <;> omega
          rw [e1, e2]
          change ρ.state (t + 1) = ρ.state j
          rw [h2]; exact heq
        · have e1 : σ t = t + d := by simp only [σ]; split <;> omega
          have e2 : σ (t + 1) = t + 1 + d := by simp only [σ]; split <;> omega
          rw [e1, e2]
          change ρ.state (t + d + 1) = ρ.state (t + 1 + d)
          rw [Nat.add_right_comm]
  have hmem : ∀ t, a' t ∈ Δ.acts (stateSeq x a' t) := by
    intro t
    rw [hstate]
    exact ρ.mem (σ t)
  have hstays : ∀ t, (a' t).isHalting = true → a' (t + 1) = a' t := by
    intro t ht
    simp only [a'] at ht ⊢
    by_cases h1 : t < i
    · exfalso
      have : σ t = t := by simp only [σ]; split <;> omega
      rw [this] at ht
      exact hmin.2 t (by omega) ht
    · have e1 : σ t = t + d := by simp only [σ]; split <;> omega
      have e2 : σ (t + 1) = t + 1 + d := by simp only [σ]; split <;> omega
      rw [e1] at ht
      rw [e1, e2, Nat.add_right_comm]
      exact ρ.stays _ ht
  let ρ' : Run Δ x := ⟨a', hmem, hstays⟩
  have hρ'state : ∀ t, ρ'.state t = ρ.state (σ t) := hstate
  have hσT : σ (T - d) = T := by simp only [σ]; split <;> omega
  have hhalt : ρ'.haltTime = some (T - d) := by
    rw [haltTime_eq_some]
    refine ⟨?_, fun u hu => ?_⟩
    · show (ρ.act (σ (T - d))).isHalting = true
      rw [hσT]; exact hmin.1
    · show ¬ (ρ.act (σ u)).isHalting = true
      refine hmin.2 _ ?_
      simp only [σ]; split <;> omega
  have hmaps : ∀ u ∈ Finset.range (T - d), σ u ∈ Finset.range T := by
    intro u hu
    rw [Finset.mem_range] at hu ⊢
    simp only [σ]; split <;> omega
  have hinj : Set.InjOn σ (Finset.range (T - d) : Set ℕ) := by
    intro u _ v _ huv
    simp only [σ] at huv
    split at huv <;> split at huv <;> omega
  refine ⟨ρ', ?_, hhalt, ?_, ?_, ?_⟩
  · refine accepting_of ρ' hhalt ?_
    show ρ.act (σ (T - d)) = Action.accept
    rw [hσT]; exact hacc0
  · rw [qry_eq ρ' hhalt, qry_eq ρ hT, Nat.cast_le]
    refine Finset.card_le_card_of_injOn σ ?_ (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    intro u hu
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      at hu ⊢
    exact ⟨by simpa using hmaps u (Finset.mem_range.mpr hu.1), hu.2⟩
  · rw [fgt_eq ρ' hhalt, fgt_eq ρ hT, Nat.cast_le]
    refine Finset.card_le_card_of_injOn σ ?_ (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    intro u hu
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      at hu ⊢
    exact ⟨by simpa using hmaps u (Finset.mem_range.mpr hu.1), hu.2⟩
  · exact wid_le_of ρ' fun t => by
      rw [hρ'state]
      exact size_le_wid ρ _

/-- **Lemma 2** (loop removal). Every accepting run can be replaced by an accepting run
with pairwise distinct states and no larger counter. -/
theorem lemma2 (ρ : Run Δ x) (hρ : ρ.Accepting) :
    ∃ ρ' : Run Δ x, ρ'.Accepting ∧ ρ'.tim ≤ ρ.tim ∧ ρ'.qry ≤ ρ.qry ∧
      ρ'.fgt ≤ ρ.fgt ∧ ρ'.wid ≤ ρ.wid ∧
      Set.InjOn ρ'.state {t : ℕ | (t : ℕ∞) ≤ ρ'.horizon} := by
  obtain ⟨T, hT, -⟩ := Accepting.exists_T hρ
  induction T using Nat.strong_induction_on generalizing ρ with
  | _ T ih =>
    by_cases hinj : Set.InjOn ρ.state {t : ℕ | (t : ℕ∞) ≤ ρ.horizon}
    · exact ⟨ρ, hρ, le_rfl, le_rfl, le_rfl, le_rfl, hinj⟩
    · have hex : ∃ i j, i < j ∧ j ≤ T ∧ ρ.state i = ρ.state j := by
        by_contra hne
        push Not at hne
        apply hinj
        intro s hs t ht hst
        rw [Set.mem_ofPred_eq, horizon_of_some ρ hT, Nat.cast_le] at hs ht
        rcases lt_trichotomy s t with h | h | h
        · exact (hne s t h ht hst).elim
        · exact h
        · exact (hne t s h hs hst.symm).elim
      obtain ⟨i, j, hij, hjT, heq⟩ := hex
      obtain ⟨ρ1, hacc1, hhalt1, hq1, hf1, hw1⟩ := cut ρ hT hρ hij hjT heq
      obtain ⟨ρ2, hacc2, ht2, hq2, hf2, hw2, hinj2⟩ :=
        ih (T - (j - i)) (by omega) ρ1 hacc1 hhalt1
      refine ⟨ρ2, hacc2, le_trans ht2 ?_, le_trans hq2 hq1, le_trans hf2 hf1,
        le_trans hw2 hw1, hinj2⟩
      rw [tim_eq ρ1 hhalt1, tim_eq ρ hT, Nat.cast_le]
      omega

end Run

/-! ## Minimising runs; Lemma 3 -/

theorem exists_eq_iInf {ι : Type*} [Nonempty ι] (f : ι → ℕ∞) : ∃ i, f i = ⨅ j, f j := by
  have h := csInf_mem (Set.range_nonempty f)
  rw [sInf_range] at h
  exact h

namespace Algorithm

variable {Δ : Algorithm n} {x : Input n}

theorem accepts_iff_nonempty : Δ.Accepts x ↔ Nonempty {ρ : Run Δ x // ρ.Accepting} :=
  ⟨fun ⟨ρ, h⟩ => ⟨⟨ρ, h⟩⟩, fun ⟨ρ⟩ => ⟨ρ.1, ρ.2⟩⟩

/-- Some accepting run attains the minimum of `f` over accepting runs. -/
theorem exists_run_min (h : Δ.Accepts x) (f : Run Δ x → ℕ∞) :
    ∃ ρ : Run Δ x, ρ.Accepting ∧ f ρ = ⨅ ρ : {ρ : Run Δ x // ρ.Accepting}, f ρ.val := by
  have := accepts_iff_nonempty.mp h
  obtain ⟨ρ, hρ⟩ := exists_eq_iInf (fun ρ : {ρ : Run Δ x // ρ.Accepting} => f ρ.val)
  exact ⟨ρ.1, ρ.2, hρ⟩

theorem qry_le_run {ρ : Run Δ x} (h : ρ.Accepting) : Δ.qry x ≤ ρ.qry :=
  iInf_le (fun ρ : {ρ : Run Δ x // ρ.Accepting} => ρ.val.qry) ⟨ρ, h⟩

theorem fgt_le_run {ρ : Run Δ x} (h : ρ.Accepting) : Δ.fgt x ≤ ρ.fgt :=
  iInf_le (fun ρ : {ρ : Run Δ x // ρ.Accepting} => ρ.val.fgt) ⟨ρ, h⟩

theorem tim_le_run {ρ : Run Δ x} (h : ρ.Accepting) : Δ.tim x ≤ ρ.tim :=
  iInf_le (fun ρ : {ρ : Run Δ x // ρ.Accepting} => ρ.val.tim) ⟨ρ, h⟩

theorem wid_le_run {ρ : Run Δ x} (h : ρ.Accepting) : Δ.wid x ≤ (ρ.wid : ℕ∞) :=
  iInf_le (fun ρ : {ρ : Run Δ x // ρ.Accepting} => (ρ.val.wid : ℕ∞)) ⟨ρ, h⟩

theorem qry_le_tim (h : Δ.Accepts x) : Δ.qry x ≤ Δ.tim x := by
  obtain ⟨ρ, hρ, he⟩ := exists_run_min h (fun ρ => ρ.tim)
  obtain ⟨T, hT, _⟩ := Run.Accepting.exists_T hρ
  calc Δ.qry x ≤ ρ.qry := qry_le_run hρ
    _ ≤ ρ.tim := Run.qry_le_tim ρ hT
    _ = Δ.tim x := he

theorem fgt_le_tim (h : Δ.Accepts x) : Δ.fgt x ≤ Δ.tim x := by
  obtain ⟨ρ, hρ, he⟩ := exists_run_min h (fun ρ => ρ.tim)
  obtain ⟨T, hT, _⟩ := Run.Accepting.exists_T hρ
  calc Δ.fgt x ≤ ρ.fgt := fgt_le_run hρ
    _ ≤ ρ.tim := Run.fgt_le_tim ρ hT
    _ = Δ.tim x := he

theorem tim_ne_top (h : Δ.Accepts x) : Δ.tim x ≠ ⊤ := by
  obtain ⟨ρ, hρ, he⟩ := exists_run_min h (fun ρ => ρ.tim)
  obtain ⟨T, hT, _⟩ := Run.Accepting.exists_T hρ
  have he' : ρ.tim = Δ.tim x := he
  rw [← he']
  exact Run.tim_ne_top ρ hT

theorem wid_le_n (h : Δ.Accepts x) : Δ.wid x ≤ n := by
  obtain ⟨ρ, hρ⟩ := h
  exact le_trans (wid_le_run hρ) (Nat.cast_le.mpr (Run.wid_le ρ))

end Algorithm

/-- A run with pairwise distinct states and width at most `w` is short. -/
theorem Run.tim_le_of_injOn {Δ : Algorithm n} {x : Input n} (ρ : Run Δ x)
    (hacc : ρ.Accepting) (hinj : Set.InjOn ρ.state {t : ℕ | (t : ℕ∞) ≤ ρ.horizon})
    {w : ℕ} (hw : ρ.wid ≤ w) :
    ρ.tim ≤ (((∑ k ∈ Finset.range (w + 1), n.choose k) - 1 : ℕ) : ℕ∞) := by
  obtain ⟨T, hT, _⟩ := Run.Accepting.exists_T hacc
  rw [Run.tim_eq ρ hT, Nat.cast_le]
  let B : Finset (Finset (Fin n)) :=
    (Finset.range (w + 1)).biUnion fun k => Finset.univ.powersetCard k
  have hB : B.card = ∑ k ∈ Finset.range (w + 1), n.choose k := by
    rw [Finset.card_biUnion]
    · simp [Finset.card_powersetCard]
    · intro a _ b _ hab
      exact Finset.pairwise_disjoint_powersetCard _ hab
  have hle : (Finset.range (T + 1)).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun t => (ρ.state t).dom) ?_ ?_
    · intro t _
      have hw' : (ρ.state t).dom.card ≤ w := le_trans (Run.size_le_wid ρ t) hw
      simp only [B, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨_, Nat.lt_succ_of_le hw', Finset.subset_univ _, rfl⟩
    · intro a ha b hb hab
      have hmem : ∀ t ∈ (Finset.range (T + 1) : Set ℕ), (t : ℕ∞) ≤ ρ.horizon := by
        intro t ht
        rw [Run.horizon_of_some ρ hT, Nat.cast_le]
        exact Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      exact hinj (hmem a ha) (hmem b hb)
        (Deterministic.State.eq_of_dom_eq (Run.consistent_state ρ a)
          (Run.consistent_state ρ b) hab)
  rw [Finset.card_range, hB] at hle
  omega

namespace Algorithm

variable {Δ : Algorithm n} {x : Input n}

/-- **Lemma 3** (step bound): if `Δ(x) = 1` and `Δ(x).wid ≤ w`, then
`Δ(x).tim ≤ ∑_{k ≤ w} (n choose k) - 1`. -/
theorem lemma3 (h : Δ.Accepts x) (w : ℕ) (hw : Δ.wid x ≤ w) :
    Δ.tim x ≤ (((∑ k ∈ Finset.range (w + 1), n.choose k) - 1 : ℕ) : ℕ∞) := by
  obtain ⟨ρ0, hρ0, he⟩ := exists_run_min h (fun ρ => (ρ.wid : ℕ∞))
  have he' : (ρ0.wid : ℕ∞) = Δ.wid x := he
  have hw0 : ρ0.wid ≤ w := Nat.cast_le.mp (he'.trans_le hw)
  obtain ⟨ρ', hρ', _, _, _, hw', hinj⟩ := Run.lemma2 ρ0 hρ0
  exact le_trans (tim_le_run hρ') (Run.tim_le_of_injOn ρ' hρ' hinj (le_trans hw' hw0))

/-- **Lemma 3**, for queries. -/
theorem lemma3_qry (h : Δ.Accepts x) (w : ℕ) (hw : Δ.wid x ≤ w) :
    Δ.qry x ≤ (((∑ k ∈ Finset.range (w + 1), n.choose k) - 1 : ℕ) : ℕ∞) :=
  le_trans (qry_le_tim h) (lemma3 h w hw)

/-- **Lemma 3**, for forgets. -/
theorem lemma3_fgt (h : Δ.Accepts x) (w : ℕ) (hw : Δ.wid x ≤ w) :
    Δ.fgt x ≤ (((∑ k ∈ Finset.range (w + 1), n.choose k) - 1 : ℕ) : ℕ∞) :=
  le_trans (fgt_le_tim h) (lemma3 h w hw)

end Algorithm

/-! ## Lemma 4 (run certificates) -/

namespace Run

variable {Δ : Algorithm n} {x : Input n} (ρ : Run Δ x)

/-- A run on `x` built from the same actions as `ρ`, on an input `y` seeing the same states. -/
def transport (Δ' : Algorithm n) (y : Input n)
    (hs : ∀ t, stateSeq y ρ.act t = ρ.state t)
    (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) : Run Δ' y :=
  ⟨ρ.act, fun t => by rw [hs]; exact h t, ρ.stays⟩

theorem transport_act (Δ' : Algorithm n) (y : Input n)
    (hs : ∀ t, stateSeq y ρ.act t = ρ.state t)
    (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) : (ρ.transport Δ' y hs h).act = ρ.act := rfl

theorem transport_state (Δ' : Algorithm n) (y : Input n)
    (hs : ∀ t, stateSeq y ρ.act t = ρ.state t)
    (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) (t : ℕ) :
    (ρ.transport Δ' y hs h).state t = ρ.state t := hs t

theorem transport_haltTime (Δ' : Algorithm n) (y : Input n)
    (hs : ∀ t, stateSeq y ρ.act t = ρ.state t)
    (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) :
    (ρ.transport Δ' y hs h).haltTime = ρ.haltTime := rfl

theorem transport_accepting (Δ' : Algorithm n) (y : Input n)
    (hs : ∀ t, stateSeq y ρ.act t = ρ.state t)
    (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) :
    (ρ.transport Δ' y hs h).Accepting ↔ ρ.Accepting := Iff.rfl

theorem transport_qry (Δ' : Algorithm n) (y : Input n)
    (hs : ∀ t, stateSeq y ρ.act t = ρ.state t)
    (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) : (ρ.transport Δ' y hs h).qry = ρ.qry := rfl

theorem transport_fgt (Δ' : Algorithm n) (y : Input n)
    (hs : ∀ t, stateSeq y ρ.act t = ρ.state t)
    (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) : (ρ.transport Δ' y hs h).fgt = ρ.fgt := rfl

theorem transport_tim (Δ' : Algorithm n) (y : Input n)
    (hs : ∀ t, stateSeq y ρ.act t = ρ.state t)
    (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) : (ρ.transport Δ' y hs h).tim = ρ.tim := rfl

theorem transport_wid (Δ' : Algorithm n) (y : Input n)
    (hs : ∀ t, stateSeq y ρ.act t = ρ.state t)
    (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) : (ρ.transport Δ' y hs h).wid = ρ.wid := by
  unfold wid
  congr 1
  funext t
  rw [transport_state]

/-- A run on `x` for a second algorithm `Δ'` with the same actions, if they are allowed. -/
def retarget (Δ' : Algorithm n) (h : ∀ t, ρ.act t ∈ Δ'.acts (ρ.state t)) : Run Δ' x :=
  ρ.transport Δ' x (fun _ => rfl) h

theorem state_eq_some {t : ℕ} {i : Fin n} {b : Bool} (h : ρ.state t i = some b) :
    b = x i := by
  have hi : i ∈ (ρ.state t).dom := Deterministic.State.mem_dom.mpr (by rw [h]; simp)
  have := ρ.consistent_state t i hi
  rw [h] at this
  exact Option.some.inj this

theorem certificate_eq_some_iff (i : Fin n) (b : Bool) :
    ρ.certificate i = some b ↔ ∃ t, ρ.state t i = some b := by
  classical
  unfold certificate
  by_cases hex : ∃ t, (ρ.state t i).isSome = true
  · rw [dite_eq_left hex]
    constructor
    · intro h
      exact ⟨_, h⟩
    · rintro ⟨t, ht⟩
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
      rw [hb', ρ.state_eq_some hb', ρ.state_eq_some ht]
  · rw [dite_eq_right hex]
    constructor
    · intro h
      cases h
    · rintro ⟨t, ht⟩
      exact (hex ⟨t, by rw [ht]; rfl⟩).elim

theorem consistent_certificate : State.Consistent x ρ.certificate := by
  intro i hi
  have hne := Deterministic.State.mem_dom.mp hi
  cases h : ρ.certificate i with
  | none => exact (hne h).elim
  | some b =>
    obtain ⟨t, ht⟩ := (ρ.certificate_eq_some_iff i b).mp h
    rw [ρ.state_eq_some ht]

theorem dom_state_subset_certificate (t : ℕ) : (ρ.state t).dom ⊆ ρ.certificate.dom := by
  intro i hi
  have hne := Deterministic.State.mem_dom.mp hi
  cases h : ρ.state t i with
  | none => exact (hne h).elim
  | some b =>
    exact Deterministic.State.mem_dom.mpr (by
      rw [(ρ.certificate_eq_some_iff i b).mpr ⟨t, h⟩]; simp)

theorem wid_le_certificate_size : ρ.wid ≤ ρ.certificate.size :=
  wid_le_of ρ fun t => Finset.card_le_card (ρ.dom_state_subset_certificate t)

/-- The bits seen up to time `m`. -/
def seen (m : ℕ) : Finset (Fin n) := (Finset.range (m + 1)).biUnion fun t => (ρ.state t).dom

theorem card_seen_le (m : ℕ) :
    (ρ.seen m).card ≤ ((Finset.range m).filter fun t => (ρ.act t).isQuery = true).card := by
  induction m with
  | zero =>
    simp [seen, state_zero, Deterministic.State.dom, Deterministic.State.empty]
  | succ m ih =>
    have hseen : ρ.seen (m + 1) = ρ.seen m ∪ (ρ.state (m + 1)).dom := by
      unfold seen
      rw [Finset.range_add_one (n := m + 1), Finset.biUnion_insert, Finset.union_comm]
    have hsub : (ρ.state m).dom ⊆ ρ.seen m :=
      Finset.subset_biUnion_of_mem (fun t => (ρ.state t).dom) (Finset.self_mem_range_succ m)
    rw [hseen, Finset.range_add_one, Finset.filter_insert]
    cases ha : ρ.act m with
    | query i =>
      have hdom : (ρ.state (m + 1)).dom = insert i (ρ.state m).dom := by
        rw [state_succ, ha]
        exact Deterministic.State.dom_update_some _ _ _
      have hu : ρ.seen m ∪ (ρ.state (m + 1)).dom ⊆ insert i (ρ.seen m) := by
        rw [hdom]
        intro j hj
        simp only [Finset.mem_union, Finset.mem_insert] at hj ⊢
        rcases hj with hj | hj | hj
        · exact Or.inr hj
        · exact Or.inl hj
        · exact Or.inr (hsub hj)
      have hnot : m ∉ (Finset.range m).filter fun t => (ρ.act t).isQuery = true := by simp
      rw [ite_eq_left (show (Action.query i).isQuery = true from rfl),
        Finset.card_insert_of_notMem hnot]
      exact le_trans (Finset.card_le_card hu)
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih))
    | forget i =>
      have hdom : (ρ.state (m + 1)).dom = (ρ.state m).dom.erase i := by
        rw [state_succ, ha]
        exact Deterministic.State.dom_update_none _ _
      have hu : ρ.seen m ∪ (ρ.state (m + 1)).dom ⊆ ρ.seen m := by
        rw [hdom]
        exact Finset.union_subset le_rfl (le_trans (Finset.erase_subset _ _) hsub)
      rw [ite_eq_right (by simp [Action.isQuery])]
      exact le_trans (Finset.card_le_card hu) ih
    | accept =>
      have hdom : ρ.state (m + 1) = ρ.state m := ρ.state_succ_of_halting (by rw [ha]; rfl)
      have hu : ρ.seen m ∪ (ρ.state (m + 1)).dom ⊆ ρ.seen m := by
        rw [hdom]
        exact Finset.union_subset le_rfl hsub
      rw [ite_eq_right (by simp [Action.isQuery])]
      exact le_trans (Finset.card_le_card hu) ih
    | reject =>
      have hdom : ρ.state (m + 1) = ρ.state m := ρ.state_succ_of_halting (by rw [ha]; rfl)
      have hu : ρ.seen m ∪ (ρ.state (m + 1)).dom ⊆ ρ.seen m := by
        rw [hdom]
        exact Finset.union_subset le_rfl hsub
      rw [ite_eq_right (by simp [Action.isQuery])]
      exact le_trans (Finset.card_le_card hu) ih

theorem certificate_size_le_qry (hacc : ρ.Accepting) :
    (ρ.certificate.size : ℕ∞) ≤ ρ.qry := by
  obtain ⟨T, hT, _⟩ := Accepting.exists_T hacc
  rw [qry_eq ρ hT, Nat.cast_le]
  refine le_trans (Finset.card_le_card ?_) (ρ.card_seen_le T)
  intro i hi
  have hne := Deterministic.State.mem_dom.mp hi
  cases h : ρ.certificate i with
  | none => exact (hne h).elim
  | some b =>
    obtain ⟨t, ht⟩ := (ρ.certificate_eq_some_iff i b).mp h
    have hti : i ∈ (ρ.state (min t T)).dom := by
      rcases le_total t T with h1 | h1
      · rw [min_eq_left h1]
        exact Deterministic.State.mem_dom.mpr (by rw [ht]; simp)
      · rw [min_eq_right h1]
        have h2 := ρ.state_eq_of_ge hT h1
        rw [h2] at ht
        exact Deterministic.State.mem_dom.mpr (by rw [ht]; simp)
    exact Finset.mem_biUnion.mpr ⟨min t T, Finset.mem_range.mpr (by omega), hti⟩

/-- Every input consistent with the run certificate sees the same states. -/
theorem stateSeq_eq_of_consistent (y : Input n) (hy : State.Consistent y ρ.certificate)
    (t : ℕ) : stateSeq y ρ.act t = ρ.state t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show Action.step y (stateSeq y ρ.act t) (ρ.act t) = Action.step x (ρ.state t) (ρ.act t)
    rw [ih]
    refine Deterministic.Action.step_congr fun i hi => ?_
    have h1 : ρ.state (t + 1) i = some (x i) := by
      rw [state_succ, hi]; simp
    have h2 : ρ.certificate i = some (x i) := (ρ.certificate_eq_some_iff i _).mpr ⟨t + 1, h1⟩
    have hdom : i ∈ ρ.certificate.dom :=
      Deterministic.State.mem_dom.mpr (by rw [h2]; simp)
    have := hy i hdom
    rw [h2] at this
    exact (Option.some.inj this).symm

/-- **Lemma 4** (run certificates). -/
theorem lemma4 (hacc : ρ.Accepting) :
    State.Consistent x ρ.certificate ∧
    ρ.wid ≤ ρ.certificate.size ∧ (ρ.certificate.size : ℕ∞) ≤ ρ.qry ∧
    ∀ y : Input n, State.Consistent y ρ.certificate →
      ∃ ρ' : Run Δ y, ρ'.act = ρ.act ∧ ρ'.Accepting :=
  ⟨ρ.consistent_certificate, ρ.wid_le_certificate_size, ρ.certificate_size_le_qry hacc,
    fun y hy => ⟨ρ.transport Δ y (ρ.stateSeq_eq_of_consistent y hy) ρ.mem, rfl, hacc⟩⟩

end Run

/-! ## Lemma 5 (pruning) and width-bounded facts -/

namespace Algorithm

variable {Δ : Algorithm n}

theorem mem_prune {s : ℕ} {S : State n} {a : Action n} (h : a ∈ (Δ.prune s).acts S) :
    (a ∈ Δ.acts S ∧ (s ≤ S.size → a.isQuery = false)) ∨ a = Action.reject := by
  unfold prune at h
  simp only at h
  split at h
  · left
    simpa [prunedActs] using h
  · right
    simpa using h

/-- **Lemma 5**, first part: `Δ^{≤ s}` is `s`-bounded. -/
theorem prune_isBounded (s : ℕ) : (Δ.prune s).IsBounded s := by
  intro x ρ t
  induction t with
  | zero =>
    show (State.empty : State n).size ≤ s
    simp [Deterministic.State.size, Deterministic.State.dom, Deterministic.State.empty]
  | succ t ih =>
    have hm := mem_prune (ρ.mem t)
    cases ha : ρ.act t with
    | query i =>
      rw [ha] at hm
      have hlt : (ρ.state t).size < s := by
        rcases hm with ⟨_, h2⟩ | h
        · by_contra hc
          have := h2 (not_lt.mp hc)
          simp [Action.isQuery] at this
        · cases h
      rw [Run.size_state_succ_query ρ ha]
      omega
    | forget i =>
      have := Run.size_state_succ_forget ρ ha
      omega
    | accept => rw [ρ.state_succ_of_halting (by rw [ha]; rfl)]; exact ih
    | reject => rw [ρ.state_succ_of_halting (by rw [ha]; rfl)]; exact ih

/-- A run of `Δ^{≤ s}` that accepts is a run of `Δ` with the same actions. -/
theorem acc_of_prune {s : ℕ} {x : Input n} (ρ : Run (Δ.prune s) x) (hacc : ρ.Accepting) :
    ∃ ρ0 : Run Δ x, ρ0.act = ρ.act ∧ ρ0.Accepting ∧ ρ0.wid = ρ.wid := by
  have hne : ∀ t, ρ.act t ≠ Action.reject := by
    intro t ht
    obtain ⟨T, hT, hTa⟩ := Run.Accepting.exists_T hacc
    have hh : (ρ.act t).isHalting = true := by rw [ht]; rfl
    rcases le_total t T with h1 | h1
    · have := ρ.act_add_of_halting hh (T - t)
      rw [Nat.add_sub_cancel' h1, hTa, ht] at this
      cases this
    · have := ρ.act_eq_of_ge hT h1
      rw [hTa, ht] at this
      cases this
  have hmem : ∀ t, ρ.act t ∈ Δ.acts (ρ.state t) := fun t =>
    (mem_prune (ρ.mem t)).elim (fun h => h.1) (fun h => (hne t h).elim)
  refine ⟨ρ.retarget Δ hmem, rfl, hacc, ?_⟩
  exact ρ.transport_wid Δ x (fun _ => rfl) hmem

/-- A run of `Δ` that accepts within width `s` is a run of `Δ^{≤ s}`. -/
theorem prune_of_acc {s : ℕ} {x : Input n} (ρ : Run Δ x) (hw : ρ.wid ≤ s) :
    ∃ ρ' : Run (Δ.prune s) x, ρ'.act = ρ.act ∧ ρ'.wid = ρ.wid ∧
      (ρ.Accepting → ρ'.Accepting) := by
  have hmem : ∀ t, ρ.act t ∈ (Δ.prune s).acts (ρ.state t) := by
    intro t
    have hpr : ρ.act t ∈ Δ.prunedActs s (ρ.state t) := by
      unfold prunedActs
      rw [Finset.mem_filter]
      refine ⟨ρ.mem t, fun hs => ?_⟩
      cases ha : ρ.act t with
      | query i =>
        exfalso
        have h1 := Run.size_state_succ_query ρ ha
        have h2 := Run.size_le_wid ρ (t + 1)
        omega
      | forget i => rfl
      | accept => rfl
      | reject => rfl
    unfold prune
    simp only
    rw [ite_eq_left ⟨_, hpr⟩]
    exact hpr
  exact ⟨ρ.retarget _ hmem, rfl, ρ.transport_wid _ x (fun _ => rfl) hmem, fun h => h⟩

/-- **Lemma 5**: the accepting runs of `Δ^{≤ s}` are the accepting runs of `Δ` of
width at most `s` (identified by their actions). -/
theorem lemma5 (s : ℕ) :
    (Δ.prune s).IsBounded s ∧ ∀ (x : Input n) (a : ℕ → Action n),
      (∃ ρ : Run (Δ.prune s) x, ρ.act = a ∧ ρ.Accepting) ↔
        (∃ ρ : Run Δ x, ρ.act = a ∧ ρ.Accepting ∧ ρ.wid ≤ s) := by
  refine ⟨prune_isBounded s, fun x a => ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, rfl, hacc⟩
    obtain ⟨ρ0, h0, hacc0, hw0⟩ := acc_of_prune ρ hacc
    refine ⟨ρ0, h0, hacc0, ?_⟩
    rw [hw0]
    exact Run.wid_le_of ρ fun t => prune_isBounded s x ρ t
  · rintro ⟨ρ, rfl, hacc, hw⟩
    obtain ⟨ρ', h', _, hacc'⟩ := prune_of_acc ρ hw
    exact ⟨ρ', h', hacc' hacc⟩

/-- Pruning preserves acceptance with a run of width at most `s`. -/
theorem accepts_prune_iff {s : ℕ} {x : Input n} :
    (Δ.prune s).Accepts x ↔ ∃ ρ : Run Δ x, ρ.Accepting ∧ ρ.wid ≤ s := by
  constructor
  · rintro ⟨ρ, hacc⟩
    obtain ⟨ρ0, _, hacc0, hw0⟩ := acc_of_prune ρ hacc
    exact ⟨ρ0, hacc0, by
      rw [hw0]; exact Run.wid_le_of ρ fun t => prune_isBounded s x ρ t⟩
  · rintro ⟨ρ, hacc, hw⟩
    obtain ⟨ρ', _, _, hacc'⟩ := prune_of_acc ρ hw
    exact ⟨ρ', hacc' hacc⟩

/-- `Δ(x).wid ≤ w` iff some accepting run has width `≤ w`. -/
theorem wid_le_iff {x : Input n} (h : Δ.Accepts x) (w : ℕ) :
    Δ.wid x ≤ w ↔ ∃ ρ : Run Δ x, ρ.Accepting ∧ ρ.wid ≤ w := by
  constructor
  · intro hw
    obtain ⟨ρ0, hρ0, he⟩ := exists_run_min h (fun ρ => (ρ.wid : ℕ∞))
    have he' : (ρ0.wid : ℕ∞) = Δ.wid x := he
    exact ⟨ρ0, hρ0, Nat.cast_le.mp (he'.trans_le hw)⟩
  · rintro ⟨ρ, hρ, hw⟩
    exact le_trans (wid_le_run hρ) (Nat.cast_le.mpr hw)

/-- **Lemma 5**, consequence: pruning a decider of width `≤ s` gives an `s`-bounded
decider. -/
theorem prune_decides {Ln : Set (Input n)} (hd : Δ.Decides Ln) {s : ℕ}
    (hw : Δ.Nwid ≤ s) : (Δ.prune s).Decides Ln := by
  refine ⟨fun x hx => ?_, fun x hx hacc => ?_⟩
  · have hacc := hd.1 x hx
    have : Δ.wid x ≤ s := le_trans (le_iSup (fun x : {x // Δ.Accepts x} => Δ.wid x.val)
      ⟨x, hacc⟩) hw
    exact accepts_prune_iff.mpr ((wid_le_iff hacc s).mp this)
  · obtain ⟨ρ, hρ, _⟩ := accepts_prune_iff.mp hacc
    exact hd.2 x hx ⟨ρ, hρ⟩

/-- An `s`-bounded algorithm has `N^wid ≤ s`. -/
theorem Nwid_le_of_isBounded {s : ℕ} (hb : Δ.IsBounded s) : Δ.Nwid ≤ s := by
  refine iSup_le fun x => ?_
  obtain ⟨ρ, hρ⟩ := x.2
  exact le_trans (wid_le_run hρ)
    (Nat.cast_le.mpr (Run.wid_le_of ρ fun t => hb x.1 ρ t))

theorem Nwid_le_n : Δ.Nwid ≤ n :=
  iSup_le fun x => wid_le_n x.2

/-- Every cost is finite when `N^wid ≤ w`: the step bound for `N^tim`, `N^qry`, `N^fgt`. -/
theorem Ntim_le_bound {w : ℕ} (hw : Δ.Nwid ≤ w) :
    Δ.Ntim ≤ (((∑ k ∈ Finset.range (w + 1), n.choose k) - 1 : ℕ) : ℕ∞) :=
  iSup_le fun x => lemma3 x.2 w (le_trans (le_iSup (fun x : {x // Δ.Accepts x} =>
    Δ.wid x.val) x) hw)

theorem Nqry_le_bound {w : ℕ} (hw : Δ.Nwid ≤ w) :
    Δ.Nqry ≤ (((∑ k ∈ Finset.range (w + 1), n.choose k) - 1 : ℕ) : ℕ∞) :=
  iSup_le fun x => lemma3_qry x.2 w (le_trans (le_iSup (fun x : {x // Δ.Accepts x} =>
    Δ.wid x.val) x) hw)

theorem Nfgt_le_bound {w : ℕ} (hw : Δ.Nwid ≤ w) :
    Δ.Nfgt ≤ (((∑ k ∈ Finset.range (w + 1), n.choose k) - 1 : ℕ) : ℕ∞) :=
  iSup_le fun x => lemma3_fgt x.2 w (le_trans (le_iSup (fun x : {x // Δ.Accepts x} =>
    Δ.wid x.val) x) hw)

theorem Nqry_le_Ntim : Δ.Nqry ≤ Δ.Ntim :=
  iSup_mono fun x => qry_le_tim x.2

theorem Nfgt_le_Ntim : Δ.Nfgt ≤ Δ.Ntim :=
  iSup_mono fun x => fgt_le_tim x.2

end Algorithm

/-! ## Relation to the deterministic model (Proposition 7) -/

section Bridge

variable (δ : Deterministic.Algorithm n)

theorem stateSeq_det (x : Input n) :
    ∀ t, stateSeq x (fun t => δ.act (δ.state x t)) t = δ.state x t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show Action.step x (stateSeq x (fun t => δ.act (δ.state x t)) t) _ = _
    rw [ih]
    rfl

/-- The run of a deterministic algorithm, as a run of any `Δ` allowing its actions. -/
def Run.ofDet (Δ : Algorithm n) (x : Input n)
    (h : ∀ t, δ.act (δ.state x t) ∈ Δ.acts (δ.state x t)) : Run Δ x where
  act t := δ.act (δ.state x t)
  mem t := by rw [stateSeq_det]; exact h t
  stays t ht := by
    have : δ.state x (t + 1) = δ.state x t :=
      Deterministic.Algorithm.state_succ_of_halting δ x ht
    show δ.act (δ.state x (t + 1)) = δ.act (δ.state x t)
    rw [this]

variable {δ}

theorem Run.ofDet_state (Δ : Algorithm n) (x : Input n)
    (h : ∀ t, δ.act (δ.state x t) ∈ Δ.acts (δ.state x t)) (t : ℕ) :
    (Run.ofDet δ Δ x h).state t = δ.state x t := stateSeq_det δ x t

theorem Run.ofDet_haltTime (Δ : Algorithm n) (x : Input n)
    (h : ∀ t, δ.act (δ.state x t) ∈ Δ.acts (δ.state x t)) :
    (Run.ofDet δ Δ x h).haltTime = δ.haltTime x := rfl

theorem Run.ofDet_tim (Δ : Algorithm n) (x : Input n)
    (h : ∀ t, δ.act (δ.state x t) ∈ Δ.acts (δ.state x t)) :
    (Run.ofDet δ Δ x h).tim = δ.tim x := rfl

theorem Run.ofDet_qry (Δ : Algorithm n) (x : Input n)
    (h : ∀ t, δ.act (δ.state x t) ∈ Δ.acts (δ.state x t)) :
    (Run.ofDet δ Δ x h).qry = δ.qry x := rfl

theorem Run.ofDet_fgt (Δ : Algorithm n) (x : Input n)
    (h : ∀ t, δ.act (δ.state x t) ∈ Δ.acts (δ.state x t)) :
    (Run.ofDet δ Δ x h).fgt = δ.fgt x := rfl

theorem Run.ofDet_wid (Δ : Algorithm n) (x : Input n)
    (h : ∀ t, δ.act (δ.state x t) ∈ Δ.acts (δ.state x t)) :
    (Run.ofDet δ Δ x h).wid = δ.wid x := by
  unfold Run.wid Deterministic.Algorithm.wid
  congr 1
  funext t
  rw [Run.ofDet_state]

theorem Run.ofDet_accepting (Δ : Algorithm n) (x : Input n)
    (h : ∀ t, δ.act (δ.state x t) ∈ Δ.acts (δ.state x t)) :
    (Run.ofDet δ Δ x h).Accepting ↔ δ.output x = some true := by
  constructor
  · intro hacc
    obtain ⟨T, hT, hTa⟩ := Run.Accepting.exists_T hacc
    have hT' : δ.haltTime x = some T := hT
    rw [Deterministic.Algorithm.output_of_haltTime hT']
    have : δ.act (δ.state x T) = Action.accept := hTa
    simp [this]
  · intro ho
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (Deterministic.Algorithm.halts_of_output ho)
    rw [Deterministic.Algorithm.output_of_haltTime hT] at ho
    refine ⟨T, ?_⟩
    have : decide (δ.act (δ.state x T) = Action.accept) = true := Option.some.inj ho
    exact of_decide_eq_true this

end Bridge

namespace Algorithm

variable {δ : Deterministic.Algorithm n}

/-- Every run of `ofDeterministic δ` is the run of `δ`. -/
theorem ofDet_run_eq (x : Input n) (ρ : Run (Algorithm.ofDeterministic δ) x) :
    ∀ t, ρ.state t = δ.state x t ∧ ρ.act t = δ.act (δ.state x t) := by
  intro t
  induction t with
  | zero => exact ⟨rfl, by
      have := ρ.mem 0
      exact Finset.mem_singleton.mp this⟩
  | succ t ih =>
    have hs : ρ.state (t + 1) = δ.state x (t + 1) := by
      rw [Run.state_succ, ih.1, ih.2]; rfl
    refine ⟨hs, ?_⟩
    have := Finset.mem_singleton.mp (ρ.mem (t + 1))
    rw [this]
    show δ.act (ρ.state (t + 1)) = _
    rw [hs]

theorem ofDet_allowed (x : Input n) (t : ℕ) :
    δ.act (δ.state x t) ∈ (Algorithm.ofDeterministic δ).acts (δ.state x t) :=
  Finset.mem_singleton_self _

/-- `ofDeterministic δ` accepts `x` iff `δ` does. -/
theorem ofDet_accepts_iff (x : Input n) :
    (Algorithm.ofDeterministic δ).Accepts x ↔ δ.output x = some true := by
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨T, hT, hTa⟩ := Run.Accepting.exists_T hρ
    have hh := (Run.haltTime_eq_some ρ T).mp hT
    have e : ∀ t, ρ.act t = δ.act (δ.state x t) := fun t => (ofDet_run_eq x ρ t).2
    have hT' : δ.haltTime x = some T := by
      rw [Deterministic.Algorithm.haltTime_eq_some]
      refine ⟨by rw [← e]; exact hh.1, fun t ht => by rw [← e]; exact hh.2 t ht⟩
    rw [Deterministic.Algorithm.output_of_haltTime hT']
    rw [e] at hTa
    simp [hTa]
  · intro ho
    exact ⟨Run.ofDet δ _ x (ofDet_allowed x), (Run.ofDet_accepting _ x _).mpr ho⟩

theorem ofDet_decides {Ln : Set (Input n)} (h : δ.Decides Ln) :
    (Algorithm.ofDeterministic δ).Decides Ln := by
  refine ⟨fun x hx => ?_, fun x hx hacc => ?_⟩
  · exact (ofDet_accepts_iff x).mpr ((h x).1 hx)
  · have := (ofDet_accepts_iff x).mp hacc
    rw [(h x).2 hx] at this
    cases this

theorem ofDet_isBounded {s : ℕ} (hb : δ.Dwid ≤ s) :
    (Algorithm.ofDeterministic δ).IsBounded s := by
  intro x ρ t
  rw [(ofDet_run_eq x ρ t).1]
  exact le_trans (Deterministic.Algorithm.size_le_wid δ x t)
    (le_trans (Deterministic.Algorithm.wid_le_Dwid δ x) hb)

theorem ofDet_run_accepting (x : Input n) (h : (Algorithm.ofDeterministic δ).Accepts x) :
    (Run.ofDet δ (Algorithm.ofDeterministic δ) x (ofDet_allowed x)).Accepting :=
  (Run.ofDet_accepting _ x _).mpr ((ofDet_accepts_iff x).mp h)

theorem ofDet_qry_le (x : Input n) (h : (Algorithm.ofDeterministic δ).Accepts x) :
    (Algorithm.ofDeterministic δ).qry x ≤ δ.qry x :=
  le_trans (qry_le_run (ofDet_run_accepting x h)) (le_of_eq (Run.ofDet_qry _ x _))

theorem ofDet_fgt_le (x : Input n) (h : (Algorithm.ofDeterministic δ).Accepts x) :
    (Algorithm.ofDeterministic δ).fgt x ≤ δ.fgt x :=
  le_trans (fgt_le_run (ofDet_run_accepting x h)) (le_of_eq (Run.ofDet_fgt _ x _))

theorem ofDet_tim_le (x : Input n) (h : (Algorithm.ofDeterministic δ).Accepts x) :
    (Algorithm.ofDeterministic δ).tim x ≤ δ.tim x :=
  le_trans (tim_le_run (ofDet_run_accepting x h)) (le_of_eq (Run.ofDet_tim _ x _))

theorem ofDet_wid_le (x : Input n) (h : (Algorithm.ofDeterministic δ).Accepts x) :
    (Algorithm.ofDeterministic δ).wid x ≤ (δ.wid x : ℕ∞) :=
  le_trans (wid_le_run (ofDet_run_accepting x h))
    (le_of_eq (congrArg _ (Run.ofDet_wid _ x _)))

theorem ofDet_Nqry_le : (Algorithm.ofDeterministic δ).Nqry ≤ δ.Dqry :=
  iSup_le fun x => le_trans (ofDet_qry_le x.1 x.2) (le_iSup (fun x => δ.qry x) x.1)

theorem ofDet_Nfgt_le : (Algorithm.ofDeterministic δ).Nfgt ≤ δ.Dfgt :=
  iSup_le fun x => le_trans (ofDet_fgt_le x.1 x.2) (le_iSup (fun x => δ.fgt x) x.1)

theorem ofDet_Ntim_le : (Algorithm.ofDeterministic δ).Ntim ≤ δ.Dtim :=
  iSup_le fun x => le_trans (ofDet_tim_le x.1 x.2) (le_iSup (fun x => δ.tim x) x.1)

theorem ofDet_Nwid_le : (Algorithm.ofDeterministic δ).Nwid ≤ (δ.Dwid : ℕ∞) :=
  iSup_le fun x => le_trans (ofDet_wid_le x.1 x.2)
    (Nat.cast_le.mpr (Deterministic.Algorithm.wid_le_Dwid δ x.1))

theorem ofDet_cost_le (r : Resource) :
    cost r (Algorithm.ofDeterministic δ) ≤ Deterministic.Resource.cost r δ := by
  cases r
  · exact ofDet_Nqry_le
  · exact ofDet_Nfgt_le
  · exact ofDet_Ntim_le

end Algorithm

/-- `N^res_s(L)(n) ≤ D^res_s(L)(n)`. -/
theorem Nres_le_Dres (r : Resource) (s : ℕ) (L : Language Bool) (n : ℕ) :
    Nres r s L n ≤ Deterministic.Dres r s L n := by
  refine le_iInf fun δ => ?_
  exact iInf_le_of_le
    ⟨Algorithm.ofDeterministic δ.val, Algorithm.ofDet_decides δ.property.1,
      Algorithm.ofDet_isBounded δ.property.2⟩
    (Algorithm.ofDet_cost_le r)

theorem NwidL_le_DwidL (L : Language Bool) (n : ℕ) :
    NwidL L n ≤ Deterministic.DwidL L n := by
  refine le_iInf fun δ => ?_
  exact iInf_le_of_le
    ⟨Algorithm.ofDeterministic δ.val, Algorithm.ofDet_decides δ.property⟩
    Algorithm.ofDet_Nwid_le

/-! #### Complements: swapping `accept` and `reject` -/

/-- Swap `accept` and `reject`. -/
def swapAct : Action n → Action n
  | .accept => .reject
  | .reject => .accept
  | a => a

@[simp] theorem isHalting_swapAct (a : Action n) : (swapAct a).isHalting = a.isHalting := by
  cases a <;> rfl

@[simp] theorem isQuery_swapAct (a : Action n) : (swapAct a).isQuery = a.isQuery := by
  cases a <;> rfl

@[simp] theorem isForget_swapAct (a : Action n) : (swapAct a).isForget = a.isForget := by
  cases a <;> rfl

theorem step_swapAct (x : Input n) (S : State n) (a : Action n) :
    (swapAct a).step x S = a.step x S := by
  cases a <;> rfl

/-- The deterministic algorithm with `accept` and `reject` swapped. -/
def swapAlg (δ : Deterministic.Algorithm n) : Deterministic.Algorithm n where
  act S := swapAct (δ.act S)
  applicable S := by
    have h := δ.applicable S
    cases ha : δ.act S <;> rw [ha] at h <;> simp [swapAct, Action.Applicable] at h ⊢ <;> exact h

@[simp] theorem swapAlg_act (δ : Deterministic.Algorithm n) (S : State n) :
    (swapAlg δ).act S = swapAct (δ.act S) := rfl

section Swap

variable (δ : Deterministic.Algorithm n) (x : Input n)

theorem state_swapAlg (t : ℕ) : (swapAlg δ).state x t = δ.state x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Deterministic.Algorithm.state_succ, Deterministic.Algorithm.state_succ, ih]
    exact step_swapAct x _ _

theorem haltTime_swapAlg : (swapAlg δ).haltTime x = δ.haltTime x := by
  cases h : δ.haltTime x with
  | none =>
    rw [Deterministic.Algorithm.haltTime_eq_none] at h ⊢
    intro t
    have := h t
    simpa [swapAlg_act, state_swapAlg] using this
  | some T =>
    rw [Deterministic.Algorithm.haltTime_eq_some] at h ⊢
    simpa [swapAlg_act, state_swapAlg] using h

theorem horizon_swapAlg : (swapAlg δ).horizon x = δ.horizon x := by
  unfold Deterministic.Algorithm.horizon
  rw [haltTime_swapAlg]

theorem qry_swapAlg : (swapAlg δ).qry x = δ.qry x := by
  unfold Deterministic.Algorithm.qry
  rw [horizon_swapAlg]
  congr 1
  ext t
  simp [swapAlg_act, state_swapAlg]

theorem fgt_swapAlg : (swapAlg δ).fgt x = δ.fgt x := by
  unfold Deterministic.Algorithm.fgt
  rw [horizon_swapAlg]
  congr 1
  ext t
  simp [swapAlg_act, state_swapAlg]

theorem tim_swapAlg : (swapAlg δ).tim x = δ.tim x := by
  unfold Deterministic.Algorithm.tim
  rw [horizon_swapAlg]

theorem wid_swapAlg : (swapAlg δ).wid x = δ.wid x := by
  unfold Deterministic.Algorithm.wid
  congr 1
  funext t
  rw [state_swapAlg]

theorem output_swapAlg {b : Bool} (h : δ.output x = some b) :
    (swapAlg δ).output x = some (!b) := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (Deterministic.Algorithm.halts_of_output h)
  have hh := (Deterministic.Algorithm.haltTime_eq_some δ x T).mp hT
  rw [Deterministic.Algorithm.output_of_haltTime hT] at h
  rw [Deterministic.Algorithm.output_of_haltTime (by rw [haltTime_swapAlg]; exact hT)]
  rw [state_swapAlg]
  have hb := Option.some.inj h
  cases ha : δ.act (δ.state x T) with
  | query i => rw [ha] at hh; simp [Action.isHalting] at hh
  | forget i => rw [ha] at hh; simp [Action.isHalting] at hh
  | accept => rw [ha] at hb; simp at hb; subst hb; simp [swapAlg_act, swapAct, ha]
  | reject => rw [ha] at hb; simp at hb; subst hb; simp [swapAlg_act, swapAct, ha]

end Swap

theorem swapAlg_decides {δ : Deterministic.Algorithm n} {Ln : Set (Input n)}
    (h : δ.Decides Ln) : (swapAlg δ).Decides Lnᶜ := by
  intro x
  constructor
  · intro hx
    have := output_swapAlg δ x ((h x).2 hx)
    simpa using this
  · intro hx
    have hx' : x ∈ Ln := by simpa using hx
    have := output_swapAlg δ x ((h x).1 hx')
    simpa using this

theorem swapAlg_Dwid (δ : Deterministic.Algorithm n) : (swapAlg δ).Dwid = δ.Dwid := by
  unfold Deterministic.Algorithm.Dwid
  congr 1
  funext x
  exact wid_swapAlg δ x

theorem swapAlg_cost (δ : Deterministic.Algorithm n) (r : Resource) :
    Deterministic.Resource.cost r (swapAlg δ) = Deterministic.Resource.cost r δ := by
  cases r
  · show (swapAlg δ).Dqry = δ.Dqry
    unfold Deterministic.Algorithm.Dqry
    congr 1; funext x; exact qry_swapAlg δ x
  · show (swapAlg δ).Dfgt = δ.Dfgt
    unfold Deterministic.Algorithm.Dfgt
    congr 1; funext x; exact fgt_swapAlg δ x
  · show (swapAlg δ).Dtim = δ.Dtim
    unfold Deterministic.Algorithm.Dtim
    congr 1; funext x; exact tim_swapAlg δ x

theorem langSlice_compl (L : Language Bool) (n : ℕ) :
    langSlice Lᶜ n = (langSlice L n)ᶜ := by
  ext x
  exact Iff.rfl

/-- Deterministic complexity is closed under complement. -/
theorem Dres_compl_le (r : Resource) (s : ℕ) (L : Language Bool) (n : ℕ) :
    Deterministic.Dres r s Lᶜ n ≤ Deterministic.Dres r s L n := by
  refine le_iInf fun δ => ?_
  refine iInf_le_of_le ⟨swapAlg δ.val, ?_, ?_⟩ (le_of_eq (swapAlg_cost δ.val r))
  · rw [langSlice_compl]
    exact swapAlg_decides δ.property.1
  · unfold Deterministic.Algorithm.IsBounded
    rw [swapAlg_Dwid]
    exact δ.property.2

theorem DwidL_compl_le (L : Language Bool) (n : ℕ) :
    Deterministic.DwidL Lᶜ n ≤ Deterministic.DwidL L n := by
  refine le_iInf fun δ => ?_
  refine iInf_le_of_le ⟨swapAlg δ.val, ?_⟩ (le_of_eq (by rw [swapAlg_Dwid]))
  rw [langSlice_compl]
  exact swapAlg_decides δ.property

/-- **Proposition 7.1**: `N^res_s(L)(n) ≤ D^res_s(L)(n)`, and the same for `Lᶜ`. -/
theorem prop7_1 (r : Resource) (s : ℕ) (L : Language Bool) (n : ℕ) :
    Nres r s L n ≤ Deterministic.Dres r s L n ∧
      Nres r s Lᶜ n ≤ Deterministic.Dres r s L n ∧
      Cres r s L n ≤ Deterministic.Dres r s L n :=
  ⟨Nres_le_Dres r s L n,
    le_trans (Nres_le_Dres r s Lᶜ n) (Dres_compl_le r s L n),
    max_le (Nres_le_Dres r s L n)
      (le_trans (Nres_le_Dres r s Lᶜ n) (Dres_compl_le r s L n))⟩

/-- **Proposition 7.2**: `N^wid(L)(n) ≤ D^wid(L)(n)`, and the same for `Lᶜ`. -/
theorem prop7_2 (L : Language Bool) (n : ℕ) :
    NwidL L n ≤ Deterministic.DwidL L n ∧ NwidL Lᶜ n ≤ Deterministic.DwidL L n :=
  ⟨NwidL_le_DwidL L n, le_trans (NwidL_le_DwidL Lᶜ n) (DwidL_compl_le L n)⟩

/-! ## Certificates -/

section Certificates

variable {Ln : Set (Input n)}

/-- The state remembering all of `x`. -/
def fullState (x : Input n) : State n := fun i => some (x i)

/-- The full state `x` is a certificate for `x`. -/
theorem isCertificateFor_full (x : Input n) :
    IsCertificateFor Ln x (fullState x) := by
  refine ⟨fun i _ => rfl, fun y hy => ?_⟩
  have : y = x := by
    funext i
    have hi : i ∈ (fullState x).dom :=
      Deterministic.State.mem_dom.mpr (by simp [fullState])
    have := hy i hi
    simp only [fullState, Option.some.injEq] at this
    exact this.symm
  rw [this]

theorem size_full (x : Input n) : (fullState x).size = n := by
  unfold Deterministic.State.size Deterministic.State.dom fullState
  simp

theorem certAt_le_size {x : Input n} {σ : State n} (h : IsCertificateFor Ln x σ) :
    certAt Ln x ≤ σ.size :=
  Nat.sInf_le ⟨σ, h, rfl⟩

theorem certAt_le_n (x : Input n) : certAt Ln x ≤ n := by
  have := certAt_le_size (Ln := Ln) (isCertificateFor_full x)
  rwa [size_full] at this

theorem exists_min_cert (x : Input n) :
    ∃ σ : State n, IsCertificateFor Ln x σ ∧ σ.size = certAt Ln x := by
  have hne : {k | ∃ σ : State n, IsCertificateFor Ln x σ ∧ σ.size = k}.Nonempty :=
    ⟨n, _, isCertificateFor_full x, size_full x⟩
  exact Nat.sInf_mem hne

theorem certAt_le_cert1 {x : Input n} (hx : x ∈ Ln) : certAt Ln x ≤ cert1 Ln := by
  unfold cert1
  exact Finset.le_sup (f := certAt Ln) (by simp [hx])

theorem certAt_le_cert0 {x : Input n} (hx : x ∉ Ln) : certAt Ln x ≤ cert0 Ln := by
  unfold cert0
  exact Finset.le_sup (f := certAt Ln) (by simp [hx])

theorem cert1_le_of_forall {m : ℕ} (h : ∀ x ∈ Ln, certAt Ln x ≤ m) : cert1 Ln ≤ m := by
  unfold cert1
  exact Finset.sup_le fun x hx => h x (by simpa using hx)

theorem cert0_le_of_forall {m : ℕ} (h : ∀ x ∉ Ln, certAt Ln x ≤ m) : cert0 Ln ≤ m := by
  unfold cert0
  exact Finset.sup_le fun x hx => h x (by simpa using hx)

theorem cert1_le_n : cert1 Ln ≤ n := cert1_le_of_forall fun x _ => certAt_le_n x

theorem cert0_le_n : cert0 Ln ≤ n := cert0_le_of_forall fun x _ => certAt_le_n x

theorem cert1_le_enat_of_forall {M : ℕ∞} (h : ∀ x ∈ Ln, (certAt Ln x : ℕ∞) ≤ M) :
    (cert1 Ln : ℕ∞) ≤ M := by
  induction M using ENat.recTopCoe with
  | top => exact le_top
  | coe m => exact Nat.cast_le.mpr (cert1_le_of_forall fun x hx => Nat.cast_le.mp (h x hx))

theorem isCertificateFor_compl {x : Input n} {σ : State n} :
    IsCertificateFor Lnᶜ x σ ↔ IsCertificateFor Ln x σ := by
  unfold IsCertificateFor
  simp only [Set.mem_compl_iff, not_iff_not]

theorem certAt_compl (x : Input n) : certAt Lnᶜ x = certAt Ln x := by
  unfold certAt
  simp only [isCertificateFor_compl]

theorem cert1_compl : cert1 Lnᶜ = cert0 Ln := by
  unfold cert1 cert0
  refine Finset.sup_congr ?_ fun x _ => certAt_compl x
  ext x
  simp

theorem cert0_compl : cert0 Lnᶜ = cert1 Ln := by
  unfold cert1 cert0
  refine Finset.sup_congr ?_ fun x _ => certAt_compl x
  ext x
  simp

end Certificates

/-! ## The greedy deterministic algorithm querying the positions of a state -/

open Classical in
/-- Query the least position of `σ` not yet remembered; accept when all are. -/
noncomputable def greedyAlg (σ : State n) : Deterministic.Algorithm n where
  act S :=
    if h : (σ.dom \ S.dom).Nonempty then Action.query ((σ.dom \ S.dom).min' h)
    else Action.accept
  applicable S := by
    by_cases h : (σ.dom \ S.dom).Nonempty
    · rw [dite_eq_left h]
      have := Finset.min'_mem _ h
      rw [Finset.mem_sdiff] at this
      exact this.2
    · rw [dite_eq_right h]
      trivial

section Greedy

variable (σ : State n) (x : Input n)

theorem greedy_state :
    ∀ t ≤ σ.size, ((greedyAlg σ).state x t).dom ⊆ σ.dom ∧
      ((greedyAlg σ).state x t).size = t := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · intro i hi
      exact absurd (Deterministic.State.mem_dom.mp hi) (by simp [Deterministic.Algorithm.state,
        Deterministic.State.empty])
    · simp [Deterministic.Algorithm.state, Deterministic.State.size,
        Deterministic.State.dom, Deterministic.State.empty]
  | succ t ih =>
    intro ht
    obtain ⟨hsub, hsz⟩ := ih (by omega)
    have hne : (σ.dom \ ((greedyAlg σ).state x t).dom).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h
      rw [Finset.sdiff_eq_empty_iff_subset] at h
      have := Finset.card_le_card h
      change σ.size ≤ ((greedyAlg σ).state x t).size at this
      omega
    have hact : (greedyAlg σ).act ((greedyAlg σ).state x t) =
        Action.query ((σ.dom \ ((greedyAlg σ).state x t).dom).min' hne) := by
      show dite _ _ _ = _
      rw [dite_eq_left hne]
    have hmem := Finset.min'_mem _ hne
    rw [Finset.mem_sdiff] at hmem
    have hstep : (greedyAlg σ).state x (t + 1) =
        Function.update ((greedyAlg σ).state x t)
          ((σ.dom \ ((greedyAlg σ).state x t).dom).min' hne)
          (some (x ((σ.dom \ ((greedyAlg σ).state x t).dom).min' hne))) := by
      rw [Deterministic.Algorithm.state_succ, hact]
      rfl
    rw [hstep]
    refine ⟨?_, ?_⟩
    · rw [Deterministic.State.dom_update_some]
      exact Finset.insert_subset hmem.1 hsub
    · rw [Deterministic.State.size_update_some _ _ _ hmem.2, hsz]

theorem greedy_act_lt {t : ℕ} (ht : t < σ.size) :
    ∃ i, (greedyAlg σ).act ((greedyAlg σ).state x t) = Action.query i ∧
      i ∉ ((greedyAlg σ).state x t).dom ∧ i ∈ σ.dom := by
  obtain ⟨hsub, hsz⟩ := greedy_state σ x t ht.le
  have hne : (σ.dom \ ((greedyAlg σ).state x t).dom).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [Finset.sdiff_eq_empty_iff_subset] at h
    have := Finset.card_le_card h
    change σ.size ≤ ((greedyAlg σ).state x t).size at this
    omega
  have hmem := Finset.min'_mem _ hne
  rw [Finset.mem_sdiff] at hmem
  exact ⟨_, by show dite _ _ _ = _; rw [dite_eq_left hne], hmem.2, hmem.1⟩

theorem greedy_act_eq :
    (greedyAlg σ).act ((greedyAlg σ).state x σ.size) = Action.accept ∧
      ((greedyAlg σ).state x σ.size).dom = σ.dom := by
  obtain ⟨hsub, hsz⟩ := greedy_state σ x σ.size le_rfl
  have hdom : ((greedyAlg σ).state x σ.size).dom = σ.dom :=
    Finset.eq_of_subset_of_card_le hsub (by
      have h2 : ((greedyAlg σ).state x σ.size).dom.card = σ.size := hsz
      show σ.size ≤ ((greedyAlg σ).state x σ.size).dom.card
      omega)
  refine ⟨?_, hdom⟩
  have hne : ¬ (σ.dom \ ((greedyAlg σ).state x σ.size).dom).Nonempty := by
    rw [hdom]; simp
  show dite _ _ _ = _
  rw [dite_eq_right hne]

theorem greedy_state_ge {k t : ℕ} (hk : k = σ.size) (ht : k ≤ t) :
    (greedyAlg σ).state x t = (greedyAlg σ).state x k := by
  subst hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Deterministic.Algorithm.state_succ_of_halting, ih (by omega)]
    rw [ih (by omega)]
    rw [(greedy_act_eq σ x).1]
    rfl

theorem greedy_halting_iff (t : ℕ) :
    ((greedyAlg σ).act ((greedyAlg σ).state x t)).isHalting = true ↔ σ.size ≤ t := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨i, hi, _⟩ := greedy_act_lt σ x (not_le.mp hc)
    rw [hi] at h
    simp [Action.isHalting] at h
  · intro h
    rw [greedy_state_ge σ x rfl h, (greedy_act_eq σ x).1]
    rfl

end Greedy

/-! ## The guess-and-verify algorithm -/

open Classical in
/-- Guess a state, query its positions, and accept once the state is a 1-certificate;
reject if `c` bits do not suffice. -/
noncomputable def guessVerify (Ln : Set (Input n)) (c : ℕ) (hc : c ≤ n) : Algorithm n where
  acts S :=
    if IsOneCertificate Ln S then {Action.accept}
    else if S.size < c then (Finset.univ.filter fun i => i ∉ S.dom).image Action.query
    else {Action.reject}
  nonempty S := by
    by_cases h1 : IsOneCertificate Ln S
    · simp [h1]
    · by_cases h2 : S.size < c
      · obtain ⟨i, hi⟩ : ∃ i, i ∉ S.dom := by
          by_contra hcon
          push Not at hcon
          have : S.dom = Finset.univ := Finset.eq_univ_of_forall hcon
          have h3 : S.size = n := by
            change S.dom.card = n
            rw [this]; simp
          omega
        simp only [h1, h2, ite_false, ite_true]
        exact ⟨Action.query i, Finset.mem_image.mpr ⟨i, by simpa using hi, rfl⟩⟩
      · simp [h1, h2]
  applicable S a ha := by
    by_cases h1 : IsOneCertificate Ln S
    · simp only [h1, ite_true, Finset.mem_singleton] at ha
      rw [ha]; trivial
    · by_cases h2 : S.size < c
      · simp only [h1, h2, ite_false, ite_true, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at ha
        obtain ⟨i, hi, rfl⟩ := ha
        exact hi
      · simp only [h1, h2, ite_false, Finset.mem_singleton] at ha
        rw [ha]; trivial

section GuessVerify

variable {Ln : Set (Input n)} {c : ℕ} {hc : c ≤ n}

theorem mem_guessVerify {S : State n} {a : Action n}
    (h : a ∈ (guessVerify Ln c hc).acts S) :
    (IsOneCertificate Ln S ∧ a = Action.accept) ∨
    (¬ IsOneCertificate Ln S ∧ S.size < c ∧ ∃ i, i ∉ S.dom ∧ a = Action.query i) ∨
    (¬ IsOneCertificate Ln S ∧ ¬ S.size < c ∧ a = Action.reject) := by
  by_cases h1 : IsOneCertificate Ln S
  · left
    simp only [guessVerify, h1, ite_true, Finset.mem_singleton] at h
    exact ⟨h1, h⟩
  · by_cases h2 : S.size < c
    · right; left
      simp only [guessVerify, h1, h2, ite_false, ite_true, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨h1, h2, i, hi, rfl⟩
    · right; right
      simp only [guessVerify, h1, h2, ite_false, Finset.mem_singleton] at h
      exact ⟨h1, h2, h⟩

theorem accept_mem_guessVerify {S : State n} (h : IsOneCertificate Ln S) :
    Action.accept ∈ (guessVerify Ln c hc).acts S := by
  simp [guessVerify, h]

theorem query_mem_guessVerify {S : State n} {i : Fin n} (h1 : ¬ IsOneCertificate Ln S)
    (h2 : S.size < c) (hi : i ∉ S.dom) :
    Action.query i ∈ (guessVerify Ln c hc).acts S := by
  simp only [guessVerify, h1, h2, ite_false, ite_true, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨i, hi, rfl⟩

/-- Every run of `guessVerify` stays within `c` bits. -/
theorem guessVerify_isBounded : (guessVerify Ln c hc).IsBounded c := by
  intro x ρ t
  induction t with
  | zero =>
    show (State.empty : State n).size ≤ c
    simp [Deterministic.State.size, Deterministic.State.dom, Deterministic.State.empty]
  | succ t ih =>
    have hm := mem_guessVerify (ρ.mem t)
    cases ha : ρ.act t with
    | query i =>
      rw [ha] at hm
      have hlt : (ρ.state t).size < c := by
        rcases hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
        · cases h
        · exact h
        · cases h
      rw [Run.size_state_succ_query ρ ha]
      omega
    | forget i =>
      have := Run.size_state_succ_forget ρ ha
      omega
    | accept => rw [ρ.state_succ_of_halting (by rw [ha]; rfl)]; exact ih
    | reject => rw [ρ.state_succ_of_halting (by rw [ha]; rfl)]; exact ih

/-- Soundness: accepting runs of `guessVerify` only occur on members. -/
theorem guessVerify_sound {x : Input n} (ρ : Run (guessVerify Ln c hc) x)
    (hacc : ρ.Accepting) : x ∈ Ln := by
  obtain ⟨T, _, hTa⟩ := Run.Accepting.exists_T hacc
  have hm := mem_guessVerify (ρ.mem T)
  rw [hTa] at hm
  rcases hm with ⟨h, _⟩ | ⟨_, _, i, _, h⟩ | ⟨_, _, h⟩
  · exact h x (ρ.consistent_state T)
  · cases h
  · cases h

/-- Completeness, with the cost of the accepting run. -/
theorem guessVerify_run {x : Input n} (hx : x ∈ Ln) (hcx : certAt Ln x ≤ c) :
    ∃ ρ : Run (guessVerify Ln c hc) x, ρ.Accepting ∧ ρ.qry = (certAt Ln x : ℕ∞) ∧
      ρ.fgt = 0 ∧ ρ.tim = (certAt Ln x : ℕ∞) := by
  obtain ⟨σ, hσ, hsz⟩ := exists_min_cert (Ln := Ln) x
  set δ := greedyAlg σ with hδ
  have hmem : ∀ t, δ.act (δ.state x t) ∈ (guessVerify Ln c hc).acts (δ.state x t) := by
    intro t
    by_cases ht : t < σ.size
    · obtain ⟨i, hi, hnot, _⟩ := greedy_act_lt σ x ht
      rw [hi]
      refine query_mem_guessVerify (fun hcert => ?_) ?_ hnot
      · have hcf : IsCertificateFor Ln x (δ.state x t) :=
          ⟨Deterministic.Algorithm.consistent_state δ x t,
            fun y hy => ⟨fun _ => hx, fun _ => hcert y hy⟩⟩
        have h1 := certAt_le_size hcf
        have h2 : (δ.state x t).size = t := (greedy_state σ x t ht.le).2
        omega
      · have h2 : (δ.state x t).size = t := (greedy_state σ x t ht.le).2
        omega
    · have hge : σ.size ≤ t := not_lt.mp ht
      rw [greedy_state_ge σ x rfl hge, (greedy_act_eq σ x).1]
      refine accept_mem_guessVerify fun y hy => ?_
      have hS : δ.state x σ.size = σ :=
        Deterministic.State.eq_of_dom_eq (Deterministic.Algorithm.consistent_state δ x _)
          hσ.1 (greedy_act_eq σ x).2
      rw [hS] at hy
      exact (hσ.2 y hy).mpr hx
  let ρ : Run (guessVerify Ln c hc) x := Run.ofDet δ _ x hmem
  have hact : ∀ t, ρ.act t = δ.act (δ.state x t) := fun _ => rfl
  have hhalt : ρ.haltTime = some σ.size := by
    rw [Run.haltTime_eq_some]
    refine ⟨?_, fun t ht h => ?_⟩
    · rw [hact]; exact (greedy_halting_iff σ x _).mpr le_rfl
    · rw [hact] at h
      exact absurd ((greedy_halting_iff σ x t).mp h) (not_le.mpr ht)
  have hq : ∀ t < σ.size, (ρ.act t).isQuery = true := by
    intro t ht
    obtain ⟨i, hi, _⟩ := greedy_act_lt σ x ht
    rw [hact, hi]; rfl
  refine ⟨ρ, ⟨σ.size, ?_⟩, ?_, ?_, ?_⟩
  · rw [hact]; exact (greedy_act_eq σ x).1
  · rw [Run.qry_eq ρ hhalt, Finset.filter_true_of_mem (fun t ht => hq t (Finset.mem_range.mp ht)),
      Finset.card_range, hsz]
  · rw [Run.fgt_eq ρ hhalt, Finset.filter_false_of_mem, Finset.card_empty]
    · rfl
    · intro t ht
      have := hq t (Finset.mem_range.mp ht)
      intro hf
      exact Deterministic.Action.not_isQuery_and_isForget this hf
  · rw [Run.tim_eq ρ hhalt, hsz]

variable (hcert : ∀ x ∈ Ln, certAt Ln x ≤ c)
include hcert

theorem guessVerify_decides : (guessVerify Ln c hc).Decides Ln := by
  refine ⟨fun x hx => ?_, fun x hx ⟨ρ, hρ⟩ => hx (guessVerify_sound ρ hρ)⟩
  obtain ⟨ρ, hρ, _⟩ := guessVerify_run (hc := hc) hx (hcert x hx)
  exact ⟨ρ, hρ⟩

theorem guessVerify_Nqry_le : (guessVerify Ln c hc).Nqry ≤ c := by
  refine iSup_le fun x => ?_
  obtain ⟨ρ0, hρ0⟩ := x.2
  have hx := guessVerify_sound ρ0 hρ0
  obtain ⟨ρ, hρ, hq, _⟩ := guessVerify_run (hc := hc) hx (hcert x.1 hx)
  calc (guessVerify Ln c hc).qry x.1 ≤ ρ.qry := Algorithm.qry_le_run hρ
    _ = (certAt Ln x.1 : ℕ∞) := hq
    _ ≤ c := Nat.cast_le.mpr (hcert x.1 hx)

theorem guessVerify_Ntim_le : (guessVerify Ln c hc).Ntim ≤ c := by
  refine iSup_le fun x => ?_
  obtain ⟨ρ0, hρ0⟩ := x.2
  have hx := guessVerify_sound ρ0 hρ0
  obtain ⟨ρ, hρ, _, _, ht⟩ := guessVerify_run (hc := hc) hx (hcert x.1 hx)
  calc (guessVerify Ln c hc).tim x.1 ≤ ρ.tim := Algorithm.tim_le_run hρ
    _ = (certAt Ln x.1 : ℕ∞) := ht
    _ ≤ c := Nat.cast_le.mpr (hcert x.1 hx)

theorem guessVerify_Nfgt : (guessVerify Ln c hc).Nfgt = 0 := by
  refine le_antisymm (iSup_le fun x => ?_) zero_le
  obtain ⟨ρ0, hρ0⟩ := x.2
  have hx := guessVerify_sound ρ0 hρ0
  obtain ⟨ρ, hρ, _, hf, _⟩ := guessVerify_run (hc := hc) hx (hcert x.1 hx)
  calc (guessVerify Ln c hc).fgt x.1 ≤ ρ.fgt := Algorithm.fgt_le_run hρ
    _ = 0 := hf

end GuessVerify

/-! ## Certificate lower bound -/

/-- Every deciding algorithm has `N^qry(Δ) ≥ C₁(Lₙ)`. -/
theorem cert1_le_Nqry {Δ : Algorithm n} {Ln : Set (Input n)} (hd : Δ.Decides Ln) :
    (cert1 Ln : ℕ∞) ≤ Δ.Nqry := by
  refine cert1_le_enat_of_forall fun x hx => ?_
  calc (certAt Ln x : ℕ∞) ≤ Δ.qry x := by
        refine le_iInf fun ρ => ?_
        obtain ⟨hcons, _, hq, hy⟩ := Run.lemma4 ρ.val ρ.2
        have hcf : IsCertificateFor Ln x ρ.val.certificate := by
          refine ⟨hcons, fun y hyc => ?_⟩
          obtain ⟨ρ', _, hacc'⟩ := hy y hyc
          have hyL : y ∈ Ln := by
            by_contra hn
            exact hd.2 y hn ⟨ρ', hacc'⟩
          exact ⟨fun _ => hx, fun _ => hyL⟩
        exact le_trans (Nat.cast_le.mpr (certAt_le_size hcf)) hq
    _ ≤ Δ.Nqry := le_iSup (fun x : {x // Δ.Accepts x} => Δ.qry x.val) ⟨x, hd.1 x hx⟩

/-! ## Proposition 6 and the tradeoff curve -/

theorem Algorithm.IsBounded.mono {Δ : Algorithm n} {s t : ℕ} (h : Δ.IsBounded s)
    (hst : s ≤ t) : Δ.IsBounded t :=
  fun x ρ u => le_trans (h x ρ u) hst

section Prop6

variable (L : Language Bool) (n : ℕ)

private theorem hcert_all : ∀ x ∈ langSlice L n, certAt (langSlice L n) x ≤
    cert1 (langSlice L n) := fun _ hx => certAt_le_cert1 hx

/-- The guess-and-verify algorithm for `Lₙ`, with budget `C₁(Lₙ)`. -/
noncomputable def gv : Algorithm n :=
  guessVerify (langSlice L n) (cert1 (langSlice L n)) cert1_le_n

theorem gv_decides : (gv L n).Decides (langSlice L n) :=
  guessVerify_decides (hc := cert1_le_n) (hcert_all L n)

theorem gv_isBounded : (gv L n).IsBounded (cert1 (langSlice L n)) :=
  guessVerify_isBounded

theorem Nqry_ge (s : ℕ) : (cert1 (langSlice L n) : ℕ∞) ≤ Nres .qry s L n :=
  le_iInf fun Δ => cert1_le_Nqry Δ.property.1

theorem Ntim_ge (s : ℕ) : (cert1 (langSlice L n) : ℕ∞) ≤ Nres .tim s L n :=
  le_iInf fun Δ => le_trans (cert1_le_Nqry Δ.property.1) Algorithm.Nqry_le_Ntim

/-- **Proposition 6.1**: `N^qry(L)(n) = C₁(Lₙ)`. -/
theorem prop6_1 : NqryL L n = (cert1 (langSlice L n) : ℕ∞) := by
  refine le_antisymm ?_ (Nqry_ge L n n)
  exact iInf_le_of_le ⟨gv L n, gv_decides L n, (gv_isBounded L n).mono cert1_le_n⟩
    (guessVerify_Nqry_le (hc := cert1_le_n) (hcert_all L n))

/-- **Proposition 6.2**: `N^qry(L̄)(n) = C₀(Lₙ)` and `C^qry(L)(n) = C(Lₙ)`. -/
theorem prop6_2 : NqryL Lᶜ n = (cert0 (langSlice L n) : ℕ∞) ∧
    CqryL L n = (cert (langSlice L n) : ℕ∞) := by
  have h0 : NqryL Lᶜ n = (cert0 (langSlice L n) : ℕ∞) := by
    rw [prop6_1, langSlice_compl, cert1_compl]
  refine ⟨h0, ?_⟩
  show max (NqryL L n) (NqryL Lᶜ n) = _
  rw [prop6_1, h0, cert, Monotone.map_max Nat.mono_cast, max_comm]

/-- **Proposition 6.3**: `N^wid(L)(n) ≤ N^qry(L)(n)`. -/
theorem prop6_3 : NwidL L n ≤ NqryL L n := by
  rw [prop6_1]
  refine le_trans (iInf_le_of_le ⟨gv L n, gv_decides L n⟩ le_rfl) ?_
  exact Algorithm.Nwid_le_of_isBounded (gv_isBounded L n)

/-- **Proposition 6.4**: for `s ≥ C₁(Lₙ)`, `N^qry_s = N^tim_s = C₁(Lₙ)` and `N^fgt_s = 0`. -/
theorem prop6_4 (s : ℕ) (hs : cert1 (langSlice L n) ≤ s) :
    Nqry_s s L n = (cert1 (langSlice L n) : ℕ∞) ∧
    Ntim_s s L n = (cert1 (langSlice L n) : ℕ∞) ∧ Nfgt_s s L n = 0 := by
  have hb : (gv L n).IsBounded s := (gv_isBounded L n).mono hs
  refine ⟨le_antisymm ?_ (Nqry_ge L n s), le_antisymm ?_ (Ntim_ge L n s), ?_⟩
  · exact iInf_le_of_le ⟨gv L n, gv_decides L n, hb⟩
      (guessVerify_Nqry_le (hc := cert1_le_n) (hcert_all L n))
  · exact iInf_le_of_le ⟨gv L n, gv_decides L n, hb⟩
      (guessVerify_Ntim_le (hc := cert1_le_n) (hcert_all L n))
  · refine le_antisymm ?_ zero_le
    exact iInf_le_of_le ⟨gv L n, gv_decides L n, hb⟩
      (le_of_eq (guessVerify_Nfgt (hc := cert1_le_n) (hcert_all L n)))

/-- **Proposition 6.4**, in the form stated for the curve: it is constant for
`s ≥ N^qry(L)(n)`. -/
theorem prop6_4' (s : ℕ) (hs : NqryL L n ≤ (s : ℕ∞)) :
    Nqry_s s L n = NqryL L n := by
  rw [prop6_1] at hs ⊢
  exact (prop6_4 L n s (Nat.cast_le.mp hs)).1

end Prop6

/-- **Proposition 6.5**: the step bound. -/
theorem prop6_5 (Δ : Algorithm n) (w : ℕ) (hw : Δ.Nwid ≤ w) :
    Δ.Nqry ≤ (((∑ k ∈ Finset.range (w + 1), n.choose k) - 1 : ℕ) : ℕ∞) :=
  Δ.Nqry_le_bound hw

/-- The tradeoff curve `s ↦ N^qry_s(L)(n)` is non-increasing. -/
theorem Nqry_s_antitone (L : Language Bool) (n : ℕ) :
    Antitone fun s => Nqry_s s L n := by
  intro a b hab
  exact le_iInf fun Δ =>
    iInf_le_of_le ⟨Δ.val, Δ.property.1, Δ.property.2.mono hab⟩ le_rfl

/-- The tradeoff curve is `∞` below the width of the language. -/
theorem Nqry_s_eq_top (L : Language Bool) (n s : ℕ) (hs : (s : ℕ∞) < NwidL L n) :
    Nqry_s s L n = ⊤ := by
  refine iInf_eq_top.mpr fun Δ => ?_
  have h1 : NwidL L n ≤ Δ.val.Nwid := iInf_le_of_le ⟨Δ.val, Δ.property.1⟩ le_rfl
  have h2 : Δ.val.Nwid ≤ (s : ℕ∞) := Algorithm.Nwid_le_of_isBounded Δ.property.2
  exact absurd (lt_of_lt_of_le hs (le_trans h1 h2)) (lt_irrefl _)

/-- The tradeoff curve is finite for `s ≥ N^wid(L)(n)`. -/
theorem Nqry_s_lt_top (L : Language Bool) (n s : ℕ) (hs : NwidL L n ≤ (s : ℕ∞)) :
    Nqry_s s L n < ⊤ := by
  have hne : Nonempty {Δ : Algorithm n // Δ.Decides (langSlice L n)} := ⟨⟨_, gv_decides L n⟩⟩
  obtain ⟨Δ0, h0⟩ := exists_eq_iInf
    (fun Δ : {Δ : Algorithm n // Δ.Decides (langSlice L n)} => Δ.val.Nwid)
  have hw : Δ0.val.Nwid ≤ s := by
    have : Δ0.val.Nwid = NwidL L n := h0
    rw [this]; exact hs
  have hd := Algorithm.prune_decides Δ0.property hw
  have hb := Algorithm.prune_isBounded (Δ := Δ0.val) s
  have hw' : (Δ0.val.prune s).Nwid ≤ s := Algorithm.Nwid_le_of_isBounded hb
  calc Nqry_s s L n ≤ (Δ0.val.prune s).Nqry := iInf_le_of_le ⟨_, hd, hb⟩ le_rfl
    _ ≤ _ := Algorithm.Nqry_le_bound hw'
    _ < ⊤ := ENat.natCast_lt_top _

/-- `C(Lₙ) ≤ DT(Lₙ)`, from Propositions 6.2 and 7. -/
theorem cert_le_DT (L : Language Bool) (n : ℕ) :
    cert (langSlice L n) ≤ DT (langSlice L n) := by
  have h1 : CqryL L n ≤ Deterministic.DqryL L n :=
    (prop7_1 .qry n L n).2.2
  rw [(prop6_2 L n).2, Deterministic.prop4_1] at h1
  exact Nat.cast_le.mp h1

/-! ## Example: the AND language (Proposition 8) -/

/-- The language `{1ⁿ : n ∈ ℕ}` of all-ones strings (so `Lₙ = {1ⁿ}`). -/
def andLang : Language Bool := {l | ∀ b ∈ l, b = true}

theorem mem_andLang_slice (x : Input n) : x ∈ langSlice andLang n ↔ ∀ i, x i = true := by
  show (∀ b ∈ List.ofFn x, b = true) ↔ _
  simp [List.mem_ofFn]

/-- The input `1ⁿ`. -/
def allTrue (n : ℕ) : Input n := fun _ => true

theorem allTrue_mem : allTrue n ∈ langSlice andLang n :=
  (mem_andLang_slice _).mpr fun _ => rfl

theorem le_certAt_allTrue : n ≤ certAt (langSlice andLang n) (allTrue n) := by
  obtain ⟨σ, hσ, hsz⟩ := exists_min_cert (Ln := langSlice andLang n) (allTrue n)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi⟩ : ∃ i, i ∉ σ.dom := by
    by_contra hcon
    push Not at hcon
    have : σ.dom = Finset.univ := Finset.eq_univ_of_forall hcon
    have h3 : σ.size = n := by
      change σ.dom.card = n
      rw [this]; simp
    omega
  have hy : State.Consistent (Function.update (allTrue n) i false) σ := by
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_apply, ite_eq_right hji]
    exact hσ.1 j hj
  have := (hσ.2 _ hy).mpr allTrue_mem
  rw [mem_andLang_slice] at this
  have := this i
  simp at this

theorem cert1_andLang : cert1 (langSlice andLang n) = n :=
  le_antisymm cert1_le_n
    (le_trans le_certAt_allTrue (certAt_le_cert1 allTrue_mem))

theorem cert0_andLang_le : cert0 (langSlice andLang n) ≤ 1 := by
  refine cert0_le_of_forall fun x hx => ?_
  rw [mem_andLang_slice] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  let σ : State n := fun j => if j = i then some false else none
  have hdom : σ.dom = {i} := by
    ext j
    simp only [Deterministic.State.mem_dom, Finset.mem_singleton, σ]
    by_cases h : j = i <;> simp [h]
  have hcf : IsCertificateFor (langSlice andLang n) x σ := by
    refine ⟨fun j hj => ?_, fun y hy => ?_⟩
    · rw [hdom, Finset.mem_singleton] at hj
      subst hj
      simp [σ, hi]
    · have hiy : y i = false := by
        have := hy i (by rw [hdom]; simp)
        simpa [σ] using this.symm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [mem_andLang_slice] at h
        exact absurd (h i) (by simp [hiy])
      · rw [mem_andLang_slice] at h
        exact absurd (h i) (by simp [hi])
  have := certAt_le_size hcf
  have hsz : σ.size = 1 := by
    change σ.dom.card = 1
    rw [hdom]; simp
  omega

theorem one_le_cert0_andLang (hn : 0 < n) : 1 ≤ cert0 (langSlice andLang n) := by
  let x0 : Input n := fun _ => false
  have hx0 : x0 ∉ langSlice andLang n := by
    rw [mem_andLang_slice]
    intro h
    have := h ⟨0, hn⟩
    simp [x0] at this
  refine le_trans ?_ (certAt_le_cert0 hx0)
  obtain ⟨σ, hσ, hsz⟩ := exists_min_cert (Ln := langSlice andLang n) x0
  by_contra hlt
  have h0 : σ.size = 0 := by omega
  have hdom : σ.dom = ∅ := Finset.card_eq_zero.mp h0
  have hy : State.Consistent (allTrue n) σ := by
    intro j hj
    rw [hdom] at hj
    simp at hj
  have := (hσ.2 _ hy).mp allTrue_mem
  exact hx0 this

theorem cert0_andLang (hn : 0 < n) : cert0 (langSlice andLang n) = 1 :=
  le_antisymm cert0_andLang_le (one_le_cert0_andLang hn)

/-! ### The sliding-window algorithm for `1ⁿ` -/

/-- The positions remembered at time `t` of the sliding-window run on `1ⁿ`:
`∅`, `{0}`, `{0,1}`, `{1}`, `{1,2}`, `{2}`, … -/
def winP (t j : ℕ) : Prop :=
  t ≠ 0 ∧ ((t % 2 = 1 ∧ j = (t - 1) / 2) ∨ (t % 2 = 0 ∧ (j + 1 = t / 2 ∨ j = t / 2)))

open Classical in
/-- The state at time `t` of the sliding-window run on `1ⁿ`. -/
noncomputable def winState (n t : ℕ) : State n :=
  fun k => if winP t k.val then some true else none

theorem two_le_pos (hn : 2 ≤ n) : 0 < n := by omega

/-- A total way to turn a number into a position. -/
def finMod (hn : 0 < n) (a : ℕ) : Fin n := ⟨a % n, Nat.mod_lt _ hn⟩

theorem finMod_val (hn : 0 < n) {a : ℕ} (h : a < n) : (finMod hn a).val = a :=
  Nat.mod_eq_of_lt h

/-- The planned action at time `t`: query `(t+1)/2` at time `0` and at odd times,
forget `t/2 - 1` at the other times, and accept at time `2n-2`. -/
def winAct (hn : 0 < n) (t : ℕ) : Action n :=
  if t = 0 ∨ t % 2 = 1 then Action.query (finMod hn ((t + 1) / 2))
  else if t / 2 < n - 1 then Deterministic.Action.forget (finMod hn (t / 2 - 1))
  else Action.accept

theorem winState_ne_none_iff (t : ℕ) (k : Fin n) : winState n t k ≠ none ↔ winP t k.val := by
  unfold winState
  by_cases h : winP t k.val <;> simp [h]

theorem winState_eq_none_iff (t : ℕ) (k : Fin n) : winState n t k = none ↔ ¬ winP t k.val := by
  rw [← not_iff_not, ← ne_eq, winState_ne_none_iff, not_not]

theorem winState_eq_some (t : ℕ) (k : Fin n) (h : winP t k.val) :
    winState n t k = some true := by
  unfold winState
  simp [h]

theorem winState_empty : winState n 0 = State.empty := by
  funext k
  unfold winState Deterministic.State.empty
  simp [winP]

theorem winP_iff_of_eq {s t : ℕ} (h : winState n s = winState n t) (j : ℕ) (hj : j < n) :
    winP s j ↔ winP t j := by
  have h1 := congrFun h ⟨j, hj⟩
  have e1 := winState_ne_none_iff (n := n) s ⟨j, hj⟩
  have e2 := winState_ne_none_iff (n := n) t ⟨j, hj⟩
  rw [h1] at e1
  exact e1.symm.trans e2

theorem winState_inj {s t : ℕ} (hn : 2 ≤ n) (hs : s ≤ 2 * n - 2) (ht : t ≤ 2 * n - 2)
    (h : winState n s = winState n t) : s = t := by
  have h1 := winP_iff_of_eq h (s / 2) (by omega)
  have h2 := winP_iff_of_eq h (t / 2) (by omega)
  have h3 := winP_iff_of_eq h (s / 2 - 1) (by omega)
  have h4 := winP_iff_of_eq h (t / 2 - 1) (by omega)
  unfold winP at h1 h2 h3 h4
  omega

theorem winAct_isQuery_iff (hn : 0 < n) (t : ℕ) :
    (winAct hn t).isQuery = true ↔ (t = 0 ∨ t % 2 = 1) := by
  unfold winAct
  split_ifs with h1 h2 <;> simp [Action.isQuery, h1]

theorem winAct_isForget_iff (hn : 0 < n) (t : ℕ) :
    (winAct hn t).isForget = true ↔ (¬ (t = 0 ∨ t % 2 = 1) ∧ t / 2 < n - 1) := by
  unfold winAct
  split_ifs with h1 h2 <;> simp_all [Action.isForget]

theorem winAct_isHalting_iff (hn : 2 ≤ n) {t : ℕ} (ht : t ≤ 2 * n - 2) :
    (winAct (two_le_pos hn) t).isHalting = true ↔ t = 2 * n - 2 := by
  unfold winAct
  by_cases h1 : t = 0 ∨ t % 2 = 1
  · rw [ite_eq_left h1]
    constructor
    · intro h; simp [Action.isHalting] at h
    · intro h; exfalso; omega
  · rw [ite_eq_right h1]
    by_cases h2 : t / 2 < n - 1
    · rw [ite_eq_left h2]
      constructor
      · intro h; simp [Action.isHalting] at h
      · intro h; exfalso; omega
    · rw [ite_eq_right h2]
      constructor
      · intro _; omega
      · intro _; rfl

theorem winAct_accept (hn : 2 ≤ n) : winAct (two_le_pos hn) (2 * n - 2) = Action.accept := by
  unfold winAct
  have h1 : ¬ (2 * n - 2 = 0 ∨ (2 * n - 2) % 2 = 1) := by omega
  have h2 : ¬ ((2 * n - 2) / 2 < n - 1) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

theorem winAct_applicable (hn : 2 ≤ n) {t : ℕ} (ht : t ≤ 2 * n - 2) :
    (winAct (two_le_pos hn) t).Applicable (winState n t) := by
  unfold winAct
  split_ifs with h1 h2
  · have hp : (t + 1) / 2 < n := by omega
    show _ ∉ (winState n t).dom
    rw [Deterministic.State.mem_dom, not_not, winState_eq_none_iff,
      finMod_val (by omega) hp]
    unfold winP
    omega
  · have hp : t / 2 - 1 < n := by omega
    show _ ∈ (winState n t).dom
    rw [Deterministic.State.mem_dom, winState_ne_none_iff, finMod_val (by omega) hp]
    unfold winP
    omega
  · trivial

open Classical in
/-- The sliding-window algorithm: it recognises the states `∅, {0}, {0,1}, {1}, …` and
rejects everywhere else. -/
noncomputable def andAlg (n : ℕ) (hn : 2 ≤ n) : Deterministic.Algorithm n where
  act S :=
    if h : ∃ t, t ≤ 2 * n - 2 ∧ S = winState n t then winAct (two_le_pos hn) (Nat.find h)
    else Action.reject
  applicable S := by
    by_cases h : ∃ t, t ≤ 2 * n - 2 ∧ S = winState n t
    · rw [dite_eq_left h]
      obtain ⟨hle, hS⟩ := Nat.find_spec h
      have := winAct_applicable hn hle
      rwa [← hS] at this
    · rw [dite_eq_right h]
      trivial

theorem andAlg_act_win (hn : 2 ≤ n) {t : ℕ} (ht : t ≤ 2 * n - 2) :
    (andAlg n hn).act (winState n t) = winAct (two_le_pos hn) t := by
  classical
  have h : ∃ t', t' ≤ 2 * n - 2 ∧ winState n t = winState n t' := ⟨t, ht, rfl⟩
  show dite _ _ _ = _
  rw [dite_eq_left h]
  have := Nat.find_spec h
  have e : Nat.find h = t := (winState_inj hn ht this.1 this.2).symm
  simp only [e]

theorem andAlg_act_of_not_win (hn : 2 ≤ n) {S : State n}
    (h : ¬ ∃ t, t ≤ 2 * n - 2 ∧ S = winState n t) : (andAlg n hn).act S = Action.reject := by
  show dite _ _ _ = _
  rw [dite_eq_right h]

/-! #### Running on inputs whose first bits are `1` -/

/-- The bits read by time `t` (positions `j` with `2j ≤ t`, for `t ≥ 1`) are all `1`. -/
def Seen (x : Input n) (t : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < n), 1 ≤ t → 2 * j ≤ t → x ⟨j, hj⟩ = true

theorem Seen.mono {x : Input n} {s t : ℕ} (h : Seen x t) (hst : s ≤ t) : Seen x s :=
  fun j hj h1 h2 => h j hj (by omega) (by omega)

theorem win_step (hn : 2 ≤ n) (x : Input n) {t : ℕ} (ht : t < 2 * n - 2)
    (hx : (t = 0 ∨ t % 2 = 1) → ∀ i : Fin n, i.val = (t + 1) / 2 → x i = true) :
    Action.step x (winState n t) (winAct (two_le_pos hn) t) = winState n (t + 1) := by
  unfold winAct
  split_ifs with h1 h2
  · have hp : (t + 1) / 2 < n := by omega
    have hpv := finMod_val (two_le_pos hn) hp
    have hxp := hx h1 (finMod (two_le_pos hn) ((t + 1) / 2)) hpv
    show Function.update (winState n t) _ (some (x (finMod _ _))) = _
    rw [hxp]
    funext k
    rw [Function.update_apply]
    by_cases hk : k = finMod (two_le_pos hn) ((t + 1) / 2)
    · subst hk
      rw [ite_eq_left rfl]
      refine (winState_eq_some (t + 1) _ ?_).symm
      rw [hpv]; unfold winP; omega
    · rw [ite_eq_right hk]
      have hkv : k.val ≠ (t + 1) / 2 := fun h => hk (Fin.ext (by rw [hpv]; exact h))
      have hiff : winP t k.val ↔ winP (t + 1) k.val := by unfold winP; omega
      by_cases hp : winP t k.val
      · rw [winState_eq_some t k hp, winState_eq_some (t + 1) k (hiff.mp hp)]
      · rw [(winState_eq_none_iff t k).mpr hp,
          (winState_eq_none_iff (t + 1) k).mpr (fun h => hp (hiff.mpr h))]
  · have hp : t / 2 - 1 < n := by omega
    have hpv := finMod_val (two_le_pos hn) hp
    show Function.update (winState n t) _ none = _
    funext k
    rw [Function.update_apply]
    by_cases hk : k = finMod (two_le_pos hn) (t / 2 - 1)
    · subst hk
      rw [ite_eq_left rfl]
      symm
      rw [winState_eq_none_iff, hpv]
      unfold winP; omega
    · rw [ite_eq_right hk]
      have hkv : k.val ≠ t / 2 - 1 := fun h => hk (Fin.ext (by rw [hpv]; exact h))
      have hiff : winP t k.val ↔ winP (t + 1) k.val := by unfold winP; omega
      by_cases hp : winP t k.val
      · rw [winState_eq_some t k hp, winState_eq_some (t + 1) k (hiff.mp hp)]
      · rw [(winState_eq_none_iff t k).mpr hp,
          (winState_eq_none_iff (t + 1) k).mpr (fun h => hp (hiff.mpr h))]
  · omega

theorem state_win (hn : 2 ≤ n) (x : Input n) :
    ∀ t, t ≤ 2 * n - 2 → Seen x t → (andAlg n hn).state x t = winState n t := by
  intro t
  induction t with
  | zero => intro _ _; exact winState_empty.symm
  | succ t ih =>
    intro ht hx
    have ih' := ih (by omega) (hx.mono (by omega))
    rw [Deterministic.Algorithm.state_succ, ih', andAlg_act_win hn (by omega)]
    refine win_step hn x (by omega) fun hq i hi => ?_
    have := hx i.val i.2 (by omega) (by omega)
    simpa using this

/-! #### The sliding-window algorithm decides `{1ⁿ}` with width `2` -/

section AndAlg

variable (hn : 2 ≤ n)

theorem size_winState_le_one {t : ℕ} (ht : t = 0 ∨ t % 2 = 1) :
    (winState n t).size ≤ 1 := by
  change (winState n t).dom.card ≤ 1
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Deterministic.State.mem_dom, winState_ne_none_iff] at ha hb
  apply Fin.ext
  unfold winP at ha hb
  omega

include hn in
theorem andAlg_act_query_size {S : State n} {i : Fin n}
    (h : (andAlg n hn).act S = Action.query i) : S.size ≤ 1 := by
  by_cases hS : ∃ t, t ≤ 2 * n - 2 ∧ S = winState n t
  · obtain ⟨t, ht, rfl⟩ := hS
    rw [andAlg_act_win hn ht] at h
    have : (winAct (two_le_pos hn) t).isQuery = true := by rw [h]; rfl
    exact size_winState_le_one ((winAct_isQuery_iff _ _).mp this)
  · rw [andAlg_act_of_not_win hn hS] at h
    cases h

include hn in
theorem andAlg_size_le_two (x : Input n) (t : ℕ) :
    ((andAlg n hn).state x t).size ≤ 2 := by
  induction t with
  | zero =>
    simp [Deterministic.Algorithm.state, Deterministic.State.size, Deterministic.State.dom,
      Deterministic.State.empty]
  | succ t ih =>
    cases ha : (andAlg n hn).act ((andAlg n hn).state x t) with
    | query i =>
      have h1 := Deterministic.Algorithm.size_state_succ_query (andAlg n hn) x ha
      have h2 := andAlg_act_query_size hn ha
      omega
    | forget i =>
      have := Deterministic.Algorithm.size_state_succ_forget (andAlg n hn) x ha
      omega
    | accept =>
      rw [Deterministic.Algorithm.state_succ_of_halting _ _ (by rw [ha]; rfl)]; exact ih
    | reject =>
      rw [Deterministic.Algorithm.state_succ_of_halting _ _ (by rw [ha]; rfl)]; exact ih

include hn in
theorem andAlg_Dwid_le : (andAlg n hn).Dwid ≤ 2 :=
  ciSup_le fun x => ciSup_le fun t => andAlg_size_le_two hn x t

/-- On an input of ones, the algorithm follows the window and accepts at time `2n-2`. -/
theorem andAlg_haltTime_ones {x : Input n} (hx : ∀ i, x i = true) :
    (andAlg n hn).haltTime x = some (2 * n - 2) := by
  have hseen : ∀ t, Seen x t := fun t j hj _ _ => hx _
  rw [Deterministic.Algorithm.haltTime_eq_some]
  refine ⟨?_, fun t ht => ?_⟩
  · rw [state_win hn x _ le_rfl (hseen _), andAlg_act_win hn le_rfl]
    exact (winAct_isHalting_iff hn le_rfl).mpr rfl
  · rw [state_win hn x t (by omega) (hseen _), andAlg_act_win hn (by omega)]
    rw [winAct_isHalting_iff hn (by omega)]
    omega

theorem andAlg_output_ones {x : Input n} (hx : ∀ i, x i = true) :
    (andAlg n hn).output x = some true := by
  rw [Deterministic.Algorithm.output_of_haltTime (andAlg_haltTime_ones hn hx),
    state_win hn x _ le_rfl (fun j hj _ _ => hx _), andAlg_act_win hn le_rfl,
    winAct_accept hn]
  simp

/-- On an input with a `0`, the algorithm reads up to the first `0` and rejects. -/
theorem andAlg_output_zero {x : Input n} (hx : ∃ i, x i = false) :
    (andAlg n hn).output x = some false := by
  classical
  have hP : ∃ j : ℕ, ∃ hj : j < n, x ⟨j, hj⟩ = false := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i.val, i.2, hi⟩
  obtain ⟨hmn, hmx⟩ := Nat.find_spec hP
  set m := Nat.find hP with hm
  let ts := 2 * m - 1
  have hts : ts < 2 * n - 2 := by omega
  have hseen : Seen x ts := by
    intro j hj h1 h2
    have hjm : j < m := by omega
    have := Nat.find_min hP hjm
    by_contra hc
    exact this ⟨hj, by simpa using hc⟩
  have hstate : ∀ t ≤ ts, (andAlg n hn).state x t = winState n t :=
    fun t ht => state_win hn x t (by omega) (hseen.mono ht)
  have hquery : (ts = 0 ∨ ts % 2 = 1) := by omega
  have hposv : ((ts + 1) / 2) < n := by omega
  have hpv := finMod_val (two_le_pos hn) hposv
  have hpos : finMod (two_le_pos hn) ((ts + 1) / 2) = ⟨m, hmn⟩ := by
    apply Fin.ext
    rw [hpv]
    show (ts + 1) / 2 = m
    omega
  have hact : (andAlg n hn).act ((andAlg n hn).state x ts) =
      Action.query ⟨m, hmn⟩ := by
    rw [hstate ts le_rfl, andAlg_act_win hn (by omega)]
    unfold winAct
    rw [ite_eq_left hquery, hpos]
  have hZ : (andAlg n hn).state x (ts + 1) =
      Function.update (winState n ts) ⟨m, hmn⟩ (some false) := by
    rw [Deterministic.Algorithm.state_succ, hact, hstate ts le_rfl]
    show Function.update (winState n ts) ⟨m, hmn⟩ (some (x ⟨m, hmn⟩)) = _
    rw [hmx]
  have hreject : (andAlg n hn).act ((andAlg n hn).state x (ts + 1)) = Action.reject := by
    rw [hZ]
    refine andAlg_act_of_not_win hn ?_
    rintro ⟨s, _, hs⟩
    have := congrFun hs ⟨m, hmn⟩
    rw [Function.update_self] at this
    unfold winState at this
    by_cases hp : winP s m
    · rw [ite_eq_left hp] at this
      cases this
    · rw [ite_eq_right hp] at this
      cases this
  have hhalt : (andAlg n hn).haltTime x = some (ts + 1) := by
    rw [Deterministic.Algorithm.haltTime_eq_some]
    refine ⟨by rw [hreject]; rfl, fun t ht => ?_⟩
    rw [hstate t (by omega), andAlg_act_win hn (by omega),
      winAct_isHalting_iff hn (by omega)]
    omega
  rw [Deterministic.Algorithm.output_of_haltTime hhalt, hreject]
  simp

theorem andAlg_decides : (andAlg n hn).Decides (langSlice andLang n) := by
  intro x
  constructor
  · intro hx
    exact andAlg_output_ones hn ((mem_andLang_slice x).mp hx)
  · intro hx
    rw [mem_andLang_slice] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact andAlg_output_zero hn ⟨i, by simpa using hi⟩

end AndAlg

/-! #### Counting along the window run -/

theorem card_filter_range_succ (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    ((Finset.range (m + 1)).filter P).card =
      ((Finset.range m).filter P).card + if P m then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : P m
  · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem card_queryTimes (m : ℕ) :
    ((Finset.range m).filter fun t => t = 0 ∨ t % 2 = 1).card =
      if m = 0 then 0 else m / 2 + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [card_filter_range_succ, ih]
    split_ifs <;> omega

theorem card_forgetTimes (n m : ℕ) (hm : m ≤ 2 * n - 2) :
    ((Finset.range m).filter fun t => ¬ (t = 0 ∨ t % 2 = 1) ∧ t / 2 < n - 1).card =
      (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [card_filter_range_succ, ih (by omega)]
    split_ifs <;> omega

section AndRun

variable (hn : 2 ≤ n)

include hn in
theorem andRun_act {x : Input n} (hx : ∀ i, x i = true) {t : ℕ} (ht : t ≤ 2 * n - 2) :
    (andAlg n hn).act ((andAlg n hn).state x t) = winAct (two_le_pos hn) t := by
  rw [state_win hn x t ht (fun j hj _ _ => hx _), andAlg_act_win hn ht]

include hn in
/-- The accepting run of the window algorithm on `1ⁿ` and its exact costs. -/
theorem andRun {x : Input n} (hx : ∀ i, x i = true) :
    ∃ ρ : Run (Algorithm.ofDeterministic (andAlg n hn)) x, ρ.Accepting ∧
      ρ.qry = (n : ℕ∞) ∧ ρ.fgt = ((n - 2 : ℕ) : ℕ∞) ∧ ρ.tim = ((2 * n - 2 : ℕ) : ℕ∞) := by
  let ρ : Run (Algorithm.ofDeterministic (andAlg n hn)) x :=
    Run.ofDet (andAlg n hn) _ x (Algorithm.ofDet_allowed x)
  have hhalt : ρ.haltTime = some (2 * n - 2) := andAlg_haltTime_ones hn hx
  have hact : ∀ t ≤ 2 * n - 2, ρ.act t = winAct (two_le_pos hn) t :=
    fun t ht => andRun_act hn hx ht
  refine ⟨ρ, ⟨2 * n - 2, ?_⟩, ?_, ?_, Run.tim_eq ρ hhalt⟩
  · rw [hact _ le_rfl]; exact winAct_accept hn
  · rw [Run.qry_eq ρ hhalt]
    have : ((Finset.range (2 * n - 2)).filter fun t => (ρ.act t).isQuery = true) =
        (Finset.range (2 * n - 2)).filter fun t => t = 0 ∨ t % 2 = 1 := by
      refine Finset.filter_congr fun t ht => ?_
      rw [hact t (by have := Finset.mem_range.mp ht; omega)]
      exact winAct_isQuery_iff _ _
    rw [this, card_queryTimes]
    have : (2 * n - 2 ≠ 0) := by omega
    rw [ite_eq_right this]
    congr 1
    omega
  · rw [Run.fgt_eq ρ hhalt]
    have : ((Finset.range (2 * n - 2)).filter fun t => (ρ.act t).isForget = true) =
        (Finset.range (2 * n - 2)).filter fun t => ¬ (t = 0 ∨ t % 2 = 1) ∧ t / 2 < n - 1 := by
      refine Finset.filter_congr fun t ht => ?_
      rw [hact t (by have := Finset.mem_range.mp ht; omega)]
      exact winAct_isForget_iff _ _
    rw [this, card_forgetTimes n _ le_rfl]
    congr 1
    omega

include hn in
theorem ofDet_andAlg_accepts {x : Input n} : (Algorithm.ofDeterministic (andAlg n hn)).Accepts x ↔
    ∀ i, x i = true := by
  rw [Algorithm.ofDet_accepts_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    rw [andAlg_output_zero hn ⟨i, by simpa using hi⟩] at h
    cases h
  · exact andAlg_output_ones hn

include hn in
theorem ofDet_andAlg_Nqry_le : (Algorithm.ofDeterministic (andAlg n hn)).Nqry ≤ n := by
  refine iSup_le fun x => ?_
  obtain ⟨ρ, hρ, hq, _⟩ := andRun hn ((ofDet_andAlg_accepts hn).mp x.2)
  exact le_trans (Algorithm.qry_le_run hρ) (le_of_eq hq)

include hn in
theorem ofDet_andAlg_Nfgt_le :
    (Algorithm.ofDeterministic (andAlg n hn)).Nfgt ≤ ((n - 2 : ℕ) : ℕ∞) := by
  refine iSup_le fun x => ?_
  obtain ⟨ρ, hρ, _, hf, _⟩ := andRun hn ((ofDet_andAlg_accepts hn).mp x.2)
  exact le_trans (Algorithm.fgt_le_run hρ) (le_of_eq hf)

include hn in
theorem ofDet_andAlg_Ntim_le :
    (Algorithm.ofDeterministic (andAlg n hn)).Ntim ≤ ((2 * n - 2 : ℕ) : ℕ∞) := by
  refine iSup_le fun x => ?_
  obtain ⟨ρ, hρ, _, _, ht⟩ := andRun hn ((ofDet_andAlg_accepts hn).mp x.2)
  exact le_trans (Algorithm.tim_le_run hρ) (le_of_eq ht)

end AndRun

/-! #### Lower bounds for the example -/

theorem card_size_empty : (State.empty : State n).size = 0 := by
  simp [Deterministic.State.size, Deterministic.State.dom, Deterministic.State.empty]

namespace Run

variable {Δ : Algorithm n} {x : Input n}

/-- Along a finite run, `|S_m| = #queries - #forgets`. -/
theorem size_add_fgt_eq_qry (ρ : Run Δ x) {T : ℕ} (hT : ρ.haltTime = some T) :
    ∀ m ≤ T, (ρ.state m).size + ((Finset.range m).filter fun t => (ρ.act t).isForget = true).card
      = ((Finset.range m).filter fun t => (ρ.act t).isQuery = true).card := by
  intro m
  induction m with
  | zero => intro _; simp [state_zero, card_size_empty]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have hnh := not_halting_of_lt ρ hT (by omega : m < T)
    rw [card_filter_range_succ, card_filter_range_succ]
    rcases Deterministic.Action.eq_query_or_forget_of_not_halting
        (Bool.eq_false_iff.mpr hnh) with ⟨i, hi⟩ | ⟨i, hi⟩
    · have h := size_state_succ_query ρ hi
      have e1 : (Action.query i).isForget = false := rfl
      have e2 : (Action.query i).isQuery = true := rfl
      rw [hi]
      simp only [e1, e2, Bool.false_eq_true, ite_false, ite_true]
      omega
    · have h := size_state_succ_forget ρ hi
      have e1 : (Deterministic.Action.forget i).isForget = true := rfl
      have e2 : (Deterministic.Action.forget i).isQuery = false := rfl
      rw [hi]
      simp only [e1, e2, Bool.false_eq_true, ite_false, ite_true]
      omega

/-- An accepting run of width at most `2` on an input needing `n` queries makes at
least `n - 2` forgets. -/
theorem fgt_ge (ρ : Run Δ x) (hacc : ρ.Accepting) (hb : ∀ t, (ρ.state t).size ≤ 2)
    (hq : (n : ℕ∞) ≤ ρ.qry) : ((n - 2 : ℕ) : ℕ∞) ≤ ρ.fgt := by
  obtain ⟨T, hT, _⟩ := Accepting.exists_T hacc
  have hc := size_add_fgt_eq_qry ρ hT T le_rfl
  have hbT := hb T
  rw [qry_eq ρ hT] at hq
  rw [fgt_eq ρ hT]
  have hq' := Nat.cast_le.mp hq
  exact Nat.cast_le.mpr (by omega)

/-- An accepting run of width at most `1` makes at most one step. -/
theorem tim_le_one_of_wid_le_one (ρ : Run Δ x) (hacc : ρ.Accepting) (hw : ρ.wid ≤ 1)
    (hinj : Set.InjOn ρ.state {t : ℕ | (t : ℕ∞) ≤ ρ.horizon}) : ρ.tim ≤ 1 := by
  obtain ⟨T, hT, _⟩ := Accepting.exists_T hacc
  rw [tim_eq ρ hT]
  by_contra hc
  have hT2 : 2 ≤ T := by
    by_contra h
    exact hc (Nat.cast_le.mpr (by omega))
  have hs0 : (ρ.state 0).size = 0 := card_size_empty
  -- step 0 is a query
  have hn0 := not_halting_of_lt ρ hT (by omega : 0 < T)
  have hq0 : ∃ i, ρ.act 0 = Action.query i := by
    rcases Deterministic.Action.eq_query_or_forget_of_not_halting
        (Bool.eq_false_iff.mpr hn0) with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, hi⟩
    · exfalso
      have happ := ρ.applicable 0
      rw [hi] at happ
      have : i ∈ (ρ.state 0).dom := happ
      rw [state_zero] at this
      simp [Deterministic.State.dom, Deterministic.State.empty] at this
  obtain ⟨i0, hi0⟩ := hq0
  have hs1 : (ρ.state 1).size = 1 := by
    have h : (ρ.state (0 + 1)).size = (ρ.state 0).size + 1 := size_state_succ_query ρ hi0
    simpa [hs0] using h
  have hn1 := not_halting_of_lt ρ hT (by omega : 1 < T)
  rcases Deterministic.Action.eq_query_or_forget_of_not_halting
      (Bool.eq_false_iff.mpr hn1) with ⟨i, hi⟩ | ⟨i, hi⟩
  · have h2 : (ρ.state (1 + 1)).size = (ρ.state 1).size + 1 := size_state_succ_query ρ hi
    have h3 := size_le_wid ρ 2
    have h2' : (ρ.state 2).size = 2 := by rw [hs1] at h2; simpa using h2
    omega
  · have h2 : (ρ.state (1 + 1)).size + 1 = (ρ.state 1).size := size_state_succ_forget ρ hi
    have hs2 : (ρ.state 2).size = 0 := by rw [hs1] at h2; simpa using h2
    have hdom2 : (ρ.state 2).dom = ∅ := Finset.card_eq_zero.mp hs2
    have hdom0 : (ρ.state 0).dom = ∅ := Finset.card_eq_zero.mp hs0
    have heq : ρ.state 0 = ρ.state 2 :=
      Deterministic.State.eq_of_dom_eq (ρ.consistent_state 0) (ρ.consistent_state 2)
        (by rw [hdom0, hdom2])
    have := hinj (by rw [Set.mem_ofPred_eq, horizon_of_some ρ hT]; exact Nat.cast_le.mpr (by omega))
      (by rw [Set.mem_ofPred_eq, horizon_of_some ρ hT]; exact Nat.cast_le.mpr (by omega)) heq
    omega

/-- Every accepting run on a member `x` makes at least `C_x` queries. -/
theorem certAt_le_qry {Ln : Set (Input n)} (hd : Δ.Decides Ln) (hx : x ∈ Ln)
    (ρ : Run Δ x) (hρ : ρ.Accepting) : (certAt Ln x : ℕ∞) ≤ ρ.qry := by
  obtain ⟨hcons, _, hq, hy⟩ := Run.lemma4 ρ hρ
  have hcf : IsCertificateFor Ln x ρ.certificate := by
    refine ⟨hcons, fun y hyc => ?_⟩
    obtain ⟨ρ', _, hacc'⟩ := hy y hyc
    have hyL : y ∈ Ln := by
      by_contra hn
      exact hd.2 y hn ⟨ρ', hacc'⟩
    exact ⟨fun _ => hx, fun _ => hyL⟩
  exact le_trans (Nat.cast_le.mpr (certAt_le_size hcf)) hq

end Run

section Lower

variable {Δ : Algorithm n} (hd : Δ.Decides (langSlice andLang n))

include hd in
theorem andLang_qry_ge (ρ : Run Δ (allTrue n)) (hρ : ρ.Accepting) : (n : ℕ∞) ≤ ρ.qry :=
  le_trans (Nat.cast_le.mpr le_certAt_allTrue)
    (Run.certAt_le_qry hd allTrue_mem ρ hρ)

include hd in
/-- Every decider has an accepting run on `1ⁿ` of width at least `2` (for `n ≥ 2`). -/
theorem andLang_wid_ge (hn : 2 ≤ n) (ρ : Run Δ (allTrue n)) (hρ : ρ.Accepting) :
    2 ≤ ρ.wid := by
  by_contra hlt
  have hw : ρ.wid ≤ 1 := by omega
  obtain ⟨ρ', hρ', _, _, _, hw', hinj⟩ := Run.lemma2 ρ hρ
  have h1 := Run.tim_le_one_of_wid_le_one ρ' hρ' (le_trans hw' hw) hinj
  obtain ⟨T, hT, _⟩ := Run.Accepting.exists_T hρ'
  have h2 := andLang_qry_ge hd ρ' hρ'
  have h3 := Run.qry_le_tim ρ' hT
  have h4 : (n : ℕ∞) ≤ 1 := le_trans h2 (le_trans h3 h1)
  have := Nat.cast_le.mp h4
  omega

end Lower

/-! #### Proposition 8 -/

section Prop8

variable (hn : 2 ≤ n)

include hn in
theorem andLang_NwidL : NwidL andLang n = 2 := by
  refine le_antisymm ?_ (le_iInf fun Δ => ?_)
  · refine iInf_le_of_le ⟨Algorithm.ofDeterministic (andAlg n hn),
      Algorithm.ofDet_decides (andAlg_decides hn)⟩ ?_
    refine le_trans Algorithm.ofDet_Nwid_le ?_
    exact_mod_cast andAlg_Dwid_le hn
  · calc (2 : ℕ∞) ≤ Δ.val.wid (allTrue n) := by
          refine le_iInf fun ρ => ?_
          exact_mod_cast andLang_wid_ge Δ.property hn ρ.val ρ.property
      _ ≤ Δ.val.Nwid :=
          le_iSup (fun x : {x // Δ.val.Accepts x} => Δ.val.wid x.val)
            ⟨allTrue n, Δ.property.1 _ allTrue_mem⟩

include hn in
theorem andLang_Nqry_s : Nqry_s 2 andLang n = n := by
  refine le_antisymm ?_ ?_
  · exact iInf_le_of_le ⟨Algorithm.ofDeterministic (andAlg n hn),
      Algorithm.ofDet_decides (andAlg_decides hn),
      Algorithm.ofDet_isBounded (andAlg_Dwid_le hn)⟩ (ofDet_andAlg_Nqry_le hn)
  · have := Nqry_ge andLang n 2
    rwa [cert1_andLang] at this

include hn in
theorem andLang_Nfgt_s : Nfgt_s 2 andLang n = ((n - 2 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (le_iInf fun Δ => ?_)
  · exact iInf_le_of_le ⟨Algorithm.ofDeterministic (andAlg n hn),
      Algorithm.ofDet_decides (andAlg_decides hn),
      Algorithm.ofDet_isBounded (andAlg_Dwid_le hn)⟩ (ofDet_andAlg_Nfgt_le hn)
  · calc ((n - 2 : ℕ) : ℕ∞) ≤ Δ.val.fgt (allTrue n) := by
          refine le_iInf fun ρ => ?_
          exact Run.fgt_ge ρ.val ρ.property (fun t => Δ.property.2 _ ρ.val t)
            (andLang_qry_ge Δ.property.1 ρ.val ρ.property)
      _ ≤ Δ.val.Nfgt :=
          le_iSup (fun x : {x // Δ.val.Accepts x} => Δ.val.fgt x.val)
            ⟨allTrue n, Δ.property.1.1 _ allTrue_mem⟩

include hn in
theorem andLang_Ntim_s : Ntim_s 2 andLang n = ((2 * n - 2 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (le_iInf fun Δ => ?_)
  · exact iInf_le_of_le ⟨Algorithm.ofDeterministic (andAlg n hn),
      Algorithm.ofDet_decides (andAlg_decides hn),
      Algorithm.ofDet_isBounded (andAlg_Dwid_le hn)⟩ (ofDet_andAlg_Ntim_le hn)
  · calc ((2 * n - 2 : ℕ) : ℕ∞) ≤ Δ.val.tim (allTrue n) := by
          refine le_iInf fun ρ => ?_
          obtain ⟨T, hT, _⟩ := Run.Accepting.exists_T ρ.property
          have hq := andLang_qry_ge Δ.property.1 ρ.val ρ.property
          have hf := Run.fgt_ge ρ.val ρ.property (fun t => Δ.property.2 _ ρ.val t) hq
          calc ((2 * n - 2 : ℕ) : ℕ∞) = ((n + (n - 2) : ℕ) : ℕ∞) := by
                congr 1; omega
            _ = (n : ℕ∞) + ((n - 2 : ℕ) : ℕ∞) := Nat.cast_add _ _
            _ ≤ ρ.val.qry + ρ.val.fgt := add_le_add hq hf
            _ = ρ.val.tim := (Run.tim_eq_qry_add_fgt ρ.val hT).symm
      _ ≤ Δ.val.Ntim :=
          le_iSup (fun x : {x // Δ.val.Accepts x} => Δ.val.tim x.val)
            ⟨allTrue n, Δ.property.1.1 _ allTrue_mem⟩

include hn in
/-- **Proposition 8**: for `Lₙ = {1ⁿ}` and `n ≥ 2`, `C₁ = n`, `C₀ = 1`, `N^wid = 2`, and at
width `2`: `N^qry_2 = n`, `N^fgt_2 = n - 2`, `N^tim_2 = 2n - 2`. -/
theorem prop8 :
    cert1 (langSlice andLang n) = n ∧ cert0 (langSlice andLang n) = 1 ∧
    NwidL andLang n = 2 ∧ Nqry_s 2 andLang n = (n : ℕ∞) ∧
    Nfgt_s 2 andLang n = ((n - 2 : ℕ) : ℕ∞) ∧
    Ntim_s 2 andLang n = ((2 * n - 2 : ℕ) : ℕ∞) :=
  ⟨cert1_andLang, cert0_andLang (two_le_pos hn), andLang_NwidL hn, andLang_Nqry_s hn,
    andLang_Nfgt_s hn, andLang_Ntim_s hn⟩

end Prop8

end QueryModel.Nondeterministic
