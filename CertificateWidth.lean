import QueryModel.NondeterministicProofs

/-!
# Certificate width

The remembered domain determines the next query or forget action. We construct
a simple path of domains that visits a superset of every set of size at most
`k`, using at most `k + 1` bits.
Testing for a 1-certificate along that path suffices. By complementation we can use
the smaller of the two certificate complexities. A separate argument saves the
extra bit when both complexities are at most one.
-/

open QueryModel.Deterministic
open QueryModel.Nondeterministic hiding Algorithm
open scoped ENat

namespace CertificateWidth

variable {n : ℕ}

private abbrev Domain (n : ℕ) := Finset (Fin n)

/-- A single query, viewed just on the domains. -/
private def Adds (s t : Domain n) : Prop := ∃ i ∉ s, t = insert i s

/-- One applicable query or forget, viewed just on the domains. -/
private def Adj (s t : Domain n) : Prop := Adds s t ∨ Adds t s

private theorem Adds.lift {s t : Domain n} {i : Fin n} (h : Adds s t) (hi : i ∉ t) :
    Adds (insert i s) (insert i t) := by
  obtain ⟨j, hj, rfl⟩ := h
  have hji : j ≠ i := fun e => hi (e ▸ Finset.mem_insert_self j s)
  exact ⟨j, by simp [hji, hj], Finset.insert_comm ..⟩

/-- The endpoint is independent of `k`. This lets us join two recursively constructed
paths at their far ends, even though the second has a smaller width budget. -/
private structure Scan (u e : Domain n) (k : ℕ) (p : List (Domain n)) : Prop where
  first : p.head? = some ∅
  last : p.getLast? = some e
  simple : p.Nodup
  steps : p.IsChain Adj
  inside : ∀ s ∈ p, s ⊆ u
  width : ∀ s ∈ p, s.card ≤ k + 1
  cover : ∀ d ⊆ u, d.card ≤ k → ∃ s ∈ p, d ⊆ s

/-- Run the first path without `i`. Query `i` at the shared endpoint, then run the
second path backwards with `i` present throughout. Sets containing `i` are covered
in the second part, since deleting `i` reduces their size by one. -/
private theorem join {u e : Domain n} {i : Fin n} (hi : i ∉ u)
    {k : ℕ} {p q : List (Domain n)} (hp : Scan u e (k + 1) p) (hq : Scan u e k q) :
    Scan (insert i u) {i} (k + 1) (p ++ (q.map (insert i)).reverse) := by
  have freshP : ∀ s ∈ p, i ∉ s := fun s hs h => hi (hp.inside s hs h)
  have freshQ : ∀ s ∈ q, i ∉ s := fun s hs h => hi (hq.inside s hs h)
  constructor
  · simp [hp.first]
  · simp [hq.first]
  · apply hp.simple.append
    · apply List.nodup_reverse.mpr
      apply hq.simple.map_on
      intro s hs t ht h
      simpa only [Finset.erase_insert (freshQ s hs), Finset.erase_insert (freshQ t ht)] using
        congrArg (fun d : Domain n => d.erase i) h
    · intro s hs ht
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
      exact freshP _ hs (Finset.mem_insert_self ..)
  · apply hp.steps.append
    · rw [List.isChain_reverse, List.isChain_map]
      apply hq.steps.imp_of_mem_imp
      intro s t hs ht h
      exact h.elim (fun a => Or.inr (a.lift (freshQ t ht)))
        (fun a => Or.inl (a.lift (freshQ s hs)))
    · simp only [hp.last, List.head?_reverse, List.getLast?_map, hq.last,
        Option.map_some, Option.mem_def, Option.some.injEq]
      rintro _ rfl _ rfl
      exact Or.inl ⟨i, freshP e (List.mem_of_mem_getLast? hp.last), rfl⟩
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact (hp.inside s hs).trans (Finset.subset_insert ..)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      exact Finset.insert_subset_insert i (hq.inside t ht)
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hp.width s hs
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      rw [Finset.card_insert_of_notMem (freshQ t ht)]
      exact Nat.succ_le_succ (hq.width t ht)
  · intro d hd hc
    have sub : d.erase i ⊆ u := by
      intro j hj
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
      exact (Finset.mem_insert.mp (hd hmem)).resolve_left hne
    by_cases h : i ∈ d
    · have he := Finset.card_erase_add_one h
      obtain ⟨s, hs, hds⟩ := hq.cover (d.erase i) sub (by omega)
      refine ⟨insert i s, List.mem_append.mpr (.inr (List.mem_reverse.mpr
        (List.mem_map.mpr ⟨s, hs, rfl⟩))), ?_⟩
      simpa only [Finset.insert_erase h] using Finset.insert_subset_insert i hds
    · rw [Finset.erase_eq_of_notMem h] at sub
      obtain ⟨s, hs, hds⟩ := hp.cover d sub hc
      exact ⟨s, List.mem_append.mpr (.inl hs), hds⟩

private theorem exists_scan (u : Domain n) : ∃ e, ∀ k, ∃ p, Scan u e k p := by
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨∅, fun k => ⟨[∅], rfl, rfl, by simp, .singleton _, ?_, ?_, ?_⟩⟩
    · simp
    · simp
    · exact fun _ h _ => ⟨∅, by simp, h⟩
  | @insert i u hi ih =>
    obtain ⟨e, ih⟩ := ih
    refine ⟨{i}, ?_⟩
    intro k
    cases k with
    | zero =>
      refine ⟨[∅, {i}], rfl, rfl, by simp, List.isChain_pair.mpr ?_, ?_, ?_, ?_⟩
      · exact Or.inl ⟨i, by simp, rfl⟩
      · simp
      · simp
      · intro d _ hd
        exact ⟨∅, by simp, by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)]⟩
    | succ k =>
      obtain ⟨p, hp⟩ := ih (k + 1)
      obtain ⟨q, hq⟩ := ih k
      exact ⟨_, join hi hp hq⟩

/-! ## Compiling a simple path into a deterministic algorithm -/

/-- If the current domain is followed by `q`, move to its next domain, or reject
if the path is exhausted. Used only when the current state is not a 1-certificate. -/
private def Advance (S : State n) (a : Action n) : List (Domain n) → Prop
  | [] => a = .reject
  | d :: _ => a.isHalting = false ∧ ∀ x, (a.step x S).dom = d

private theorem advance_exists (S : State n) (q : List (Domain n))
    (hc : (S.dom :: q).IsChain Adj) :
    ∃ a : Action n, a.Applicable S ∧ Advance S a q := by
  cases q with
  | nil => exact ⟨.reject, trivial, rfl⟩
  | cons d q =>
    rcases (List.isChain_cons_cons.mp hc).1 with ⟨i, hi, hd⟩ | ⟨i, hi, hd⟩
    · exact ⟨.query i, hi, rfl, fun x => (State.dom_update_some S i (x i)).trans hd.symm⟩
    · refine ⟨.forget i, ?_, rfl, ?_⟩
      · change i ∈ S.dom
        rw [hd]
        exact Finset.mem_insert_self ..
      · intro x
        rw [Action.step_forget, State.dom_update_none, hd, Finset.erase_insert hi]

/-- A domain occurs at most once, so the required move is a function of the
state alone. States off the path may take any applicable action. -/
private theorem next_action (S : State n) (p : List (Domain n)) (hn : p.Nodup)
    (hc : p.IsChain Adj) :
    ∃ a : Action n, a.Applicable S ∧ ∀ q, S.dom :: q <:+ p → Advance S a q := by
  induction p with
  | nil => exact ⟨.reject, trivial, by simp⟩
  | cons d p ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    by_cases h : S.dom = d
    · subst d
      obtain ⟨a, ha, hq⟩ := advance_exists S p hc
      refine ⟨a, ha, fun q h => ?_⟩
      rcases List.suffix_cons_iff.mp h with heq | hs
      · rwa [(List.cons.inj heq).2]
      · exact (hd (hs.mem List.mem_cons_self)).elim
    · obtain ⟨a, ha, hq⟩ := ih hn hc.tail
      refine ⟨a, ha, fun q hs => hq q ?_⟩
      exact (List.suffix_cons_iff.mp hs).resolve_left (fun e => h (List.cons.inj e).1)

private def Follows (A : Set (Input n)) (p : List (Domain n)) (δ : Algorithm n) : Prop :=
  ∀ (S : State n) q, S.dom :: q <:+ p →
    (IsOneCertificate A S → δ.act S = .accept) ∧
    (¬ IsOneCertificate A S → Advance S (δ.act S) q)

private theorem compile (A : Set (Input n)) {p : List (Domain n)}
    (hn : p.Nodup) (hc : p.IsChain Adj) : ∃ δ, Follows A p δ := by
  classical
  choose move hm hmove using fun S => next_action S p hn hc
  let δ : Algorithm n := {
    act := fun S => if IsOneCertificate A S then .accept else move S
    applicable := by
      intro S
      split
      · trivial
      · exact hm S }
  refine ⟨δ, fun S q h => ⟨fun hS => ?_, fun hS => ?_⟩⟩
  · simp [δ, hS]
  · simpa only [δ, ite_eq_right hS] using hmove S q h

/-- Some positive certificate for `x` is contained in the current domain. -/
private def Hit (A : Set (Input n)) (x : Input n) (d : Domain n) : Prop :=
  ∃ σ : State n, State.Consistent x σ ∧ IsOneCertificate A σ ∧ σ.dom ⊆ d

private theorem Hit.certifies {A : Set (Input n)} {x : Input n} {S : State n}
    (h : Hit A x S.dom) (hx : State.Consistent x S) : IsOneCertificate A S := by
  obtain ⟨σ, hσ, hc, hs⟩ := h
  intro y hy
  apply hc y
  intro i hi
  exact (hσ i hi).trans ((hx i (hs hi)).symm.trans (hy i (hs hi)))

private def Correct (A : Set (Input n)) (δ : Algorithm n) (x : Input n) (w : ℕ) : Prop :=
  ((x ∈ A → δ.output x = some true) ∧ (x ∉ A → δ.output x = some false)) ∧
    δ.wid x ≤ w

/-- Before time `t`, the run has stayed within the budget and has not halted. -/
private def Before (δ : Algorithm n) (x : Input n) (w t : ℕ) : Prop :=
  ∀ j < t, (δ.state x j).size ≤ w ∧ ¬ (δ.act (δ.state x j)).isHalting = true

private theorem finish {A : Set (Input n)} {δ : Algorithm n} {x : Input n} {w t : ℕ}
    (hb : Before δ x w t) (hw : (δ.state x t).size ≤ w)
    (ha : (x ∈ A ∧ δ.act (δ.state x t) = .accept) ∨
      (x ∉ A ∧ δ.act (δ.state x t) = .reject)) : Correct A δ x w := by
  have hh : (δ.act (δ.state x t)).isHalting = true := by
    rcases ha with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
  have ht := (δ.haltTime_eq_some x t).mpr ⟨hh, fun j hj => (hb j hj).2⟩
  constructor
  · rw [Algorithm.output_of_haltTime ht]
    rcases ha with ⟨hx, h⟩ | ⟨hx, h⟩ <;> simp [hx, h]
  · apply ciSup_le
    intro j
    rcases lt_or_ge j t with hj | hj
    · exact (hb j hj).1
    · have he : δ.state x j = δ.state x t := by
        induction j, hj using Nat.le_induction with
        | base => rfl
        | succ j hj ih => rw [Algorithm.state_succ, ih, Action.step_of_isHalting _ _ hh]
      rw [he]
      exact hw

/-- As long as the input is positive and we have not yet accepted, some domain
in the unvisited part of the path must still contain a positive certificate. -/
private theorem follow {A : Set (Input n)} {δ : Algorithm n} {x : Input n} {w : ℕ}
    {p : List (Domain n)} (hf : Follows A p δ) (hw : ∀ d ∈ p, d.card ≤ w)
    (t : ℕ) (q : List (Domain n)) (hb : Before δ x w t)
    (hs : (δ.state x t).dom :: q <:+ p)
    (hc : x ∈ A → ∃ d ∈ (δ.state x t).dom :: q, Hit A x d) : Correct A δ x w := by
  have hsize : (δ.state x t).size ≤ w := hw _ (hs.mem List.mem_cons_self)
  obtain ⟨ha, hm⟩ := hf _ q hs
  by_cases h : IsOneCertificate A (δ.state x t)
  · exact finish hb hsize (.inl ⟨h x (δ.consistent_state x t), ha h⟩)
  have htail : x ∈ A → ∃ d ∈ q, Hit A x d := by
    intro hx
    obtain ⟨d, hd, hh⟩ := hc hx
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (h (hh.certifies (δ.consistent_state x t))).elim
    · exact ⟨d, hd, hh⟩
  specialize hm h
  cases q with
  | nil =>
    exact finish hb hsize (.inr ⟨fun hx => by simpa using htail hx, hm⟩)
  | cons d q =>
    have hn : (δ.state x (t + 1)).dom = d := hm.2 x
    refine follow hf hw (t + 1) q ?_ ?_ ?_
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact hb j hj
      · exact ⟨hsize, by simp [hm.1]⟩
    · rw [hn]
      exact (List.suffix_cons _ _).trans hs
    · rw [hn]
      exact htail
termination_by q.length

private theorem width_of_path (L : Language Bool) {p : List (Domain n)} {w : ℕ}
    (h₀ : p.head? = some ∅) (hn : p.Nodup) (hc : p.IsChain Adj)
    (hw : ∀ d ∈ p, d.card ≤ w)
    (hit : ∀ x ∈ langSlice L n, ∃ d ∈ p, Hit (langSlice L n) x d) :
    DwidL L n ≤ (w : ℕ∞) := by
  obtain ⟨δ, hf⟩ := compile (langSlice L n) hn hc
  have ok (x : Input n) : Correct (langSlice L n) δ x w := by
    obtain ⟨q, hq⟩ := List.head?_eq_some_iff.mp h₀
    have hstart : (δ.state x 0).dom :: q = p := by
      simp [Algorithm.state, State.empty, State.dom, hq]
    refine follow hf hw 0 q (by simp [Before]) ?_ ?_
    · rw [hstart]
    · rw [hstart]
      exact hit x
  refine iInf_le_of_le ⟨δ, fun x => (ok x).1⟩ (Nat.cast_le.mpr ?_)
  exact ciSup_le fun x => (ok x).2

/-! ## Applying the path bound -/

private theorem width_of_cover (L : Language Bool) (u : Domain n) (k w : ℕ)
    (hw : u.card ≤ w ∨ k + 1 ≤ w)
    (hc : ∀ x ∈ langSlice L n, ∃ σ : State n, IsCertificateFor (langSlice L n) x σ ∧
      σ.dom ⊆ u ∧ σ.size ≤ k) : DwidL L n ≤ (w : ℕ∞) := by
  obtain ⟨e, he⟩ := exists_scan u
  obtain ⟨p, hp⟩ := he k
  refine width_of_path L hp.first hp.simple hp.steps ?_ ?_
  · intro d hd
    exact hw.elim (fun h => (Finset.card_le_card (hp.inside d hd)).trans h)
      (fun h => (hp.width d hd).trans h)
  · intro x hx
    obtain ⟨σ, hσ, hu, hk⟩ := hc x hx
    obtain ⟨d, hd, hs⟩ := hp.cover σ.dom hu hk
    exact ⟨d, hd, σ, hσ.1, fun y hy => (hσ.2 y hy).mpr hx, hs⟩

/-- Scanning for positive certificates needs at most one extra remembered bit. -/
theorem width_le_cert1_add_one (L : Language Bool) (n : ℕ) :
    DwidL L n ≤ ((cert1 (langSlice L n) + 1 : ℕ) : ℕ∞) := by
  refine width_of_cover L Finset.univ (cert1 (langSlice L n)) _ (.inr le_rfl) ?_
  intro x hx
  obtain ⟨σ, hσ, hsize⟩ := exists_min_cert (Ln := langSlice L n) x
  exact ⟨σ, hσ, Finset.subset_univ _, hsize.le.trans (certAt_le_cert1 hx)⟩

/-- We can scan for either polarity. -/
theorem width_le_min_add_one (L : Language Bool) (n : ℕ) :
    DwidL L n ≤ ((min (cert0 (langSlice L n)) (cert1 (langSlice L n)) + 1 : ℕ) : ℕ∞) := by
  rcases le_total (cert0 (langSlice L n)) (cert1 (langSlice L n)) with h | h
  · rw [min_eq_left h]
    have h₀ := (DwidL_compl_le Lᶜ n).trans (width_le_cert1_add_one Lᶜ n)
    rwa [compl_compl, langSlice_compl, cert1_compl] at h₀
  · rw [min_eq_right h]
    exact width_le_cert1_add_one L n

/-- Opposite certificates must have a common position. Otherwise their two
assignments can be extended simultaneously to one input. -/
private theorem overlap {A : Set (Input n)} {x y : Input n} {σ τ : State n}
    (hx : x ∈ A) (hy : y ∉ A) (hσ : IsCertificateFor A x σ)
    (hτ : IsCertificateFor A y τ) : ∃ i ∈ σ.dom, i ∈ τ.dom := by
  by_contra! hd
  let z : Input n := fun i => if i ∈ τ.dom then y i else x i
  have hzσ : State.Consistent z σ := by
    intro i hi
    simpa only [z, ite_eq_right (hd i hi)] using hσ.1 i hi
  have hzτ : State.Consistent z τ := by
    intro i hi
    simpa only [z, ite_eq_left hi] using hτ.1 i hi
  exact hy ((hτ.2 z hzτ).mp ((hσ.2 z hzσ).mpr hx))

/-- If every positive input has a certificate of size at most one, the domains
of these certificates are contained in the domain of any negative certificate. -/
private theorem width_of_small_cert1 (L : Language Bool) (n : ℕ)
    (h1 : cert1 (langSlice L n) ≤ 1) :
    DwidL L n ≤ ((cert0 (langSlice L n) + cert1 (langSlice L n) - 1 : ℕ) : ℕ∞) := by
  by_cases h : ∃ x ∈ langSlice L n, ∃ y, y ∉ langSlice L n
  · obtain ⟨x, hx, y, hy⟩ := h
    obtain ⟨τ, hτ, ht⟩ := exists_min_cert (Ln := langSlice L n) y
    have h0 : τ.dom.card ≤ cert0 (langSlice L n) := ht.le.trans (certAt_le_cert0 hy)
    have hpos : 0 < cert1 (langSlice L n) := by
      obtain ⟨σ, hσ, hs⟩ := exists_min_cert (Ln := langSlice L n) x
      obtain ⟨i, hi, _⟩ := overlap hx hy hσ hτ
      exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨i, hi⟩) (hs.le.trans (certAt_le_cert1 hx))
    refine width_of_cover L τ.dom 1 _ (.inl (by omega)) ?_
    intro z hz
    obtain ⟨σ, hσ, hs⟩ := exists_min_cert (Ln := langSlice L n) z
    have hc : σ.dom.card ≤ 1 := hs.le.trans ((certAt_le_cert1 hz).trans h1)
    obtain ⟨i, hi, hit⟩ := overlap hz hy hσ hτ
    refine ⟨σ, hσ, ?_, hc⟩
    intro j hj
    rw [Finset.card_le_one.mp hc j hj i hi]
    exact hit
  · -- A constant slice needs no queries, including when n = 0.
    refine width_of_cover L ∅ 0 _ (.inl (by simp)) ?_
    intro x hx
    have hall : ∀ y, y ∈ langSlice L n := fun y => by
      by_contra hy
      exact h ⟨x, hx, y, hy⟩
    refine ⟨State.empty, ⟨?_, fun y _ => iff_of_true (hall y) hx⟩, ?_, ?_⟩ <;>
      simp [State.Consistent, State.empty, State.dom, State.size]

end CertificateWidth

/-- The Certificate Width Conjecture from Marc's project proposal. -/
theorem certificate_width_conjecture : ∀ L : Language Bool, ∀ n : Nat,
    DwidL L n ≤ cert0 (langSlice L n) + cert1 (langSlice L n) - 1 := by
  intro L n
  by_cases h1 : cert1 (langSlice L n) ≤ 1
 ke env · exact CertificateWidth.width_of_small_cert1 L n h1
  refine (CertificateWidth.width_le_min_add_one L n).trans ?_
  change ((min (cert0 (langSlice L n)) (cert1 (langSlice L n)) + 1 : ℕ) : ℕ∞) ≤
    ((cert0 (langSlice L n) + cert1 (langSlice L n) - 1 : ℕ) : ℕ∞)
  exact Nat.cast_le.mpr (by omega)

-- It took ChatGPT 6.3 Astra 9 minutes and 22 seconds to prove this.
