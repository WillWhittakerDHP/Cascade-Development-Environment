import CascadeMemory.Records.Determination.InclusionExclusion

/-!
# Inclusion–exclusion coefficients read from routes

A question given by its routes has as coefficient at `T` the signed count of the families of routes with union `T`
(`coeff_routeQuestion`), and every monotone question is given by its minimal routes (`eq_routeQuestion_of_monotone`); it
reads only the parts in `R` exactly when these lie in `R` (`dependsOn_iff_routes`).

For the routes built from a set of forbidden combinations of two-valued choices, the coefficient at the full set is
minus the number of choices that avoid them all (`coeff_clashRoutes_univ`).  So the records that each miss one part
cover the coefficients exactly when no choice avoids them all (`clashRoutes_covered_iff`).

`Q1` is settled by records on three of its four parts, and with its link usable in both directions no records on fewer
than all four parts settle it (`Q2_not_determined`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset

section Routes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The question "do all parts of some route in `𝓜` work?" -/
def routeQuestion (𝓜 : Finset (Finset ι)) (ω : ι → Bool) : Bool :=
  decide (∃ M ∈ 𝓜, allWork M ω = true)

lemma prod_qv_allWork (F : Finset (Finset ι)) (ω : ι → Bool) :
    ∏ M ∈ F, qv (allWork M) ω = qv (allWork (F.sup id)) ω := by
  induction F using Finset.induction_on with
  | empty => simp [qv, allWork]
  | insert M F hM ih =>
    rw [prod_insert hM, ih, sup_insert, qv_allWork, qv_allWork, qv_allWork]
    simp only [id, sup_le_iff]
    split_ifs <;> simp_all

theorem coeff_routeQuestion (𝓜 : Finset (Finset ι)) (T : Finset ι) :
    coeff (routeQuestion 𝓜) T =
      ∑ F ∈ 𝓜.powerset with F.Nonempty ∧ F.sup id = T, (-1 : ℚ) ^ (#F + 1) := by
  refine coeff_unique _ (fun T => ∑ F ∈ 𝓜.powerset with F.Nonempty ∧ F.sup id = T,
    (-1 : ℚ) ^ (#F + 1)) (fun ω => ?_) T
  have h1 : 1 - qv (routeQuestion 𝓜) ω = ∏ M ∈ 𝓜, (1 + -qv (allWork M) ω) := by
    by_cases h : ∃ M ∈ 𝓜, allWork M ω = true
    · obtain ⟨M, hM, hw⟩ := h
      rw [prod_eq_zero hM (by simp [qv, hw])]
      have : routeQuestion 𝓜 ω = true := by simpa [routeQuestion] using ⟨M, hM, hw⟩
      simp [qv, this]
    · have h2 : routeQuestion 𝓜 ω = false := by simpa [routeQuestion] using h
      rw [prod_eq_one fun M hM => ?_]
      · simp [qv, h2]
      · simp [qv, show allWork M ω = false by simpa using fun hw => h ⟨M, hM, hw⟩]
  rw [prod_one_add, ← sum_erase_add _ _ (empty_mem_powerset 𝓜)] at h1
  have h2 : qv (routeQuestion 𝓜) ω =
      ∑ F ∈ 𝓜.powerset.erase ∅, (-1 : ℚ) ^ (#F + 1) * qv (allWork (F.sup id)) ω := by
    have : ∀ F : Finset (Finset ι), (-1 : ℚ) ^ (#F + 1) * qv (allWork (F.sup id)) ω =
        -∏ M ∈ F, -qv (allWork M) ω := by
      intro F; rw [prod_neg, prod_qv_allWork, pow_succ]; simp
    simp only [this, sum_neg_distrib]
    simp only [prod_empty] at h1
    linarith
  have h3 : 𝓜.powerset.erase ∅ = {F ∈ 𝓜.powerset | F.Nonempty} := by
    ext F; simp [nonempty_iff_ne_empty, and_comm]
  rw [h2, h3, ← sum_fiberwise _ (fun F : Finset (Finset ι) => F.sup id)]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_mul, filter_filter]
  exact sum_congr rfl fun F hF => by rw [(mem_filter.1 hF).2.2]

theorem eq_routeQuestion_of_monotone (Q : (ι → Bool) → Bool) (hQ : Monotone Q)
    [DecidablePred (Minimal fun M => Q (ind M) = true)] :
    Q = routeQuestion (univ.filter (Minimal fun M => Q (ind M) = true)) := by
  funext ω
  rw [Bool.eq_iff_iff]
  simp only [routeQuestion, mem_filter, mem_univ, true_and, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨M, hMs, hM⟩ := exists_minimal_le_of_wellFoundedLT (fun M => Q (ind M) = true)
      (supp ω) (by rwa [ind_supp])
    exact ⟨M, hM, by simpa [allWork, supp, subset_iff] using hMs⟩
  · rintro ⟨M, hM, hw⟩
    have h : ind M ≤ ω := fun i => by
      by_cases hi : i ∈ M
      · have : ω i = true := by simp only [allWork, decide_eq_true_eq] at hw; exact hw i hi
        simp [ind, hi, this]
      · simp [ind, hi]
    have h2 := hQ h
    rw [hM.prop] at h2
    exact top_le_iff.1 h2

theorem dependsOn_iff_routes (Q : (ι → Bool) → Bool) (hQ : Monotone Q) (R : Finset ι) :
    DependsOn (qv Q) R ↔ ∀ M, Minimal (fun M => Q (ind M) = true) M → M ⊆ R := by
  have hind : ∀ {M N : Finset ι}, M ⊆ N → ind M ≤ ind N := by
    intro M N h i
    by_cases hi : i ∈ M
    · simp [ind, hi, h hi]
    · simp [ind, hi]
  have hq : ∀ ω ω', qv Q ω = qv Q ω' ↔ Q ω = Q ω' := fun ω ω' => by
    unfold qv; cases Q ω <;> cases Q ω' <;> simp
  constructor
  · intro h M hM
    have h1 : Q (ind (M ∩ R)) = true := by
      rw [← hM.prop, ← hq]
      exact h fun i hi => by simp [ind, Finset.mem_coe.1 hi]
    exact (hM.le_of_le h1 inter_subset_left).trans inter_subset_right
  · intro h
    have key : ∀ ω ω', (∀ i ∈ R, ω i = ω' i) → Q ω = true → Q ω' = true := by
      intro ω ω' hω hw
      obtain ⟨M, hMs, hM⟩ := exists_minimal_le_of_wellFoundedLT (fun M => Q (ind M) = true)
        (supp ω) (by rwa [ind_supp])
      have : ind M ≤ ω' := by
        rw [← ind_supp ω']
        refine hind fun i hi => ?_
        have := hMs hi
        simp only [supp, mem_filter, mem_univ, true_and] at this ⊢
        rw [← hω i (h M hM hi), this]
      have h2 := hQ this
      rw [hM.prop] at h2
      exact top_le_iff.1 h2
    intro ω ω' hω
    rw [hq, Bool.eq_iff_iff]
    exact ⟨key _ _ hω, key _ _ fun i hi => (hω i hi).symm⟩

end Routes

section Clash

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Routes on three parts for each choice `i`, standing for `true`, `false` and undecided: any two of the three form
a route, and so does each forbidden combination `c ∈ F` of values. -/
def clashRoutes (F : Finset (Finset (ι × Bool))) : Finset (Finset (ι × Option Bool)) :=
  ((univ.filter fun p : ι × Option Bool × Option Bool => p.2.1 ≠ p.2.2).image
    fun p => {(p.1, p.2.1), (p.1, p.2.2)}) ∪ F.image fun c => c.image fun l => (l.1, some l.2)

/-- `S` contains no route of `clashRoutes F`. -/
private def Free (F : Finset (Finset (ι × Bool))) (S : Finset (ι × Option Bool)) : Prop :=
  (∀ i u v, (i, u) ∈ S → (i, v) ∈ S → u = v) ∧ ∀ c ∈ F, ∃ l ∈ c, (l.1, some l.2) ∉ S

private lemma routeQuestion_clash (F : Finset (Finset (ι × Bool))) (S : Finset (ι × Option Bool)) :
    routeQuestion (clashRoutes F) (ind S) = false ↔ Free F S := by
  have : ∀ M, allWork M (ind S) = true ↔ M ⊆ S := fun M => by simp [allWork, ind, subset_iff]
  simp only [routeQuestion, decide_eq_false_iff_not, this, clashRoutes, mem_union, mem_image,
    mem_filter, mem_univ, true_and, Free]
  constructor
  · intro h
    refine ⟨fun i u v hu hv => ?_, fun c hc => ?_⟩
    · by_contra huv
      exact h ⟨_, Or.inl ⟨(i, u, v), huv, rfl⟩, by simp [insert_subset_iff, hu, hv]⟩
    · by_contra hn
      push Not at hn
      exact h ⟨_, Or.inr ⟨c, hc, rfl⟩, image_subset_iff.2 hn⟩
  · rintro ⟨h1, h2⟩ ⟨M, ⟨⟨i, u, v⟩, huv, rfl⟩ | ⟨c, hc, rfl⟩, hM⟩
    · exact huv (h1 i u v (hM (by simp)) (hM (by simp)))
    · obtain ⟨l, hl, hn⟩ := h2 c hc
      exact hn (hM (mem_image_of_mem _ hl))

/-- The choices with no value in `S`. -/
private def blank (S : Finset (ι × Option Bool)) : Finset ι :=
  univ.filter fun i => ∀ b : Bool, (i, some b) ∉ S

private def toggle (S : Finset (ι × Option Bool)) (i : ι) : Finset (ι × Option Bool) :=
  symmDiff S {(i, none)}

omit [Fintype ι] in
private lemma mem_toggle_some (S : Finset (ι × Option Bool)) (i j : ι) (b : Bool) :
    (j, some b) ∈ toggle S i ↔ (j, some b) ∈ S := by simp [toggle, mem_symmDiff]

private lemma blank_toggle (S : Finset (ι × Option Bool)) (i : ι) : blank (toggle S i) = blank S := by
  simp [blank, mem_toggle_some]

private lemma free_toggle {F : Finset (Finset (ι × Bool))} {S : Finset (ι × Option Bool)} {i : ι}
    (hi : i ∈ blank S) (h : Free F S) : Free F (toggle S i) := by
  simp only [blank, mem_filter, mem_univ, true_and] at hi
  refine ⟨fun j u v hu hv => ?_, fun c hc => ?_⟩
  · by_cases hj : j = i
    · subst hj
      cases u with
      | some b => exact absurd ((mem_toggle_some S j j b).1 hu) (hi b)
      | none =>
        cases v with
        | some b => exact absurd ((mem_toggle_some S j j b).1 hv) (hi b)
        | none => rfl
    · have : ∀ w, (j, w) ∈ toggle S i ↔ (j, w) ∈ S := fun w => by simp [toggle, mem_symmDiff, hj]
      exact h.1 j u v ((this u).1 hu) ((this v).1 hv)
  · obtain ⟨l, hl, hn⟩ := h.2 c hc
    exact ⟨l, hl, by rwa [mem_toggle_some]⟩

private lemma sign_toggle (S : Finset (ι × Option Bool)) (i : ι) :
    (-1 : ℚ) ^ #(univ \ S) + (-1 : ℚ) ^ #(univ \ toggle S i) = 0 := by
  by_cases h : (i, none) ∈ S
  · have : univ \ toggle S i = insert (i, none) (univ \ S) := by
      ext x; by_cases hx : x = (i, none) <;> simp [toggle, mem_symmDiff, hx, h]
    rw [this, card_insert_of_notMem (by simp [h]), pow_succ]; ring
  · have : univ \ S = insert (i, none) (univ \ toggle S i) := by
      ext x; by_cases hx : x = (i, none) <;> simp [toggle, mem_symmDiff, hx, h]
    rw [this, card_insert_of_notMem (by simp [toggle, mem_symmDiff, h]), pow_succ]; ring

theorem coeff_clashRoutes_univ [Nonempty ι] (F : Finset (Finset (ι × Bool))) :
    coeff (routeQuestion (clashRoutes F)) univ =
      -#{a : ι → Bool | ∀ c ∈ F, ∃ l ∈ c, a l.1 ≠ l.2} := by
  classical
  have h0 : ∑ S : Finset (ι × Option Bool), (-1 : ℚ) ^ #(univ \ S) = 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine sum_involution (fun S _ => toggle S i) (fun S _ => sign_toggle S i)
      (fun S _ _ h => ?_) (fun _ _ => mem_univ _) (fun S _ => by simp [toggle])
    have := congrArg ((i, none) ∈ ·) h
    simp [toggle, mem_symmDiff] at this
  have h1 : coeff (routeQuestion (clashRoutes F)) univ =
      -∑ S with Free F S, (-1 : ℚ) ^ #(univ \ S) := by
    rw [sum_filter, ← sub_eq_zero, sub_neg_eq_add, coeff, powerset_univ, ← sum_add_distrib]
    refine Eq.trans ?_ h0
    refine sum_congr rfl fun S _ => ?_
    by_cases h : Free F S
    · simp [qv, (routeQuestion_clash F S).2 h, h]
    · have : routeQuestion (clashRoutes F) (ind S) = true := by
        simpa using mt (routeQuestion_clash F S).1 h
      simp [qv, this, h]
  have h2 : ∑ S with Free F S ∧ (blank S).Nonempty, (-1 : ℚ) ^ #(univ \ S) = 0 := by
    let pick : Finset ι → ι := fun B => if h : B.Nonempty then h.choose else Classical.arbitrary ι
    have hp : ∀ S : Finset (ι × Option Bool), (blank S).Nonempty → pick (blank S) ∈ blank S := by
      intro S h; simp only [pick, h, dite_true]; exact h.choose_spec
    refine sum_involution (fun S _ => toggle S (pick (blank S))) (fun S _ => sign_toggle S _)
      (fun S _ _ h => ?_) (fun S hS => ?_) (fun S _ => ?_)
    · have := congrArg ((pick (blank S), none) ∈ ·) h
      simp [toggle, mem_symmDiff] at this
    · simp only [mem_filter, mem_univ, true_and, blank_toggle] at hS ⊢
      exact ⟨free_toggle (hp S hS.2) hS.1, hS.2⟩
    · simp only [blank_toggle]; simp [toggle]
  rw [← filter_filter] at h2
  rw [h1, neg_inj]
  rw [← sum_filter_add_sum_filter_not _ (fun S => (blank S).Nonempty), h2, zero_add, card_eq_sum_ones,
    Nat.cast_sum]
  symm
  let e : (ι → Bool) → Finset (ι × Option Bool) := fun a => univ.image fun i => (i, some (a i))
  have he : ∀ a i u, (i, u) ∈ e a ↔ u = some (a i) := fun a i u => by
    simp [e, eq_comm]
  refine sum_bij (fun a _ => e a) (fun a ha => ?_) (fun a _ b _ h => ?_) (fun S hS => ?_)
    (fun a _ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at ha
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i u v hu hv =>
      ((he a i u).1 hu).trans ((he a i v).1 hv).symm, fun c hc => ?_⟩, ?_⟩
    · obtain ⟨l, hl, h⟩ := ha c hc
      exact ⟨l, hl, fun h' => h (Option.some.inj ((he a _ _).1 h')).symm⟩
    · rintro ⟨i, hi⟩
      simp only [blank, mem_filter, mem_univ, true_and, he] at hi
      exact hi (a i) rfl
  · funext i
    have : (i, some (a i)) ∈ e b := h ▸ (he a i _).2 rfl
    exact Option.some.inj ((he b i _).1 this)
  · simp only [mem_filter, mem_univ, true_and] at hS
    have hb : ∀ i, ∃ b : Bool, (i, some b) ∈ S := by
      intro i; by_contra hn; push Not at hn
      exact hS.2 ⟨i, by simpa [blank] using hn⟩
    choose a ha using hb
    have hSa : e a = S := by
      ext ⟨i, u⟩
      rw [he]
      exact ⟨fun h => h ▸ ha i, fun h => hS.1.1 i _ _ h (ha i)⟩
    refine ⟨a, ?_, hSa⟩
    simp only [mem_filter, mem_univ, true_and]
    intro c hc
    obtain ⟨l, hl, h⟩ := hS.1.2 c hc
    refine ⟨l, hl, fun h' => h ?_⟩
    rw [← h']; exact ha l.1
  · have hc : #(e a) = #(univ : Finset ι) :=
      card_image_of_injective _ fun i j h => congrArg Prod.fst h
    have : #(univ \ e a) = 2 * #(univ : Finset ι) := by
      rw [card_sdiff_of_subset (subset_univ _), hc, ← univ_product_univ, card_product,
        show #(univ : Finset (Option Bool)) = 3 from rfl]
      omega
    simp [this, pow_mul]

theorem clashRoutes_covered_iff [Nonempty ι] (F : Finset (Finset (ι × Bool))) :
    (∀ T, coeff (routeQuestion (clashRoutes F)) T ≠ 0 → ∃ p : ι × Option Bool, T ⊆ univ.erase p) ↔
      ¬ ∃ a : ι → Bool, ∀ c ∈ F, ∃ l ∈ c, a l.1 ≠ l.2 := by
  have h1 : (∀ T, coeff (routeQuestion (clashRoutes F)) T ≠ 0 →
      ∃ p : ι × Option Bool, T ⊆ univ.erase p) ↔ coeff (routeQuestion (clashRoutes F)) univ = 0 := by
    constructor
    · intro h; by_contra hn
      obtain ⟨p, hp⟩ := h _ hn
      simpa using hp (mem_univ p)
    · intro h T hT
      obtain ⟨p, hp⟩ : ∃ p, p ∉ T := by
        by_contra hn; push Not at hn
        exact hT (eq_univ_iff_forall.2 hn ▸ h)
      exact ⟨p, fun x hx => by simpa using fun e : x = p => hp (e ▸ hx)⟩
  rw [h1, coeff_clashRoutes_univ, neg_eq_zero, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  simp

end Clash

section Four

/-- `Q1` with its link usable in both directions, `AB ∨ CD ∨ BC ∨ AD`: the link then also adds the route `A`, `D`. -/
def Q2 (ω : Fin 4 → Bool) : Bool := ω 0 && ω 1 || ω 2 && ω 3 || ω 1 && ω 2 || ω 0 && ω 3

theorem coeff_Q2_univ : coeff Q2 univ = 1 := by decide +kernel

theorem Q2_not_determined {κ : Type*} (R : κ → Finset (Fin 4)) (hR : ∀ j, R j ≠ univ) :
    ¬ RecordsDetermineOn Set.univ R Q2 :=
  not_determined_of_coeff_univ (by rw [coeff_Q2_univ]; norm_num) R hR

end Four

end Cascade.Records.Determination
