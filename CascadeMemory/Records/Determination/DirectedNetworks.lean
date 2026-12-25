import CascadeMemory.Form.Graph.Certificates.CutsAndBundles
import CascadeMemory.Records.Determination.InclusionExclusion

/-!
# Inclusion–exclusion coefficients of a directed network

Parts are the directed edges of a finite network, with parallel edges kept apart, and the question is whether the
working edges carry a walk from `s` to `t`.  For `s ≠ t` the coefficient at a set `T` of edges is nonzero exactly when
`T` is nonempty and acyclic and each of its edges lies on a walk from `s` to `t` within `T`
(`coeff_connects_ne_zero_iff`; Satyanarayana and Prabhakar).  A nonzero coefficient is `1` or `-1`
(`coeff_connects_mem`), with the sign of the number of edges plus the number of vertices they enter
(`coeff_connects_eq`), which are the vertices of `T` other than `s` (`image_tgt_of_coeff_connects_ne_zero`).  Walks here
are the reachability of `CutsAndBundles` (`carries_iff_reach`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset Relation

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- The edges in `T` carry a walk from `x` to `y`. -/
def Carries (src tgt : E → V) (T : Finset E) : V → V → Prop :=
  ReflTransGen fun u v => ∃ e ∈ T, src e = u ∧ tgt e = v

omit [Fintype E] [DecidableEq E] in
theorem carries_iff_reach (src tgt : E → V) (T : Finset E) (x y : V) : Carries src tgt T x y ↔
    Form.Graph.Certificates.CutsAndBundles.Reach ((fun e => (src e, tgt e)) '' (T : Set E)) x y := by
  simp [Carries, Form.Graph.Certificates.CutsAndBundles.Reach]

open Classical in
/-- "The working edges carry a walk from `s` to `t`." -/
noncomputable def connects (src tgt : E → V) (s t : V) (ω : E → Bool) : Bool :=
  decide (Carries src tgt (supp ω) s t)

section

variable {src tgt : E → V} {t : V}

omit [Fintype E] [DecidableEq E] in
private lemma mono {T U : Finset E} (h : T ⊆ U) {x y : V} (hw : Carries src tgt T x y) :
    Carries src tgt U x y :=
  ReflTransGen.mono (fun _ _ ⟨e, he, h'⟩ => ⟨e, h he, h'⟩) _ _ hw

private def From (src tgt : E → V) (A : Set V) (T : Finset E) (y : V) : Prop :=
  ∃ a ∈ A, Carries src tgt T a y

omit [Fintype E] in
private lemma avoid {A : Set V} {T : Finset E} (ha : ∀ g ∈ T, tgt g ∉ A) {e : E} (he : src e ∈ A)
    {x y : V} (hx : x ∉ A) (hw : Carries src tgt T x y) :
    Carries src tgt (T.erase e) x y ∧ y ∉ A := by
  induction hw with
  | refl => exact ⟨.refl, hx⟩
  | tail _ hs ih =>
    obtain ⟨g, hg, rfl, rfl⟩ := hs
    exact ⟨ih.1.tail ⟨g, mem_erase.2 ⟨fun h => ih.2 (h ▸ he), hg⟩, rfl, rfl⟩, ha g hg⟩

omit [Fintype E] in
private lemma from_or {A : Set V} {T : Finset E} (e : E) {y : V} (hw : From src tgt A T y) :
    From src tgt A (T.erase e) y ∨ Carries src tgt T (tgt e) y := by
  obtain ⟨a, ha, hw⟩ := hw
  induction hw with
  | refl => exact .inl ⟨a, ha, .refl⟩
  | tail _ hs ih =>
    obtain ⟨g, hg, rfl, rfl⟩ := hs
    by_cases h : g = e
    · subst h; exact .inr .refl
    · rcases ih with ⟨b, hb, h1⟩ | h1
      · exact .inl ⟨b, hb, h1.tail ⟨g, mem_erase.2 ⟨h, hg⟩, rfl, rfl⟩⟩
      · exact .inr (h1.tail ⟨g, hg, rfl, rfl⟩)

omit [Fintype E] in
private lemma from_insert {A : Set V} {S : Finset E} {e : E} (he : src e ∈ A) (y : V) :
    From src tgt A (insert e S) y ↔ From src tgt (insert (tgt e) A) S y := by
  constructor
  · rintro ⟨a, ha, hw⟩
    induction hw with
    | refl => exact ⟨a, .inr ha, .refl⟩
    | tail _ hs ih =>
      obtain ⟨g, hg, rfl, rfl⟩ := hs
      rcases mem_insert.1 hg with rfl | hg
      · exact ⟨_, .inl rfl, .refl⟩
      · obtain ⟨b, hb, h⟩ := ih
        exact ⟨b, hb, h.tail ⟨g, hg, rfl, rfl⟩⟩
  · rintro ⟨a, rfl | ha, hw⟩
    · exact ⟨_, he, ReflTransGen.head ⟨e, mem_insert_self _ _, rfl, rfl⟩ (mono (subset_insert _ _) hw)⟩
    · exact ⟨a, ha, mono (subset_insert _ _) hw⟩

omit [Fintype E] in
private lemma from_insert_of_not {A : Set V} {S : Finset E} {e : E}
    (he : ¬ From src tgt A S (src e)) (y : V) :
    From src tgt A (insert e S) y ↔ From src tgt A S y := by
  constructor
  · rintro ⟨a, ha, hw⟩
    induction hw with
    | refl => exact ⟨a, ha, .refl⟩
    | tail _ hs ih =>
      obtain ⟨g, hg, rfl, rfl⟩ := hs
      rcases mem_insert.1 hg with rfl | hg
      · exact absurd ih he
      · obtain ⟨b, hb, h⟩ := ih
        exact ⟨b, hb, h.tail ⟨g, hg, rfl, rfl⟩⟩
  · rintro ⟨a, ha, hw⟩
    exact ⟨a, ha, mono (subset_insert _ _) hw⟩

omit [Fintype E] in
private lemma from_insert_of_mem {A : Set V} {S : Finset E} {e : E} (he : tgt e ∈ A) (y : V) :
    From src tgt A (insert e S) y ↔ From src tgt A S y := by
  constructor
  · rintro ⟨a, ha, hw⟩
    induction hw with
    | refl => exact ⟨a, ha, .refl⟩
    | tail _ hs ih =>
      obtain ⟨g, hg, rfl, rfl⟩ := hs
      rcases mem_insert.1 hg with rfl | hg
      · exact ⟨_, he, .refl⟩
      · obtain ⟨b, hb, h⟩ := ih
        exact ⟨b, hb, h.tail ⟨g, hg, rfl, rfl⟩⟩
  · rintro ⟨a, ha, hw⟩
    exact ⟨a, ha, mono (subset_insert _ _) hw⟩

open Classical in
private noncomputable def signed (src tgt : E → V) (t : V) (A : Set V) (T : Finset E) : ℚ :=
  ∑ S ∈ T.powerset, (-1 : ℚ) ^ #(T \ S) * if From src tgt A S t then 1 else 0

omit [Fintype E] in
private lemma signed_eq_zero {A : Set V} {T : Finset E} {e : E} (he : e ∈ T)
    (h : ∀ S ⊆ T.erase e, (From src tgt A (insert e S) t ↔ From src tgt A S t)) :
    signed src tgt t A T = 0 := by
  classical
  conv_lhs => rw [signed, ← insert_erase he]
  rw [sum_sign_insert (notMem_erase e T), sub_eq_zero]
  exact sum_congr rfl fun S hS => by simp only [h S (mem_powerset.1 hS)]

omit [Fintype E] in
private lemma signed_erase {A : Set V} {T : Finset E} {e : E} (he : e ∈ T) (hs : src e ∈ A) :
    signed src tgt t A T =
      signed src tgt t (insert (tgt e) A) (T.erase e) - signed src tgt t A (T.erase e) := by
  classical
  conv_lhs => rw [signed, ← insert_erase he]
  rw [sum_sign_insert (notMem_erase e T)]
  simp only [from_insert hs]; rfl

private def Good (src tgt : E → V) (t : V) (A : Set V) (T : Finset E) : Prop :=
  (∀ g ∈ T, tgt g ∉ A) ∧ (∀ g ∈ T, ¬ Carries src tgt T (tgt g) (src g)) ∧
    (∀ g ∈ T, From src tgt A T (src g) ∧ Carries src tgt T (tgt g) t) ∧ (T = ∅ → t ∈ A)

omit [Fintype E] [DecidableEq E] in
private lemma from_mem_of_no_exit {A : Set V} {T : Finset E} (h : ∀ g ∈ T, src g ∉ A) {y : V}
    (hw : From src tgt A T y) : y ∈ A := by
  obtain ⟨a, ha, hw⟩ := hw
  induction hw with
  | refl => exact ha
  | tail _ hs ih => obtain ⟨g, hg, rfl, rfl⟩ := hs; exact absurd ih (h g hg)

open Classical in
omit [Fintype E] in
private theorem signed_spec (T : Finset E) : ∀ A : Set V,
    (signed src tgt t A T ≠ 0 ↔ Good src tgt t A T) ∧
      (signed src tgt t A T ≠ 0 → signed src tgt t A T = (-1) ^ (#T + #(T.image tgt))) := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  intro A
  have zero : signed src tgt t A T = 0 → ¬ Good src tgt t A T →
      (signed src tgt t A T ≠ 0 ↔ Good src tgt t A T) ∧
        (signed src tgt t A T ≠ 0 → signed src tgt t A T = (-1) ^ (#T + #(T.image tgt))) :=
    fun h1 h2 => ⟨iff_of_false (fun h => h h1) h2, fun h => absurd h1 h⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · have h1 : From src tgt A ∅ t ↔ t ∈ A :=
      ⟨from_mem_of_no_exit (by simp), fun h => ⟨t, h, .refl⟩⟩
    have h2 : signed src tgt t A ∅ = if t ∈ A then 1 else 0 := by
      simp only [signed, powerset_empty, sum_singleton, h1]; simp
    rw [h2]
    by_cases h : t ∈ A <;> simp [Good, h]
  by_cases htA : t ∈ A
  · refine zero (signed_eq_zero he₀ fun S _ => iff_of_true ⟨t, htA, .refl⟩ ⟨t, htA, .refl⟩) fun h => ?_
    by_cases hx : ∃ g ∈ T, src g ∈ A
    · obtain ⟨g, hg, hgA⟩ := hx
      exact (avoid h.1 hgA (h.1 g hg) (h.2.2.1 g hg).2).2 htA
    · push Not at hx
      exact hx e₀ he₀ (from_mem_of_no_exit hx (h.2.2.1 e₀ he₀).1)
  by_cases hin : ∃ g ∈ T, tgt g ∈ A
  · obtain ⟨g, hg, hgA⟩ := hin
    exact zero (signed_eq_zero hg fun S _ => from_insert_of_mem hgA t) fun h => h.1 g hg hgA
  push Not at hin
  by_cases hout : ∃ e ∈ T, src e ∈ A
  swap
  · push Not at hout
    refine zero (sum_eq_zero fun S hS => ?_) fun h =>
      hout e₀ he₀ (from_mem_of_no_exit hout (h.2.2.1 e₀ he₀).1)
    rw [if_neg fun h => htA (from_mem_of_no_exit (fun g hg => hout g (mem_powerset.1 hS hg)) h),
      mul_zero]
  -- `e` leaves the sources `A`: either delete it or add its target to the sources
  obtain ⟨e, he, hsA⟩ := hout
  have hvA := hin e he
  have hss := erase_ssubset he
  have hsub := erase_subset e T
  by_cases htwo : ∃ e' ∈ T, e' ≠ e ∧ tgt e' = tgt e
  · -- another edge enters the same vertex: delete `e`
    obtain ⟨e', he', hne, htt⟩ := htwo
    have he'' : e' ∈ T.erase e := mem_erase.2 ⟨hne, he'⟩
    have h0 : signed src tgt t (insert (tgt e) A) (T.erase e) = 0 := by
      by_contra h
      exact ((ih _ hss _).1.1 h).1 e' he'' (.inl htt)
    have hval := signed_erase (tgt := tgt) (t := t) he hsA
    rw [h0, zero_sub] at hval
    have hgood : Good src tgt t A T ↔ Good src tgt t A (T.erase e) := by
      constructor
      · rintro ⟨-, h2, h3, -⟩
        have hv : From src tgt A (T.erase e) (tgt e) := by
          rcases from_or e (h3 e' he').1 with ⟨a, ha, h⟩ | h
          · exact ⟨a, ha, h.tail ⟨e', he'', rfl, htt⟩⟩
          · exact absurd (htt ▸ h) (h2 e' he')
        refine ⟨fun g hg => hin g (hsub hg), fun g hg h => h2 g (hsub hg) (mono hsub h),
          fun g hg => ⟨?_, (avoid hin hsA (hin g (hsub hg)) (h3 g (hsub hg)).2).1⟩,
          fun h => absurd he'' (by simp [h])⟩
        rcases from_or e (h3 g (hsub hg)).1 with h | h
        · exact h
        · obtain ⟨a, ha, h'⟩ := hv
          exact ⟨a, ha, h'.trans (avoid hin hsA hvA h).1⟩
      · rintro ⟨-, h2, h3, -⟩
        have h4 : ∀ g ∈ T, From src tgt A T (src g) ∧ Carries src tgt T (tgt g) t := by
          intro g hg
          by_cases hge : g = e
          · subst hge; exact ⟨⟨_, hsA, .refl⟩, htt ▸ mono hsub (h3 e' he'').2⟩
          · obtain ⟨⟨a, ha, h5⟩, h6⟩ := h3 g (mem_erase.2 ⟨hge, hg⟩)
            exact ⟨⟨a, ha, mono hsub h5⟩, mono hsub h6⟩
        refine ⟨hin, fun g hg h => ?_, h4, fun h => absurd he (by simp [h])⟩
        have h5 := avoid hin hsA (hin g hg) h
        exact h2 g (mem_erase.2 ⟨fun hge => h5.2 (hge ▸ hsA), hg⟩) h5.1
    obtain ⟨i1, i2⟩ := ih _ hss A
    rw [hval, hgood, neg_ne_zero]
    refine ⟨i1, fun h => ?_⟩
    have himg : (T.erase e).image tgt = T.image tgt := by
      conv_rhs => rw [← insert_erase he, image_insert]
      exact (insert_eq_of_mem (htt ▸ mem_image_of_mem tgt he'')).symm
    rw [i2 h, himg, ← card_erase_add_one he]; ring
  · -- `e` is the only edge into its target: contract it
    push Not at htwo
    have hun : ∀ S ⊆ T.erase e, ¬ From src tgt A S (tgt e) := by
      rintro S hS ⟨a, ha, hw⟩
      rcases ReflTransGen.cases_tail hw with h | ⟨_, _, g, hg, _, h⟩
      · exact hvA (h ▸ ha)
      · exact htwo g (hsub (hS hg)) (mem_erase.1 (hS hg)).1 h
    by_cases hdead : tgt e ≠ t ∧ ∀ g ∈ T, src g ≠ tgt e
    · have hstuck : ∀ S ⊆ T, ∀ y, Carries src tgt S (tgt e) y → y = tgt e := by
        intro S hS y hw
        rcases ReflTransGen.cases_head hw with h | ⟨_, ⟨g, hg, h, _⟩, _⟩
        · exact h.symm
        · exact absurd h (hdead.2 g (hS hg))
      refine zero (signed_eq_zero he fun S hS => ?_) fun h =>
        hdead.1 (hstuck T subset_rfl t (h.2.2.1 e he).2).symm
      rw [from_insert hsA]
      constructor
      · rintro ⟨a, rfl | ha, hw⟩
        · exact absurd (hstuck S (hS.trans hsub) t hw).symm hdead.1
        · exact ⟨a, ha, hw⟩
      · rintro ⟨a, ha, hw⟩; exact ⟨a, .inr ha, hw⟩
    have h0 : signed src tgt t A (T.erase e) = 0 := by
      by_cases hvt : tgt e = t
      · exact sum_eq_zero fun S hS => by
          rw [if_neg (hvt ▸ hun S (mem_powerset.1 hS)), mul_zero]
      · have : ∃ g ∈ T, src g = tgt e := by
          by_contra hn; push Not at hn; exact hdead ⟨hvt, hn⟩
        obtain ⟨g, hg, hgs⟩ := this
        have hge : g ≠ e := fun h => hvA (hgs ▸ h ▸ hsA)
        refine signed_eq_zero (mem_erase.2 ⟨hge, hg⟩) fun S hS => from_insert_of_not ?_ t
        rw [hgs]; exact hun S (hS.trans (erase_subset _ _))
    have hval := signed_erase (tgt := tgt) (t := t) he hsA
    rw [h0, sub_zero] at hval
    have hgood : Good src tgt t A T ↔ Good src tgt t (insert (tgt e) A) (T.erase e) := by
      constructor
      · rintro ⟨-, h2, h3, -⟩
        refine ⟨fun g hg => ?_, fun g hg h => h2 g (hsub hg) (mono hsub h),
          fun g hg => ⟨?_, (avoid hin hsA (hin g (hsub hg)) (h3 g (hsub hg)).2).1⟩, fun h => ?_⟩
        · rintro (h | h)
          · exact htwo g (hsub hg) (mem_erase.1 hg).1 h
          · exact hin g (hsub hg) h
        · rcases from_or e (h3 g (hsub hg)).1 with ⟨a, ha, h⟩ | h
          · exact ⟨a, .inr ha, h⟩
          · exact ⟨_, .inl rfl, (avoid hin hsA hvA h).1⟩
        · have h4 := (avoid hin hsA hvA (h3 e he).2).1
          rw [h] at h4
          rcases ReflTransGen.cases_head h4 with h | ⟨_, ⟨g, hg, _⟩, _⟩
          · exact .inl h.symm
          · simp at hg
      · rintro ⟨-, h2, h3, h4⟩
        have h5 : ∀ g ∈ T, From src tgt A T (src g) ∧ Carries src tgt T (tgt g) t := by
          intro g hg
          by_cases hge : g = e
          · subst hge
            refine ⟨⟨_, hsA, .refl⟩, ?_⟩
            by_cases hvt : tgt g = t
            · exact hvt ▸ .refl
            · have : ∃ k ∈ T, src k = tgt g := by
                by_contra hn; push Not at hn; exact hdead ⟨hvt, hn⟩
              obtain ⟨k, hk, hks⟩ := this
              have hkg : k ≠ g := fun h => hvA (hks ▸ h ▸ hsA)
              exact ReflTransGen.head ⟨k, hk, hks, rfl⟩
                (mono hsub (h3 k (mem_erase.2 ⟨hkg, hk⟩)).2)
          · obtain ⟨⟨a, ha, h5⟩, h6⟩ := h3 g (mem_erase.2 ⟨hge, hg⟩)
            refine ⟨?_, mono hsub h6⟩
            rcases ha with rfl | ha
            · exact ⟨_, hsA, ReflTransGen.head ⟨e, he, rfl, rfl⟩ (mono hsub h5)⟩
            · exact ⟨a, ha, mono hsub h5⟩
        refine ⟨hin, fun g hg h => ?_, h5, fun h => absurd he (by simp [h])⟩
        have h6 := avoid hin hsA (hin g hg) h
        exact h2 g (mem_erase.2 ⟨fun hge => h6.2 (hge ▸ hsA), hg⟩) h6.1
    rw [hval, hgood]
    refine ⟨(ih _ hss _).1, fun h => ?_⟩
    have hv : tgt e ∉ (T.erase e).image tgt := by
      simp only [mem_image, not_exists, not_and]
      exact fun g hg => htwo g (hsub hg) (mem_erase.1 hg).1
    rw [(ih _ hss _).2 h, ← card_erase_add_one he]
    conv_rhs => rw [← insert_erase he, image_insert, card_insert_of_notMem hv, erase_insert (notMem_erase e T)]
    ring

private lemma coeff_connects (src tgt : E → V) (s t : V) (T : Finset E) :
    coeff (connects src tgt s t) T = signed src tgt t {s} T := by
  classical
  refine sum_congr rfl fun S _ => ?_
  have : supp (ind S) = S := by ext; simp [supp, ind]
  simp [qv, connects, this, From]

end

theorem coeff_connects_ne_zero_iff (src tgt : E → V) {s t : V} (hst : s ≠ t) (T : Finset E) :
    coeff (connects src tgt s t) T ≠ 0 ↔ T.Nonempty ∧
      (∀ e ∈ T, ¬ Carries src tgt T (tgt e) (src e)) ∧
        ∀ e ∈ T, Carries src tgt T s (src e) ∧ Carries src tgt T (tgt e) t := by
  rw [coeff_connects, (signed_spec T {s}).1]
  simp only [Good, From, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    exact ⟨nonempty_iff_ne_empty.2 fun h => hst (h4 h).symm, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun g hg h => h2 g hg (h ▸ (h3 g hg).1), h2, h3, fun h => absurd h h1.ne_empty⟩

open Classical in
theorem coeff_connects_eq (src tgt : E → V) (s t : V) {T : Finset E} (h : coeff (connects src tgt s t) T ≠ 0) :
    coeff (connects src tgt s t) T = (-1) ^ (#T + #(T.image tgt)) := by
  rw [coeff_connects] at h ⊢; exact (signed_spec T {s}).2 h

open Classical in
theorem image_tgt_of_coeff_connects_ne_zero (src tgt : E → V) (s t : V) {T : Finset E}
    (h : coeff (connects src tgt s t) T ≠ 0) : T.image tgt = (T.image src ∪ T.image tgt).erase s := by
  rw [coeff_connects, (signed_spec T {s}).1] at h
  obtain ⟨hs, -, hw, -⟩ := h
  ext v
  simp only [mem_image, mem_erase, mem_union]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨hs e he, .inr ⟨e, he, rfl⟩⟩
  · rintro ⟨hv, ⟨e, he, rfl⟩ | h⟩
    · obtain ⟨_, rfl, h⟩ := (hw e he).1
      rcases ReflTransGen.cases_tail h with h | ⟨_, _, g, hg, _, h⟩
      · exact absurd h hv
      · exact ⟨g, hg, h⟩
    · exact h

theorem coeff_connects_mem (src tgt : E → V) (s t : V) (T : Finset E) :
    coeff (connects src tgt s t) T ∈ ({0, 1, -1} : Set ℚ) := by
  classical
  by_cases h : coeff (connects src tgt s t) T = 0
  · simp [h]
  · rw [coeff_connects_eq src tgt s t h]
    exact .inr (neg_one_pow_eq_or ℚ _)

end Cascade.Records.Determination
