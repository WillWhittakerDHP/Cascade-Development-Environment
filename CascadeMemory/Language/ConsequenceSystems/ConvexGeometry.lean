import CascadeMemory.Language.ConsequenceSystems.ClosedSets

/-!
# Anti-exchange, generating sets and meet-distributive lattices

On a finite set of facts, a consequence system has anti-exchange exactly when any two sets with the same
consequences have those consequences already from their common part (`antiExchange_iff_cl_inter_eq`).  The nonempty
finite lattices that arise as the closed sets of such a system in which nothing follows from nothing (a convex geometry)
are the meet-distributive ones (`meetDistributive_iff_closedSets_antiExchange`).  In a finite meet-distributive lattice
the interval below an element down to the meet of the elements it covers is complemented as well as distributive, that
is, Boolean (`meetDistributive_iff_boolean`).

One direction of `Cascade.Language.ConsequenceSystems.meetDistributive_iff_closedSets_antiExchange`, that a
meet-distributive lattice is the lattice of closed sets of a convex geometry, is stated for the dual lattices in
SRC-0342, arXiv 1210.3376v1 (Remark 4, pp. 4-5).  It is credited there to Theorem 3.3 of P. H. Edelman,
*Meet-distributive lattices and the anti-exchange closure*, Algebra Universalis 10 (1980), 290-299 (not read here),
together with a step in a proof of K. Adaricheva, V. A. Gorbunov and V. I. Tumanov; the converse is not stated in that
remark.  Convex geometries are developed in P. H. Edelman and R. E. Jamison, *The theory of convex geometries* (1985;
SRC-0193, not read here). -/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems

open Set

variable {E : Type*} {cl : Set E → Set E}

theorem IsConsequence.cl_insert_of_mem (hcl : IsConsequence cl) {S : Set E} {e : E} (h : e ∈ cl S) :
    cl (insert e S) = cl S :=
  (hcl.subset_iff.2 (insert_subset h (hcl.ext S))).antisymm (hcl.mono (subset_insert _ _))

theorem AntiExchange.cl_inter_eq (h : AntiExchange cl) (hcl : IsConsequence cl) {X Y : Set E} (hX : X.Finite)
    (hY : Y.Finite) (hXY : cl X = cl Y) : cl (X ∩ Y) = cl X := by
  obtain ⟨M, -, hM⟩ := (hX.finite_subsets.subset (t := {M | M ⊆ X ∧ cl M = cl X})
    fun _ h => h.1).exists_le_minimal (a := X) ⟨subset_rfl, rfl⟩
  obtain ⟨hMX, hMc⟩ := hM.prop
  suffices hMY : M ⊆ Y from
    (hcl.mono inter_subset_left).antisymm (hMc ▸ hcl.mono (subset_inter hMX hMY))
  intro x hx
  by_contra hxY
  have hxM : x ∉ cl (M \ {x}) := fun hx' => by
    have he : cl (M \ {x}) = cl M := by
      rw [← hcl.cl_insert_of_mem hx', insert_sdiff_singleton, insert_eq_of_mem hx]
    exact (hM.le_of_le ⟨sdiff_subset.trans hMX, he.trans hMc⟩ sdiff_subset hx).2 rfl
  obtain ⟨C, hMC, hC⟩ := ((hX.union hY).finite_subsets.subset
    (t := {C | C ⊆ X ∪ Y ∧ x ∉ cl C}) fun _ h => h.1).exists_le_maximal (a := M \ {x})
      ⟨sdiff_subset.trans (hMX.trans subset_union_left), hxM⟩
  obtain ⟨hCXY, hxC⟩ := hC.prop
  obtain ⟨y, hy, hyC⟩ : ∃ y ∈ Y, y ∉ cl C := by
    by_contra! hn
    exact hxC (hcl.subset_iff.2 hn (hXY ▸ hcl.ext X (hMX hx)))
  have hxy : x ∈ cl (insert y C) := by
    by_contra hn
    exact hyC (hcl.ext C (hC.le_of_ge ⟨insert_subset (Or.inr hy) hCXY, hn⟩ (subset_insert _ _)
      (mem_insert _ _)))
  refine h C y x (fun he => hxY (he ▸ hy)) hyC hxC hxy ?_
  have : M ⊆ insert x C := fun m hm => or_iff_not_imp_left.2 fun hne => hMC ⟨hm, hne⟩
  exact hcl.mono this (hMc ▸ hXY ▸ hcl.ext Y hy)

theorem antiExchange_iff_cl_inter_eq [Finite E] (hcl : IsConsequence cl) :
    AntiExchange cl ↔ ∀ X Y, cl X = cl Y → cl (X ∩ Y) = cl X := by
  refine ⟨fun h X Y => h.cl_inter_eq hcl X.toFinite Y.toFinite, fun h S e f hne he hf hfe hef => ?_⟩
  have heq : cl (insert e S) = cl (insert f S) :=
    (hcl.subset_iff.2 (insert_subset hef ((subset_insert _ _).trans (hcl.ext _)))).antisymm
      (hcl.subset_iff.2 (insert_subset hfe ((subset_insert _ _).trans (hcl.ext _))))
  have hi : insert e S ∩ insert f S = S := by
    ext x
    constructor
    · rintro ⟨rfl | hx, hx' | hx'⟩
      · exact absurd hx' hne
      all_goals assumption
    · exact fun hx => ⟨Or.inr hx, Or.inr hx⟩
  exact he (hi ▸ (h _ _ heq).symm ▸ hcl.ext _ (mem_insert e S))

/-- Below every element, the interval down to the meet of the elements it covers is distributive. -/
def MeetDistributive (L : Type*) [Lattice L] : Prop :=
  ∀ x m : L, IsGLB {c | c ⋖ x} m → ∀ a ∈ Icc m x, ∀ b ∈ Icc m x, ∀ c ∈ Icc m x, a ⊓ (b ⊔ c) ≤ a ⊓ b ⊔ a ⊓ c

namespace MeetDistributive

variable {L : Type*} [Lattice L] [Finite L]

private theorem exists_glb [Nonempty L] (S : Set L) : ∃ m, IsGLB S m := by
  have := Fintype.ofFinite L
  classical
  let := Fintype.toCompleteLatticeOfNonempty L
  exact ⟨sInf S, isGLB_sInf S⟩

private theorem distrib (h : MeetDistributive L) {x a b c : L} (ha : a ⋖ x) (hb : b ⋖ x) (hc : c ⋖ x) :
    a ⊓ b ≤ c → c = a ∨ c = b := by
  have : Nonempty L := ⟨x⟩
  obtain ⟨m, hm⟩ := exists_glb {c | c ⋖ x}
  intro hle
  by_contra! hn
  have h1 : c ⊔ a = x := hc.wcovBy.sup_eq ha.wcovBy hn.1
  have h2 : c ⊔ b = x := hc.wcovBy.sup_eq hb.wcovBy hn.2
  have hma := hm.1 ha; have hmb := hm.1 hb; have hmc := hm.1 hc
  -- `a = a ⊓ (c ⊔ b) ≤ (a ⊓ c) ⊔ (a ⊓ b) ≤ c`
  have := h x m hm a ⟨hma, ha.le⟩ c ⟨hmc, hc.le⟩ b ⟨hmb, hb.le⟩
  rw [h2, inf_eq_left.2 ha.le] at this
  exact hc.ne (h1 ▸ (sup_eq_left.2 (this.trans (sup_le inf_le_right hle))).symm)

private theorem inf_covBy (h : MeetDistributive L) {x c d : L} (hc : c ⋖ x) (hd : d ⋖ x) (hne : c ≠ d) :
    c ⊓ d ⋖ d := by
  have : Nonempty L := ⟨x⟩
  obtain ⟨m, hm⟩ := exists_glb {c | c ⋖ x}
  have hmc := hm.1 hc; have hmd := hm.1 hd
  refine ⟨inf_le_right.lt_of_ne fun he => ?_, fun z hz hzd => ?_⟩
  · have hdc : d ≤ c := inf_eq_right.1 he
    exact hd.2 (hdc.lt_of_ne hne.symm) hc.lt
  · have hzc : ¬ z ≤ c := fun hzc => hz.not_ge (le_inf hzc hzd.le)
    have hcz : c ⊔ z = x := (hc.eq_or_eq le_sup_left (sup_le hc.le (hzd.le.trans hd.le))).resolve_left
      fun he => hzc (he ▸ le_sup_right)
    have := h x m hm d ⟨hmd, hd.le⟩ c ⟨hmc, hc.le⟩ z ⟨(le_inf hmc hmd).trans hz.le, hzd.le.trans hd.le⟩
    rw [hcz, inf_eq_left.2 hd.le] at this
    exact hzd.not_ge (this.trans (sup_le (inf_comm d c ▸ hz.le) inf_le_right))

private theorem exists_coatom {y x : L} (h : y < x) : ∃ c, y ≤ c ∧ c ⋖ x := exists_le_covBy_of_lt h

private theorem lower (h : MeetDistributive L) (x : L) :
    ∀ c e, c ⋖ x → e ≤ x → ¬ e ≤ c → e ⊓ c ⋖ e := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro c e hc hex hec
    rcases hex.eq_or_lt with rfl | hlt
    · rwa [inf_eq_right.2 hc.le]
    obtain ⟨d, hed, hd⟩ := exists_coatom hlt
    have hne : c ≠ d := fun he => hec (he ▸ hed)
    have := ih d hd.lt (c ⊓ d) e (h.inf_covBy hc hd hne) hed fun hle => hec (hle.trans inf_le_left)
    rwa [inf_comm c d, ← inf_assoc, inf_eq_left.2 hed] at this

private theorem prime (h : MeetDistributive L) (x : L) :
    ∀ c y z, c ⋖ x → y ≤ x → z ≤ x → y ⊓ z ≤ c → y ≤ c ∨ z ≤ c := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    -- below a coatom `d` other than `c`
    have key : ∀ c d y z, c ⋖ x → d ⋖ x → y ≤ d → z ≤ d → y ⊓ z ≤ c → y ≤ c ∨ z ≤ c := by
      intro c d y z hc hd hy hz hyz
      by_cases hne : c = d
      · exact Or.inl (hne ▸ hy)
      · exact (ih d hd.lt (c ⊓ d) y z (h.inf_covBy hc hd hne) hy hz
          (le_inf hyz (inf_le_left.trans hy))).imp (·.trans inf_le_left) (·.trans inf_le_left)
    intro c y z hc hy hz hyz
    rcases hy.eq_or_lt with rfl | hy
    · exact Or.inr (by rwa [inf_eq_right.2 hz] at hyz)
    rcases hz.eq_or_lt with rfl | hz
    · exact Or.inl (by rwa [inf_eq_left.2 hy.le] at hyz)
    obtain ⟨a, hya, ha⟩ := exists_coatom hy
    obtain ⟨b, hzb, hb⟩ := exists_coatom hz
    rcases key c a y (z ⊓ a) hc ha hya inf_le_right ((inf_le_inf_left _ inf_le_left).trans hyz) with h1 | h1
    · exact Or.inl h1
    rcases key c b z (a ⊓ b) hc hb hzb inf_le_right
      ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans h1) with h2 | h2
    · exact Or.inr h2
    rcases h.distrib ha hb hc h2 with rfl | rfl
    · exact Or.inl hya
    · exact Or.inr hzb

theorem _root_.Cascade.Language.ConsequenceSystems.meetDistributive_iff_boolean :
    MeetDistributive L ↔ ∀ x m : L, IsGLB {c | c ⋖ x} m →
      (∀ a ∈ Icc m x, ∀ b ∈ Icc m x, ∀ c ∈ Icc m x, a ⊓ (b ⊔ c) ≤ a ⊓ b ⊔ a ⊓ c) ∧
        ∀ a ∈ Icc m x, ∃ b ∈ Icc m x, a ⊓ b = m ∧ a ⊔ b = x := by
  refine ⟨fun h x m hm => ⟨h x m hm, fun a ha => ?_⟩, fun h x m hm => (h x m hm).1⟩
  -- a minimal `b` in the interval with `a ⊔ b = x` is a complement of `a`
  obtain ⟨b, -, hb⟩ := (toFinite {b | b ∈ Icc m x ∧ a ⊔ b = x}).exists_le_minimal (a := x)
    ⟨⟨ha.1.trans ha.2, le_rfl⟩, sup_eq_right.2 ha.2⟩
  obtain ⟨hbI, hab⟩ := hb.prop
  refine ⟨b, hbI, (hm.2 fun c hc => ?_).antisymm (le_inf ha.1 hbI.1), hab⟩
  by_cases hac : a ≤ c
  · exact inf_le_left.trans hac
  have hx : a ⊔ b ⊓ c = x := by
    by_contra hne
    obtain ⟨d, hd, hdx⟩ := exists_coatom ((sup_le ha.2 (inf_le_left.trans hbI.2)).lt_of_ne hne)
    rcases h.prime x d b c hdx hbI.2 hc.le (le_sup_right.trans hd) with hbd | hcd
    · exact hdx.lt.not_ge (hab ▸ sup_le (le_sup_left.trans hd) hbd)
    · rcases hc.eq_or_eq hcd hdx.le with rfl | rfl
      · exact hac (le_sup_left.trans hd)
      · exact hdx.lt.ne rfl
  exact inf_le_right.trans
    ((hb.le_of_le ⟨⟨le_inf hbI.1 (hm.1 hc), inf_le_left.trans hbI.2⟩, hx⟩ inf_le_left).trans inf_le_right)

/-- The consequence system on the join-irreducibles: what lies below the join of the given ones. -/
private def irrCl (L : Type*) [Lattice L] (S : Set {j : L // SupIrred j}) : Set {j : L // SupIrred j} :=
  {j | ∀ u : L, (∀ s ∈ S, s.1 ≤ u) → j.1 ≤ u}

omit [Finite L] in
private theorem irrCl_consequence : IsConsequence (irrCl L) where
  ext _ j hj _ hu := hu j hj
  mono h _ hj u hu := hj u fun s hs => hu s (h hs)
  idem _ := Subset.antisymm (fun _ hj u hu => hj u fun _ hs => hs u hu) fun j hj _ hu => hu j hj

private theorem exists_lub [Nonempty L] (S : Set L) : ∃ m, IsLUB S m := by
  have := Fintype.ofFinite L
  classical
  let := Fintype.toCompleteLatticeOfNonempty L
  exact ⟨sSup S, isLUB_sSup S⟩

private theorem irr_antiExchange (h : MeetDistributive L) : AntiExchange (irrCl L) := by
  intro S e f hne he hf hfe hef
  have : Nonempty L := ⟨e.1⟩
  obtain ⟨s, hs⟩ := exists_lub (Subtype.val '' S)
  have hsS : ∀ t ∈ S, t.1 ≤ s := fun t ht => hs.1 ⟨t, ht, rfl⟩
  have hle : ∀ {u}, (∀ t ∈ S, t.1 ≤ u) → s ≤ u := fun hu => hs.2 (by rintro _ ⟨t, ht, rfl⟩; exact hu t ht)
  have hes : ¬ e.1 ≤ s := fun hes => he fun u hu => hes.trans (hle hu)
  have hfe' : ∀ u, s ≤ u → e.1 ≤ u → f.1 ≤ u := fun u h1 h2 => hfe u (by
    rintro t (rfl | ht); exacts [h2, (hsS t ht).trans h1])
  have hef' : ∀ u, s ≤ u → f.1 ≤ u → e.1 ≤ u := fun u h1 h2 => hef u (by
    rintro t (rfl | ht); exacts [h2, (hsS t ht).trans h1])
  have hfx : f.1 ≤ s ⊔ e.1 := hfe' _ le_sup_left le_sup_right
  obtain ⟨c, hsc, hc⟩ := exists_coatom (left_lt_sup.2 hes)
  have hec : ¬ e.1 ≤ c := fun hec => hc.lt.not_ge (sup_le hsc hec)
  have hfc : ¬ f.1 ≤ c := fun hfc => hec (hef' c hsc hfc)
  have hinf : ¬ e.1 ⊓ f.1 ≤ c := fun hi => (h.prime _ c _ _ hc le_sup_right hfx hi).elim hec hfc
  -- an irreducible not below `c` lies below every element under it that is not below `c`
  have least : ∀ j : {j : L // SupIrred j}, j.1 ≤ s ⊔ e.1 → ¬ j.1 ≤ c → ∀ y ≤ j.1, ¬ y ≤ c → y = j.1 := by
    intro j hj hjc y hy hyc
    have hcov := h.lower _ c j.1 hc hj hjc
    have : y ⊔ j.1 ⊓ c = j.1 := (hcov.eq_or_eq le_sup_right (sup_le hy inf_le_left)).resolve_left
      fun heq => hyc ((heq ▸ le_sup_left : y ≤ j.1 ⊓ c).trans inf_le_right)
    exact (j.2.2 this).resolve_right fun heq => hjc (inf_eq_left.1 heq)
  exact hne (Subtype.ext ((least e le_sup_right hec _ inf_le_left hinf).symm.trans
    (least f hfx hfc _ inf_le_right hinf)))

private theorem le_of_irr {a b : L} (h : ∀ j : {j : L // SupIrred j}, j.1 ≤ a → j.1 ≤ b) : a ≤ b := by
  have : Nonempty L := ⟨a⟩
  have := Fintype.ofFinite L
  classical
  let := Fintype.toBoundedOrder (α := L)
  obtain ⟨t, rfl, ht⟩ := exists_supIrred_decomposition a
  exact Finset.sup_le fun j hj => h ⟨j, ht hj⟩ (Finset.le_sup (f := id) hj)

private theorem exists_irr_iso [Nonempty L] :
    Nonempty (L ≃o {C : Set {j : L // SupIrred j} // irrCl L C = C}) := by
  let g : L → {C : Set {j : L // SupIrred j} // irrCl L C = C} := fun a =>
    ⟨{j | j.1 ≤ a}, Subset.antisymm (fun _ hj => hj a fun _ hs => hs) (irrCl_consequence.ext _)⟩
  have hg : ∀ a b, g a ≤ g b ↔ a ≤ b := fun a b =>
    ⟨fun h => le_of_irr fun j hj => h hj, fun h j hj => le_trans (α := L) hj h⟩
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g hg) fun C => ?_⟩
  obtain ⟨s, hs⟩ := exists_lub (Subtype.val '' C.1)
  refine ⟨s, Subtype.ext (Subset.antisymm (fun j hj => ?_) fun j hj => hs.1 ⟨j, hj, rfl⟩)⟩
  rw [← C.2]
  exact fun u hu => le_trans (α := L) hj (hs.2 (by rintro _ ⟨t, ht, rfl⟩; exact hu t ht))

end MeetDistributive

private theorem meetDistributive_of_iso {L : Type*} [Lattice L] [Finite E] (hcl : IsConsequence cl)
    (hA : AntiExchange cl) (i : L ≃o {C : Set E // cl C = C}) : MeetDistributive L := by
  intro x m hm a ha b hb c hc
  have hcov : ∀ d, d ⋖ x → ∀ p q, p ∈ (i x).1 → q ∈ (i x).1 → p ∉ (i d).1 → q ∉ (i d).1 → p = q := by
    intro d hd p q hp hq hpd hqd
    have full : ∀ p ∈ (i x).1, p ∉ (i d).1 → cl (insert p (i d).1) = (i x).1 := by
      intro p hp hpd
      let K : {C : Set E // cl C = C} := ⟨cl (insert p (i d).1), hcl.idem _⟩
      have h1 : i d ≤ K := (subset_insert p (i d).1).trans (hcl.ext _)
      have h2 : K ≤ i x := by
        change cl _ ⊆ (i x).1
        rw [← (i x).2]
        exact hcl.mono (insert_subset hp (i.monotone hd.le))
      rcases ((apply_covBy_apply_iff i).2 hd).eq_or_eq h1 h2 with h | h
      · exact absurd (h ▸ hcl.ext _ (mem_insert p _) : p ∈ (i d).1) hpd
      · exact congrArg Subtype.val h
    by_contra hne
    have hd' := (i d).2
    refine hA (i d).1 p q hne (by rwa [hd']) (by rwa [hd']) ?_ ?_
    · rwa [full p hp hpd]
    · rwa [full q hq hqd]
  have hsup : (i (b ⊔ c)).1 ⊆ (i b).1 ∪ (i c).1 := by
    intro z hz
    by_contra hn
    rw [mem_union, not_or] at hn
    have hzx : z ∈ (i x).1 := i.monotone (sup_le hb.2 hc.2) hz
    obtain ⟨d, hd, hzd⟩ : ∃ d, d ⋖ x ∧ z ∉ (i d).1 := by
      by_contra! hall
      let K : {C : Set E // cl C = C} := ⟨cl {z}, hcl.idem _⟩
      have hK : i.symm K ≤ m := hm.2 fun d hd => i.symm_apply_le.2 (by
        change cl {z} ⊆ (i d).1
        rw [← (i d).2]
        exact hcl.mono (singleton_subset_iff.2 (hall d hd)))
      exact hn.1 (i.monotone hb.1 (i.symm_apply_le.1 hK (hcl.ext _ rfl)))
    have below : ∀ e ∈ Icc m x, z ∉ (i e).1 → e ≤ d := fun e he hze => i.le_iff_le.1 fun w hw => by
      by_contra hwd
      exact hze (hcov d hd w z (i.monotone he.2 hw) hzx hwd hzd ▸ hw)
    exact hzd (i.monotone (sup_le (below b hb hn.1) (below c hc hn.2)) hz)
  refine i.le_iff_le.1 fun z hz => ?_
  have hza : z ∈ (i a).1 := i.monotone inf_le_left hz
  have inf_mem : ∀ e, z ∈ (i e).1 → z ∈ (i (a ⊓ e)).1 := by
    intro e hze
    let K : {C : Set E // cl C = C} := ⟨cl {z}, hcl.idem _⟩
    have : ∀ e, z ∈ (i e).1 → i.symm K ≤ e := fun e he => i.symm_apply_le.2 (by
      change cl {z} ⊆ (i e).1
      rw [← (i e).2]
      exact hcl.mono (singleton_subset_iff.2 he))
    exact i.symm_apply_le.1 (le_inf (this a hza) (this e hze)) (hcl.ext _ rfl)
  rcases hsup (i.monotone inf_le_right hz) with h | h
  · exact i.monotone le_sup_left (inf_mem b h)
  · exact i.monotone le_sup_right (inf_mem c h)

universe u in
theorem meetDistributive_iff_closedSets_antiExchange (L : Type u) [Lattice L] [Finite L] [Nonempty L] :
    MeetDistributive L ↔ ∃ (E : Type u) (_ : Finite E) (cl : Set E → Set E),
      IsConsequence cl ∧ AntiExchange cl ∧ cl ∅ = ∅ ∧ Nonempty (L ≃o {C : Set E // cl C = C}) := by
  constructor
  · refine fun h => ⟨_, Subtype.finite, MeetDistributive.irrCl L, MeetDistributive.irrCl_consequence,
      h.irr_antiExchange, ?_, MeetDistributive.exists_irr_iso⟩
    exact eq_empty_of_forall_notMem fun j hj => j.2.1 fun b _ => hj b (by simp)
  · rintro ⟨E, _, cl, hcl, hA, -, ⟨i⟩⟩
    exact meetDistributive_of_iso hcl hA i

end Cascade.Language.ConsequenceSystems
