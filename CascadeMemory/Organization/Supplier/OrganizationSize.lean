import CascadeMemory.Organization.Supplier.UnknownOrganization
import CascadeMemory.Reorganization.Refinement.Subhierarchy

/-!
# Organizations with a known number of blobs

An organization can be given further blobs without changing its supplier (`exists_org_size`).  So a list of readings
without conflict (`Readings.Conflict`) is given by some well-formed organization of `n` blobs exactly from some `n` on
(`exists_fits_size_iff`), and for each question the verdict over the well-formed organizations of `n` blobs is, from some
`n` on, the verdict over those of any size (`semanticAnswerOver_size`).

The least number depends on the readings.  A constituent that is not a member needs three blobs
(`fits_constituent_not_member_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.OrganizationSize
open Cascade Cascade.Reference Cascade.FinHigraph Realization Readings UnknownOrganization
open Cascade.Reorganization.Refinement (wellFormed_iff restrict restrictH restrictIndex restrictMap restrictIndex_eq_some
  restrict_atomCorrespondence)

/-- The organization with blobs `O.n`, …, `m - 1` added, which contain nothing, hold nothing and have no edge. -/
def pad (O : Org) {m : ℕ} (h : O.n ≤ m) : Org where
  n := m
  H :=
    { sub := fun x => if hx : x.val < O.n then (O.H.sub ⟨x, hx⟩).map (Fin.castLE h) else []
      comp := fun x y => if hxy : x.val < O.n ∧ y.val < O.n then O.H.comp ⟨x, hxy.1⟩ ⟨y, hxy.2⟩ else 0
      edge := O.H.edge.map fun e => (Fin.castLE h e.1, Fin.castLE h e.2) }
  μ := fun x => if hx : x.val < O.n then O.μ ⟨x, hx⟩ else []

variable {O : Org} {m : ℕ} (h : O.n ≤ m)

abbrev up (x : Fin O.n) : Fin (pad O h).n := Fin.castLE h x

theorem up_injective : Function.Injective (up h) := Fin.castLE_injective h

theorem pad_sub (x : Fin O.n) : (pad O h).H.sub (up h x) = (O.H.sub x).map (up h) :=
  dite_eq_left x.2

theorem pad_mu (x : Fin O.n) : (pad O h).μ (up h x) = O.μ x := dite_eq_left x.2

theorem pad_comp (x y : Fin O.n) : (pad O h).H.comp (up h x) (up h y) = O.H.comp x y := dite_eq_left ⟨x.2, y.2⟩

theorem pad_new {x : Fin (pad O h).n} (hx : ¬ x.val < O.n) : (pad O h).H.sub x = [] ∧ (pad O h).μ x = [] :=
  ⟨dite_eq_right hx, dite_eq_right hx⟩

theorem eq_up_of_mem_sub {x y : Fin (pad O h).n} (hy : y ∈ (pad O h).H.sub x) :
    ∃ x' y', x = up h x' ∧ y = up h y' ∧ y' ∈ O.H.sub x' := by
  by_cases hx : x.val < O.n
  · rw [show x = up h ⟨x, hx⟩ from rfl, pad_sub] at hy
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    exact ⟨⟨x, hx⟩, y', rfl, rfl, hy'⟩
  · rw [(pad_new h hx).1] at hy; cases hy

theorem subPlus_pad {x a : Fin (pad O h).n} (hp : (pad O h).H.SubPlus x a) :
    ∃ x' a', x = up h x' ∧ a = up h a' ∧ O.H.SubPlus x' a' := by
  induction hp with
  | single hy =>
    obtain ⟨x', y', e, e', hy⟩ := eq_up_of_mem_sub h hy
    exact ⟨x', y', e, e', .single hy⟩
  | tail _ hy ih =>
    obtain ⟨x', a', rfl, rfl, ih⟩ := ih
    obtain ⟨a'', y', e, e', hy⟩ := eq_up_of_mem_sub h hy
    obtain rfl := up_injective h e
    exact ⟨x', y', rfl, e', .tail ih hy⟩

theorem pad_wellFormed (w : O.wellFormed = true) : (pad O h).wellFormed = true := by
  have inj := up_injective h
  rw [wellFormed_iff] at w ⊢
  refine ⟨fun x hx => ?_, fun x y hy z hz hne a ha ha' => ?_, fun x y b hx hy hb hb' => ?_⟩
  · obtain ⟨x', a', rfl, e, hp⟩ := subPlus_pad h hx
    obtain rfl := inj e
    exact w.1 _ hp
  · obtain ⟨x, y, rfl, rfl, hy₀⟩ := eq_up_of_mem_sub h hy
    obtain ⟨x', z, e, rfl, hz₀⟩ := eq_up_of_mem_sub h hz
    obtain rfl := inj e
    obtain ⟨y', a, e, rfl, ha⟩ := subPlus_pad h ha
    obtain rfl := inj e
    obtain ⟨z', a', e, e', ha'⟩ := subPlus_pad h ha'
    obtain rfl := inj e
    obtain rfl := inj e'
    rw [pad_comp, pad_comp] at hne
    exact w.2.1 x y hy₀ z hz₀ hne a ha ha'
  · by_cases hx' : x.val < O.n
    · by_cases hy' : y.val < O.n
      · rw [show x = up h ⟨x, hx'⟩ from rfl] at hx hb ⊢
        rw [show y = up h ⟨y, hy'⟩ from rfl] at hy hb' ⊢
        rw [pad_sub, List.map_eq_nil_iff] at hx hy
        rw [pad_mu] at hb hb'
        exact congrArg _ (w.2.2 _ _ b hx hy hb hb')
      · rw [(pad_new h hy').2] at hb'; cases hb'
    · rw [(pad_new h hx').2] at hb; cases hb

theorem restrict_pad : restrict (pad O h) (up h) = O := by
  have ix (x : Fin O.n) : restrictIndex (up h) (up h x) = some x :=
    (restrictIndex_eq_some (O := pad O h) (up_injective h)).2 rfl
  have hH : restrictH (pad O h).H (up h) = O.H := by
    have h1 : (restrictH (pad O h).H (up h)).sub = O.H.sub := funext fun x => by
      change ((pad O h).H.sub (up h x)).filterMap _ = _
      rw [pad_sub, List.filterMap_map]
      exact (List.filterMap_congr fun y _ => ix y).trans List.filterMap_some
    have h2 : (restrictH (pad O h).H (up h)).comp = O.H.comp := funext₂ (pad_comp h)
    have h3 : (restrictH (pad O h).H (up h)).edge = O.H.edge := by
      change (O.H.edge.map fun e => (up h e.1, up h e.2)).filterMap _ = _
      rw [List.filterMap_map]
      exact (List.filterMap_congr fun e _ => by simp [ix]).trans List.filterMap_some
    exact congr (congr (congrArg FinHigraph.mk h1) h2) h3
  exact congr (congrArg (Org.mk O.n) hH) (funext fun x => pad_mu h x)

theorem pad_atoms : (pad O h).atoms = O.atoms := by
  refine Atoms.ext_holds fun k b => ?_
  have cor := restrict_atomCorrespondence (O := pad O h) (up_injective h)
    (fun x y hy => by
      obtain ⟨_, y', _, rfl, _⟩ := eq_up_of_mem_sub h hy
      exact ⟨y', rfl⟩)
    fun u x hu => by
      obtain ⟨e, -, he⟩ := List.mem_map.1 hu
      exact ⟨e.1, (Prod.ext_iff.1 he).1⟩
  rw [restrict_pad] at cor
  by_cases hX : k.whole < O.n
  · have hg {X} (hX : X < O.n) : restrictMap (O := pad O h) (up h) X = X := dite_eq_left hX
    cases k with
    | constituent X => have := cor.constituent X b trivial; rw [hg (X := X) hX] at this; exact this
    | member X => have := cor.member X b trivial; rw [hg (X := X) hX] at this; exact this
    | inComponent X c => have := cor.inComponent X c b trivial; rw [hg (X := X) hX] at this; exact this
    | reaches X ℓ => have := cor.reach X ℓ b trivial; rw [hg (X := X) hX] at this; exact this
  · -- a blob that is added says nothing
    have none {x : Fin (pad O h).n} (hx : ¬ x.val < O.n) : ¬ ConstituentOf (pad O h).H (pad O h).μ x b := by
      rw [constituentOf_iff, (pad_new h hx).1, (pad_new h hx).2]; simp
    refine iff_of_false ?_ ?_
    · cases k with
      | constituent X => exact fun ⟨_, hc⟩ => none hX hc
      | member X =>
        rintro ⟨_, hm⟩
        rw [ordMeans_atom_iff, (pad_new h hX).1, (pad_new h hX).2] at hm
        simp at hm
      | inComponent X c =>
        rintro ⟨_, hp, -⟩
        rw [(pad O h).H.partitioned_false_of_sub_nil (pad_new h hX).1] at hp
        cases hp
      | reaches X ℓ =>
        rintro ⟨hX', y, a, h1, h2, h3, k, -, hw⟩
        cases hw with
        | nil => exact none hX ⟨y, h3, h1, h2⟩
        | snoc _ he =>
          obtain ⟨e, -, he⟩ := List.mem_map.1 he
          exact hX (by rw [show X = e.2.val from (congrArg Fin.val (Prod.ext_iff.1 he).2).symm]; exact e.2.2)
    · cases k <;> exact fun ho => hX ho.1

theorem exists_org_size {O : Org} (w : O.wellFormed = true) {m : ℕ} (h : O.n ≤ m) :
    ∃ O' : Org, O'.wellFormed = true ∧ O'.n = m ∧ O'.atoms = O.atoms :=
  ⟨pad O h, pad_wellFormed h w, rfl, pad_atoms h⟩

theorem exists_fits_size_iff {r : List ((Key × ℕ) × Bool)} (h : ¬ Conflict r) :
    ∃ n₀, ∀ n, (∃ O : Org, O.wellFormed = true ∧ O.n = n ∧ Fits O.atoms r) ↔ n₀ ≤ n := by
  classical
  have hex : ∃ n, ∃ O : Org, O.wellFormed = true ∧ O.n = n ∧ Fits O.atoms r := by
    obtain ⟨O, w, -, hf⟩ := (exists_fits_iff_not_conflict r 0).2 h
    exact ⟨_, O, w, rfl, hf⟩
  refine ⟨Nat.find hex, fun n => ⟨Nat.find_min' hex, fun hn => ?_⟩⟩
  obtain ⟨O, w, e, hf⟩ := Nat.find_spec hex
  obtain ⟨O', w', e', ha⟩ := exists_org_size w (e.trans_le hn)
  exact ⟨O', w', e', ha ▸ hf⟩

theorem semanticAnswerOver_size (I : InputA) (q : Question) : ∃ n₀, ∀ n ≥ n₀,
    semanticAnswerOver {A | ∃ O : Org, O.wellFormed = true ∧ O.n = n ∧ A = O.atoms} I q =
      semanticAnswerOver {A | Organizational A} I q := by
  have key a : ∃ n₀, ∀ n ≥ n₀, PossibleAnsOver {A | Organizational A} I q a →
      PossibleAnsOver {A | ∃ O : Org, O.wellFormed = true ∧ O.n = n ∧ A = O.atoms} I q a := by
    by_cases h : PossibleAnsOver {A | Organizational A} I q a
    · obtain ⟨_, ⟨O, w, -, rfl⟩, h⟩ := (possibleAnsOver_organizations 0 I q a).2 h
      refine ⟨O.n, fun n hn _ => ?_⟩
      obtain ⟨O', w', e, ha⟩ := exists_org_size w hn
      exact ⟨_, ⟨O', w', e, rfl⟩, ha ▸ h⟩
    · exact ⟨0, fun _ _ h' => absurd h' h⟩
  choose m hm using key
  refine ⟨m .yes + m .no + m .inapplicable, fun n hn => semanticAnswerOver_congr fun a => ⟨?_, hm a n ?_⟩⟩
  · rintro ⟨_, ⟨O, w, -, rfl⟩, h⟩; exact ⟨_, organizational_atoms w, h⟩
  · cases a <;> omega

theorem fits_constituent_not_member_iff (n : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ O.n = n ∧
      Fits O.atoms [((.constituent 0, 0), true), ((.member 0, 0), false)]) ↔ 3 ≤ n := by
  simp only [Fits, List.forall_mem_cons, iff_true, Bool.false_eq_true, iff_false, List.not_mem_nil, false_implies,
    implies_true, and_true]
  constructor
  · rintro ⟨O, w, rfl, hc, hm⟩
    exact three_le_of_constituent_not_member (O.acyclic_of_wellFormed w) hc hm
  · intro hn
    obtain ⟨O, w, e, -, hc, hm⟩ := three_blobs
    obtain ⟨O', w', e', ha⟩ := exists_org_size w (e.trans_le hn)
    exact ⟨O', w', e', ha ▸ ⟨hc, hm⟩⟩

end Cascade.Organization.Supplier.OrganizationSize
