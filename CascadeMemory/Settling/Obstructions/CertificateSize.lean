import CascadeMemory.Settling.Obstructions.AccessClasses

/-!
# How many responses bound the certificates of a demand

An obstruction containing a situation with `d` acceptable responses has at most `d + 1` members
(`encard_obstruction_le`), and at most `d` acceptable responses for every situation give witness size at most `d + 1`
(`kWitnessed_of_encard_le`); `AllBut` attains both (`encard_wholesOf_allBut`, `allBut_tight`).  The maximal resolving
states are the maximal response fibres (`maximal_mem_mentionSome_iff`), so there are at most as many of them as
responses (`encard_maximal_mentionSome_le`).

For the demand to name the value of `q`, the obstructions are at least as many as the situations whose value differs
from that of a given one (`encard_ne_le_encard_obstructions`).  When different situations have different response sets,
there are at most as many obstructions as minimal families of sets of responses with no common member, the number for
the demand whose situations are all the sets of responses (`encard_obstructions_le`).  That demand has as many maximal
resolving states as responses (`encard_maximal_mentionSome_mem`).  With `n` situations, each with at most `d` acceptable
responses, there are at most `∑ j ≤ d + 1, n.choose j` obstructions (`encard_obstructions_le_sum_choose`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions.AccessWitness

open _root_.Inquiry.Resolution _root_.Organization.Incidence Inquiry.Issues.ObstructionBreaking
  Inquiry.Issues.MentionSome
open Function (Injective)

variable {X Y : Type} {R : X → Y → Prop}

theorem exists_small_unresolved {Γ : Set X} {x : X} (hΓ : Γ ∉ mentionSome R) (hx : x ∈ Γ) :
    ∃ T ⊆ Γ, x ∈ T ∧ T ∉ mentionSome R ∧ T.encard ≤ (wholesOf R x).encard + 1 := by
  have h (y : Y) : ∃ z ∈ Γ, ¬ R z y := by
    by_contra hy; push Not at hy; exact hΓ ⟨y, hy⟩
  choose f hf hR using h
  refine ⟨insert x (f '' wholesOf R x), Set.insert_subset hx (Set.image_subset_iff.2 fun y _ => hf y), .inl rfl, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact hR y (hy _ (.inr ⟨y, hy x (.inl rfl), rfl⟩))
  · exact (Set.encard_insert_le _ _).trans (by gcongr; exact Set.encard_image_le _ _)

theorem encard_obstruction_le {S : Set X} {x : X} (hS : IsObstruction (mentionSome R) S) (hx : x ∈ S) :
    S.encard ≤ (wholesOf R x).encard + 1 := by
  obtain ⟨T, hTS, -, hT, hk⟩ := exists_small_unresolved hS.1 hx
  obtain rfl | h := hTS.eq_or_ssubset
  exacts [hk, (hT (hS.2 T h)).elim]

theorem kWitnessed_of_encard_le {d : ℕ} (hd : ∀ x, (wholesOf R x).encard ≤ d) :
    KWitnessed (d + 1) (mentionSome R) := by
  intro Γ h
  by_contra hΓ
  obtain rfl | ⟨x, hx⟩ := Γ.eq_empty_or_nonempty
  · exact hΓ (h ∅ subset_rfl (by simp))
  obtain ⟨T, hTΓ, -, hT, hk⟩ := exists_small_unresolved hΓ hx
  exact hT (h T hTΓ (hk.trans (by push_cast; gcongr; exact hd x)))

theorem encard_wholesOf_allBut {n : ℕ} (x : Fin n) : (wholesOf AllBut x).encard + 1 = n := by
  have : wholesOf AllBut x = {x}ᶜ := rfl
  rw [this, ← Set.encard_singleton x, add_comm, Set.encard_add_encard_compl]
  simp

theorem maximal_mem_mentionSome_iff (S : Set X) :
    Maximal (· ∈ mentionSome R) S ↔ Maximal (· ∈ Set.range (fib R)) S := by
  constructor
  · rintro ⟨⟨y, hy⟩, h⟩
    have e : S = fib R y := Set.Subset.antisymm hy (h ⟨y, fun _ hx => hx⟩ hy)
    exact ⟨⟨y, e.symm⟩, by rintro _ ⟨z, rfl⟩ hz; exact h ⟨z, fun _ hx => hx⟩ hz⟩
  · rintro ⟨⟨y, rfl⟩, h⟩
    exact ⟨⟨y, fun _ hx => hx⟩, fun T ⟨z, hz⟩ hT x hx => h ⟨z, rfl⟩ (fun _ hy => hz _ (hT hy)) (hz x hx)⟩

theorem encard_maximal_mentionSome_le (R : X → Y → Prop) :
    {S | Maximal (· ∈ mentionSome R) S}.encard ≤ ENat.card Y :=
  calc _ ≤ (Set.range (fib R)).encard := Set.encard_le_encard fun S hS => ((maximal_mem_mentionSome_iff S).1 hS).1
    _ ≤ _ := by rw [← Set.image_univ, ← Set.encard_univ]; exact Set.encard_image_le _ _

theorem encard_ne_le_encard_obstructions (q : X → Y) (x₀ : X) :
    {x | q x ≠ q x₀}.encard ≤ {S | IsObstruction (partIssue q) S}.encard := by
  have : Nonempty Y := ⟨q x₀⟩
  refine Set.encard_le_encard_of_injOn (f := fun x => {x, x₀})
    (fun x hx => (partIssue_obstruction_iff q _).2 ⟨x, x₀, hx, rfl⟩) fun x hx z _ h => ?_
  have hxz : x ∈ ({z, x₀} : Set X) := (Set.ext_iff.1 h x).1 (.inl rfl)
  exact hxz.resolve_right fun e => hx (congrArg q e)

theorem encard_obstructions_le (hR : Injective (wholesOf R)) :
    {S | IsObstruction (mentionSome R) S}.encard ≤
      {F | IsObstruction (mentionSome fun (B : Set Y) y => y ∈ B) F}.encard :=
  Set.encard_le_encard_of_injOn (f := (wholesOf R '' ·)) (fun S hS => (isObstruction_image_iff hR S).2 hS)
    hR.image_injective.injOn

theorem encard_obstructions_le_sum_choose [Finite X] {d : ℕ} (hd : ∀ x, (wholesOf R x).encard ≤ d) :
    {S | IsObstruction (mentionSome R) S}.encard ≤ (∑ j ∈ Finset.range (d + 2), (Nat.card X).choose j : ℕ) := by
  classical
  have := Fintype.ofFinite X
  let F := (Finset.range (d + 2)).biUnion fun j => (Finset.univ : Finset X).powersetCard j
  have hF : F.card ≤ ∑ j ∈ Finset.range (d + 2), (Nat.card X).choose j :=
    Finset.card_biUnion_le.trans (by simp)
  refine (Set.encard_le_encard (t := (fun s : Finset X => (s : Set X)) '' F) fun S hS => ?_).trans
    ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hF))
  refine ⟨S.toFinset, ?_, by simp⟩
  have hk : S.encard ≤ (d + 1 : ℕ) := by
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · simp
    · exact (encard_obstruction_le hS hx).trans (by push_cast; gcongr; exact hd x)
  rw [Set.encard_eq_coe_toFinset_card, Nat.cast_le] at hk
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le hk),
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩)

theorem encard_maximal_mentionSome_mem (Y : Type) :
    {S | Maximal (· ∈ mentionSome fun (B : Set Y) y => y ∈ B) S}.encard = ENat.card Y := by
  refine (encard_maximal_mentionSome_le _).antisymm ?_
  rw [← Set.encard_univ]
  refine Set.encard_le_encard_of_injOn (f := fun y => {B : Set Y | y ∈ B}) (fun y _ => ⟨⟨y, fun _ h => h⟩, ?_⟩)
    fun y _ z _ h => ?_
  · rintro T ⟨z, hz⟩ hT B hB
    obtain rfl : z = y := hz {y} (hT rfl)
    exact hz B hB
  · exact (show y = z from (Set.ext_iff.1 h {z}).2 rfl)

end Cascade.Settling.Obstructions.AccessWitness
