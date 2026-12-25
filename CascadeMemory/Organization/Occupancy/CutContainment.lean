import CascadeMemory.Organization.Occupancy.AtomicProfiles

/-!
# Containment shows when blobs are cut out

Cutting out the blobs `F` leaves them with no subblobs and in no blob (`cut`).

* A blob contains a bearer that is at `Y` after the cut iff `Y` is left without subblobs and is reached from that blob
  through containment outside `F` (`constituent_mem_profile_cut`).
* Two forms of organization with three blobs can differ in containment and agree on every key and bearer wherever the
  bearers are; cutting out one blob tells them apart (`hidden_containment`).
* Cutting out more and more blobs, the contained before the containing, brings each blob to a stage at which the
  blobs that contain a bearer there are exactly the blobs that contain it.  Every acyclic form has such an increasing
  family of cuts, chosen from its own containment (`increasing_cuts_show_containment`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.AtomicProfiles

open Cascade Cascade.Reference Cascade.FinHigraph Organization.Supplier.Realization

variable {n : ℕ}

/-- The blobs of `F` cut out: they contain nothing and nothing contains them. -/
def cut (H : FinHigraph n) (F : Finset (Fin n)) : FinHigraph n :=
  { H with sub := fun x => if x ∈ F then [] else (H.sub x).filter (· ∉ F) }

variable {H : FinHigraph n} {F : Finset (Fin n)}

theorem mem_cut_sub {x y : Fin n} : y ∈ (cut H F).sub x ↔ y ∈ H.sub x ∧ x ∉ F ∧ y ∉ F := by
  by_cases h : x ∈ F <;> simp [cut, h]

theorem constituent_mem_profile_cut {X Y : Fin n} : .constituent X ∈ profile (cut H F) Y ↔
    (Y ∈ F ∨ ∀ z ∈ H.sub Y, z ∈ F) ∧ Relation.ReflTransGen (fun a b => b ∈ H.sub a ∧ a ∉ F ∧ b ∉ F) X Y := by
  have e : (cut H F).SubRel = fun a b => b ∈ H.sub a ∧ a ∉ F ∧ b ∉ F := by
    funext a b
    exact propext mem_cut_sub
  rw [constituent_mem_profile]
  change _ ∧ (∃ h, Relation.ReflTransGen (cut H F).SubRel ⟨X, h⟩ Y) ↔ _
  rw [e]
  refine and_congr ?_ ⟨fun ⟨_, h⟩ => h, fun h => ⟨X.2, h⟩⟩
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [mem_cut_sub]
  by_cases h : Y ∈ F <;> simp [h]

theorem hidden_containment : ∃ H H' : FinHigraph 3, H.SubStar 2 1 ∧ ¬H'.SubStar 2 1 ∧
    (∀ μ, (⟨3, H, μ⟩ : Org).wellFormed = (⟨3, H', μ⟩ : Org).wellFormed) ∧
    (⟨3, H, fun _ => []⟩ : Org).wellFormed = true ∧
    (∀ μ k b, (⟨3, H, μ⟩ : Org).atoms.holds k b ↔ (⟨3, H', μ⟩ : Org).atoms.holds k b) ∧
    .constituent 2 ∈ profile (cut H {0}) 1 ∧ .constituent 2 ∉ profile (cut H' {0}) 1 := by
  let H : FinHigraph 3 := ⟨![[], [0], [1]], fun _ _ => 0, []⟩
  let H' : FinHigraph 3 := ⟨![[], [0], [0]], fun _ _ => 0, []⟩
  have hc : H.acyclicCheck = true ∧ H'.acyclicCheck = true := by decide
  have hd : H.disjointSource = true ∧ H'.disjointSource = true := by decide
  have atom : ∀ x : Fin 3, (H.sub x = [] ↔ x = 0) ∧ (H'.sub x = [] ↔ x = 0) := by decide
  have part : ∀ x : Fin 3, H.partitioned x = false ∧ H'.partitioned x = false := by decide
  have s : ∀ x : Fin 3, H.SubStar x 0 ∧ H'.SubStar x 0 := by
    intro x
    rw [H.subStar_iff_mem_desc hc.1, H'.subStar_iff_mem_desc hc.2]
    revert x; decide
  -- every bearer at an atomic blob is at blob 0, which every blob contains
  have con (G : FinHigraph 3) (h0 : ∀ x, G.sub x = [] ↔ x = 0) (hs : ∀ x, G.SubStar x 0) (μ : Fin 3 → List ℕ) (x b) :
      ConstituentOf G μ x b ↔ b ∈ μ 0 :=
    ⟨fun ⟨a, _, ha, hb⟩ => (h0 a).1 ha ▸ hb, fun hb => ⟨0, hs x, (h0 0).2 rfl, hb⟩⟩
  have mem (G : FinHigraph 3) (h0 : ∀ x, G.sub x = [] ↔ x = 0) (hs : ∀ x, G.SubStar x 0)
      (hp : ∀ x, G.partitioned x = false) (μ : Fin 3 → List ℕ) (x b) : OrdMeans G μ x (.atom b) ↔ b ∈ μ 0 :=
    (means_atom_iff_constituent_of_unpartitioned G μ fun y _ => hp y).trans (con G h0 hs μ x b)
  have reach (G : FinHigraph 3) (h0 : ∀ x, G.sub x = [] ↔ x = 0) (hs : ∀ x, G.SubStar x 0) (μ : Fin 3 → List ℕ)
      (Y : Fin 3) (ℓ b : ℕ) : (∃ y a : Fin 3, G.sub y = [] ∧ b ∈ μ y ∧ G.SubStar a y ∧ ∃ k ≤ ℓ, G.Walk k a Y) ↔
        b ∈ μ 0 :=
    ⟨fun ⟨y, _, hy, hb, _⟩ => (h0 y).1 hy ▸ hb, fun hb => ⟨0, Y, (h0 0).2 rfl, hb, hs Y, 0, Nat.zero_le _, .nil _⟩⟩
  have a1 := fun x => (atom x).1
  have a2 := fun x => (atom x).2
  have s1 := fun x => (s x).1
  have s2 := fun x => (s x).2
  refine ⟨H, H', ?_, ?_, fun μ => ?_, by decide, fun μ k b => ?_, ?_, ?_⟩
  · rw [H.subStar_iff_mem_desc hc.1]; decide
  · rw [H'.subStar_iff_mem_desc hc.2]; decide
  · rw [Org.wellFormed_eq_pairs, Org.wellFormed_eq_pairs]
    have e : ∀ x, (H.sub x).isEmpty = (H'.sub x).isEmpty := by decide
    simp only [hc, hd, Org.atomicPairs, e]
  · cases k with
    | constituent X => exact exists_congr fun h => (con H a1 s1 μ _ b).trans (con H' a2 s2 μ _ b).symm
    | member X =>
      exact exists_congr fun h =>
        (mem H a1 s1 (fun x => (part x).1) μ _ b).trans (mem H' a2 s2 (fun x => (part x).2) μ _ b).symm
    | inComponent X c =>
      exact exists_congr fun h => iff_of_false (fun h' => Bool.false_ne_true ((part _).1.symm.trans h'.1))
        fun h' => Bool.false_ne_true ((part _).2.symm.trans h'.1)
    | reaches Y ℓ => exact exists_congr fun h => (reach H a1 s1 μ _ ℓ b).trans (reach H' a2 s2 μ _ ℓ b).symm
  · exact constituent_mem_profile_cut (X := 2).2 ⟨by decide, .single (by decide)⟩
  · intro h
    rcases Relation.ReflTransGen.cases_head (constituent_mem_profile_cut (X := 2).1 h).2 with e | ⟨c, hc', -⟩
    · exact absurd e (by decide)
    · revert hc' c; decide

theorem increasing_cuts_show_containment (h : H.acyclicCheck = true) :
    ∃ F : ℕ → Finset (Fin n), Monotone F ∧ ∀ Y, ∃ d, Y ∉ F d ∧
      ∀ X : Fin n, .constituent X ∈ profile (cut H (F d)) Y ↔ H.SubStar X Y := by
  let r : Fin n → ℕ := H.rankF n
  have hr : ∀ x y, y ∈ H.sub x → r y < r x := H.rankOK_of_check h
  have down {X Y : Fin n} (hs : H.SubStar X Y) : r Y ≤ r X := by
    induction hs with
    | refl => exact le_rfl
    | tail _ hs ih => exact (hr _ _ hs).le.trans ih
  refine ⟨fun d => Finset.univ.filter fun x => r x < d, fun d e hde x hx => ?_, fun Y => ⟨r Y, by simp, fun X => ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans_le hde
  rw [constituent_mem_profile_cut]
  refine ⟨fun hX => Relation.ReflTransGen.mono (fun a b hab => hab.1) _ _ hX.2, fun hs =>
    ⟨.inr fun z hz => by simpa using hr Y z hz, ?_⟩⟩
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hac hcY ih => exact .head ⟨hac, by simpa using (down hcY).trans (hr _ _ hac).le, by simpa using down hcY⟩ ih

end Cascade.Organization.Occupancy.AtomicProfiles
