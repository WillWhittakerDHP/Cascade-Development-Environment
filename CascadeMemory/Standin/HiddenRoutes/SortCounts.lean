import CascadeMemory.Standin.HiddenRoutes.ShortestWalks

/-!
# When the least cap counts sorts

Let `σ` give each slot a sort, and count only the hidden slots that are not forced.  The questions are those with a
route in the upper graph, for which the least cap is defined.  For one question the least cap is the forced hidden
count plus the least number of sorts met by a route exactly when for every route there is a route, possibly the same
one, with at most as many such slots as the first meets sorts (`isLeast_sorts_iff`); then, if the ends are forced, the
least cap is at most the forced count plus the smaller of `ℓ - 1` and the number of sorts (`leastCap_le_sorts`).  A map
to representatives that fixes every slot not so counted and preserves the ends and the edges of the upper graph is
enough (`exists_route_le_sorts`, its fibres being the sorts).  For all bounded questions at once, whatever slots they
name, the least caps count sorts exactly when no walk of the upper graph joins two distinct such slots of one sort
(`forall_isLeast_sorts_iff`).  Without a condition the count fails: on the chain `Examples.ChainGeneral.p 3`, with one
sort for its two hidden slots, it gives 1 and the least cap is 2 (`Examples.ChainGeneral.leastCap_eq`).
-/

set_option autoImplicit false

namespace Cascade.Standin.HiddenRoutes.ExactCap

open Cascade.Standin Prep Limits

variable {n ℓ : ℕ} {S T : List (Fin n)} {α : Type*} [DecidableEq α]

/-- The number of sorts met by the hidden slots of `V` that are not forced. -/
def sortCount (p : Standin n) (hidden : Finset (Fin n)) (σ : Fin n → α) (V : List (Fin n)) : ℕ :=
  ((V.toFinset ∩ (hidden \ p.minSlots.toFinset)).image σ).card

variable (p : Standin n) (hidden : Finset (Fin n)) (σ : Fin n → α)

theorem isLeast_sorts_iff (h : ULinkQ n ℓ S T p.hiN) :
    IsLeast ((fun V => hiddenCount hidden p.minSlots + sortCount p hidden σ V) '' {V | RouteSlots n ℓ S T p.hiN V})
        (leastCap p hidden ℓ S T h) ↔
      ∀ V, RouteSlots n ℓ S T p.hiN V → ∃ V', RouteSlots n ℓ S T p.hiN V' ∧
        hiddenCount (hidden \ p.minSlots.toFinset) V' ≤ sortCount p hidden σ V := by
  obtain ⟨⟨V₀, h₀, hm⟩, hlb⟩ := isLeast_leastCap p hidden h
  simp only [hiddenCount_append] at hm hlb
  constructor
  · intro hs V hV
    have := hs.2 ⟨V, hV, rfl⟩
    exact ⟨V₀, h₀, by dsimp only at this; omega⟩
  · intro hs
    have hl : ∀ V, RouteSlots n ℓ S T p.hiN V →
        leastCap p hidden ℓ S T h ≤ hiddenCount hidden p.minSlots + sortCount p hidden σ V := fun V hV => by
      obtain ⟨V', hV', hle⟩ := hs V hV
      exact (hlb ⟨V', hV', rfl⟩).trans (Nat.add_le_add_left hle _)
    refine ⟨⟨V₀, h₀, le_antisymm ?_ (hl V₀ h₀)⟩, by rintro _ ⟨V, hV, rfl⟩; exact hl V hV⟩
    rw [← hm]
    exact Nat.add_le_add_left Finset.card_image_le _

theorem leastCap_le_sorts (h : ULinkQ n ℓ S T p.hiN) (hS : S ⊆ p.minSlots) (hT : T ⊆ p.minSlots)
    (hs : ∀ V, RouteSlots n ℓ S T p.hiN V → ∃ V', RouteSlots n ℓ S T p.hiN V' ∧
      hiddenCount (hidden \ p.minSlots.toFinset) V' ≤ sortCount p hidden σ V) :
    leastCap p hidden ℓ S T h ≤
      hiddenCount hidden p.minSlots + min (ℓ - 1) ((hidden \ p.minSlots.toFinset).image σ).card := by
  obtain ⟨V, hV⟩ := ulinkQ_iff_routeSlots.1 h
  refine (((isLeast_sorts_iff p hidden σ h).2 hs).2 ⟨V, hV, rfl⟩).trans (Nat.add_le_add_left (le_min ?_ ?_) _)
  · obtain ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩ := hV
    refine Finset.card_image_le.trans ((Finset.card_le_card (t := vs.dropLast.toFinset) fun u hu => ?_).trans
      ((List.toFinset_card_le _).trans (by simp; omega)))
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, Finset.mem_sdiff] at hu ⊢
    obtain ⟨rfl | hu, -, hn⟩ := hu
    · exact (hn (hS ha)).elim
    · exact (w.mem_dropLast u hu).resolve_right fun e => hn (hT (e ▸ hz))
  · exact Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right)

theorem exists_route_le_sorts (ρ : Fin n → Fin n) (hρ : ∀ u ∉ hidden \ p.minSlots.toFinset, ρ u = u)
    (hS : ∀ a ∈ S, ρ a ∈ S) (hT : ∀ z ∈ T, ρ z ∈ T)
    (hE : ∀ e ∈ p.hiN, ∀ u v : Fin n, e.src = u.val → e.dst = v.val →
      ∃ e' ∈ p.hiN, e'.src = (ρ u).val ∧ e'.dst = (ρ v).val)
    (V : List (Fin n)) (hV : RouteSlots n ℓ S T p.hiN V) :
    ∃ V', RouteSlots n ℓ S T p.hiN V' ∧
      hiddenCount (hidden \ p.minSlots.toFinset) V' ≤ sortCount p hidden ρ V := by
  obtain ⟨a, ha, z, hz, vs, rfl, h1, h2, w⟩ := hV
  have w' : VWalk n p.hiN (ρ a) (vs.map ρ) (ρ z) := by
    clear ha hz h1 h2
    induction w with
    | nil a => exact .nil _
    | cons e he hs hd _ ih =>
      obtain ⟨e', he', hs', hd'⟩ := hE e he _ _ hs hd
      exact .cons e' he' hs' hd' ih
  refine ⟨_, ⟨ρ a, hS a ha, ρ z, hT z hz, _, rfl, by simpa, by simpa, w'⟩, Finset.card_le_card fun u hu => ?_⟩
  rw [← List.map_cons, Finset.mem_inter, List.mem_toFinset, List.mem_map] at hu
  obtain ⟨⟨v, hv, rfl⟩, hu⟩ := hu
  refine Finset.mem_image_of_mem ρ (Finset.mem_inter.2 ⟨List.mem_toFinset.2 hv, ?_⟩)
  by_contra hn
  exact hn (hρ v hn ▸ hu)

theorem forall_isLeast_sorts_iff :
    (∀ (ℓ : ℕ) (S T : List (Fin n)) (h : ULinkQ n ℓ S T p.hiN),
      IsLeast ((fun V => hiddenCount hidden p.minSlots + sortCount p hidden σ V) '' {V | RouteSlots n ℓ S T p.hiN V})
        (leastCap p hidden ℓ S T h)) ↔
      ∀ u ∈ hidden \ p.minSlots.toFinset, ∀ v ∈ hidden \ p.minSlots.toFinset, u ≠ v → σ u = σ v →
        ∀ vs, ¬ VWalk n p.hiN u vs v := by
  constructor
  · intro H u hu v hv huv hσ vs w
    have hr : RouteSlots n vs.length [u] [v] p.hiN (u :: vs) :=
      ⟨u, by simp, v, by simp, vs, rfl, by cases w <;> simp at huv ⊢, le_rfl, w⟩
    obtain ⟨⟨V, hV, hm⟩, hlb⟩ := H _ _ _ (ulinkQ_iff_routeSlots.2 ⟨_, hr⟩)
    obtain ⟨V', hV', hle⟩ := (isLeast_sorts_iff p hidden σ _).1 (H _ _ _ (ulinkQ_iff_routeSlots.2 ⟨_, hr⟩)) V hV
    have hle' : sortCount p hidden σ V ≤ sortCount p hidden σ V' := by
      have := hlb ⟨V', hV', rfl⟩; dsimp only at this hm; omega
    obtain ⟨a, ha, z, hz, ws, rfl, h1, -, w'⟩ := hV'
    obtain rfl := List.mem_singleton.1 ha
    obtain rfl := List.mem_singleton.1 hz
    have hz' : z ∈ ws := List.mem_of_getLast? (w'.getLast? (List.ne_nil_of_length_pos h1))
    refine huv (Finset.card_image_iff.1 (le_antisymm Finset.card_image_le (hle.trans hle')) ?_ ?_ hσ)
    · simpa using hu
    · simpa [hz'] using hv
  · intro H ℓ S T h
    refine (isLeast_sorts_iff p hidden σ h).2 fun V hV => ⟨V, hV, (Finset.card_image_of_injOn ?_).ge⟩
    obtain ⟨a, -, z, -, vs, rfl, -, -, w⟩ := hV
    have key : (a :: vs).Pairwise fun x y => ∃ ws, VWalk n p.hiN x ws y := by
      clear h
      induction w with
      | nil a => simp
      | @cons a m z vs e he hs hd w ih =>
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, .cons e he hs hd (.nil _)⟩
        · obtain ⟨ws, w⟩ := (List.pairwise_cons.1 ih).1 x hx
          exact ⟨_, .cons e he hs hd w⟩
    intro x hx y hy hxy
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, List.mem_toFinset] at hx hy
    by_contra hne
    let J := fun x y => (∃ ws, VWalk n p.hiN x ws y) ∨ ∃ ws, VWalk n p.hiN y ws x
    have : Std.Symm J := ⟨fun _ _ => Or.symm⟩
    rcases (key.imp Or.inl : List.Pairwise J _).forall hx.1 hy.1 hne with ⟨ws, w⟩ | ⟨ws, w⟩
    exacts [H x hx.2 y hy.2 hne hxy ws w, H y hy.2 x hx.2 (Ne.symm hne) hxy.symm ws w]

end Cascade.Standin.HiddenRoutes.ExactCap
