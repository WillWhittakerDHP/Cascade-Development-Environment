import CascadeMemory.DutyAssignment.Services.SelectionRealization

/-!
# A law, a further bearer, or one coordinate for two

Demanding nothing is adequate iff the admitted histories already give the service and show every owed circumstance
(`adequate_idle_iff`).  A law that reads one window can be replaced by a further part that has this window and the law
as its duty (`adequate_bearer_iff`).  With a further part that reads every coordinate, some duties are adequate iff each
owed circumstance is shown by an admitted history that gives the service (`exists_adequate_whole_iff`).  A law that
identifies coordinates can be replaced by merging them along a map `π` that sends each coordinate to the one that
replaces it (`adequate_merge`).

Two pumps, exactly one of which must deliver: with either value of the shared bit fixed, `leader` is adequate
(`Examples.SharedChoice.adequate_leader_at`).  If B reads a further coordinate, `none`, in place of A's delivery, the
fallback is not sound, and it is sound under the law that the two agree (`Examples.Pumps.fallback_proxy`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection

open Form.Splits.LocalHull Division

section General

variable {ι J Cir : Type} {X : ι → Type} {u : J → Set ι} {Γ W : Set (∀ i, X i)} {circ : (∀ i, X i) → Cir}
  {Owed : Set Cir}

theorem adequate_idle_iff : Adequate u Γ W circ Owed (fun _ => Set.univ) ↔ Γ ⊆ W ∧ Owed ⊆ circ '' Γ := by
  simp [Adequate, WindowLocal, ReadsOnly, Sound, Covering, Set.subset_def]

theorem adequate_bearer_iff {w : Set ι} {L : Set (∀ i, X i)} (hL : ReadsOnly w (· ∈ L)) (D : J → Set (∀ i, X i)) :
    Adequate (fun o : Option J => o.elim w u) Γ W circ Owed (fun o => o.elim L D) ↔
      Adequate u (Γ ∩ L) W circ Owed D := by
  have hi : Γ ∩ ⋂ o : Option J, o.elim L D = Γ ∩ L ∩ ⋂ j, D j := by
    ext x; simp [Option.forall, and_assoc]
  rw [Adequate, Adequate, Sound, Sound, Covering, Covering, hi]
  exact and_congr_left' ⟨fun h j => h (some j), fun h => Option.rec hL h⟩

theorem exists_adequate_whole_iff :
    (∃ D, Adequate (fun o : Option J => o.elim Set.univ u) Γ W circ Owed D) ↔ Owed ⊆ circ '' (Γ ∩ W) := by
  constructor
  · rintro ⟨D, -, hs, hc⟩ c h
    obtain ⟨x, hx, rfl⟩ := hc c h
    exact ⟨x, ⟨hx.1, hs hx⟩, rfl⟩
  · intro h
    refine ⟨_, (adequate_bearer_iff (w := Set.univ) (L := W) ?_ fun _ => Set.univ).2
      (adequate_idle_iff.2 ⟨Set.inter_subset_right, h⟩)⟩
    intro x y hxy
    rw [show x = y from funext fun i => hxy i trivial]

theorem adequate_merge {κ : Type} {Y : κ → Type} (π : ι → κ) {u : J → Set ι} {Γ W : Set (∀ i, Y (π i))}
    {circ : (∀ i, Y (π i)) → Cir} {D : J → Set (∀ i, Y (π i))}
    (hD : Adequate u (Γ ∩ Set.range fun (y : ∀ k, Y k) i => y (π i)) W circ Owed D) :
    Adequate (fun j => π '' u j) {y : ∀ k, Y k | (fun i => y (π i)) ∈ Γ} {y | (fun i => y (π i)) ∈ W}
      (fun y => circ fun i => y (π i)) Owed (fun j => {y | (fun i => y (π i)) ∈ D j}) := by
  refine ⟨fun j x y h => hD.1 j _ _ fun i hi => h _ ⟨i, hi, rfl⟩, fun y hy => hD.2.1 ⟨⟨hy.1, y, rfl⟩, ?_⟩,
    fun c hc => ?_⟩
  · exact Set.mem_iInter.2 fun j => Set.mem_iInter.1 hy.2 j
  · obtain ⟨_, ⟨⟨hx, y, rfl⟩, hxD⟩, rfl⟩ := hD.2.2 c hc
    exact ⟨y, ⟨hx, Set.mem_iInter.2 fun j => Set.mem_iInter.1 hxD j⟩, rfl⟩

end General

theorem Examples.SharedChoice.adequate_leader_at (k : Bool) :
    Adequate win (ΓLaw ∩ {x | x .kA = k}) Exactly circ TwoPumps.Owed leader := by
  refine ⟨windowLocal_leader, fun x hx => sound_leader ⟨hx.1.1, hx.2⟩, ?_⟩
  rintro ⟨a, b⟩ hc
  refine ⟨mk a b (a && (!b || k)) (b && (!a || !k)) k k, ⟨⟨⟨?_, rfl⟩, rfl⟩, Set.mem_iInter.2 ?_⟩, rfl⟩
  · exact ⟨hc, by simp +contextual, by simp +contextual⟩
  · rintro (_ | _) <;> simp [leader]

theorem Examples.Pumps.fallback_proxy :
    let D : TwoPumps.Pump → Set (Option TwoPumps.Coord → Bool)
      | .A => {x | (fun i => x (some i)) ∈ fallback .A}
      | .B => {x | x (some .dB) = (x (some .rB) && !x none)}
    let Γ : Set (Option TwoPumps.Coord → Bool) := {x | (fun i => x (some i)) ∈ TwoPumps.Γ}
    let W : Set (Option TwoPumps.Coord → Bool) := {x | (fun i => x (some i)) ∈ TwoPumps.Exactly}
    ¬ Sound Γ W D ∧ Sound (Γ ∩ {x | x none = x (some .dA)}) W D := by
  intro D Γ W
  constructor
  · intro h
    have : (fun o => o.elim true (TwoPumps.mk true true false false)) ∈ W :=
      h ⟨by simp [Γ, TwoPumps.Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [D, fallback]⟩
    simp [W, TwoPumps.Exactly] at this
  · rintro x ⟨⟨hΓ, hp⟩, hD⟩
    have hx : ∀ j, (fun i => x (some i)) ∈ fallback j := fun j => ?_
    · exact adequate_fallback.2.1 ⟨hΓ, Set.mem_iInter.2 hx⟩
    have := Set.mem_iInter.1 hD j
    cases j
    · exact this
    · simpa [D, fallback, show x none = x (some .dA) from hp] using this

end Cascade.DutyAssignment.Services.Selection
