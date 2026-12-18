import COMMISSIONS.«B1-A02».SeparatorBridge

/-!
# B1-A02 critic-1 probes on `B1A02.SeparatorBridge`

1. `iface_not_amalg`: the interface-value conclusion of `iface_of_join` does not give amalgamation
   (the abstract converse fails).
2. `amalg_empty`: amalgamation (hence `FieldEq` for all evidences, by `fieldEq_iff_amalg`) holds
   vacuously on the empty family even when two side families share an interface value, so
   `Amalg`/`FieldEq` alone cannot supply the separator's gluing direction; that needs the
   side-family identification in `Tree.cut_image`.
3. `iface_of_join_general`: the same conclusion for an arbitrary compatibility `K` (covers edges).
(The dependency audit is in `Deps.lean`.)
-/

open Cascade.Assembly

namespace B1A02.Critic1

/-- Family `{(false,false), (true,true)}` read by `Prod.fst`/`Prod.snd`, one-point interface. -/
def Sdiag : PreSurgery {p : Bool × Bool | p.1 = p.2} Bool Bool Unit :=
  ⟨Prod.fst, Prod.snd, fun _ => (), fun _ => (), fun _ _ => rfl⟩

/-- Converse fails: the interface values realized are exactly those realized on both sides, yet the
family does not amalgamate. -/
theorem iface_not_amalg :
    (∀ v : Unit, v ∈ (fun m => Sdiag.ι (Sdiag.ins m)) '' {p : Bool × Bool | p.1 = p.2} ↔
        v ∈ Sdiag.ι '' (Sdiag.ins '' {p : Bool × Bool | p.1 = p.2}) ∧
        v ∈ Sdiag.κ '' (Sdiag.out '' {p : Bool × Bool | p.1 = p.2})) ∧
      ¬ Amalg Sdiag := by
  refine ⟨fun v => ⟨fun _ => ⟨⟨false, ⟨(false, false), rfl, rfl⟩, rfl⟩,
      ⟨false, ⟨(false, false), rfl, rfl⟩, rfl⟩⟩, fun _ => ⟨(false, false), rfl, rfl⟩⟩, ?_⟩
  intro h
  obtain ⟨m, hm, h1, h2⟩ := (amalg_iff _).1 h (false, false) rfl (true, true) rfl rfl
  simp only [Sdiag] at h1 h2
  have : m.1 = m.2 := hm
  rw [h1, h2] at this
  exact Bool.false_ne_true this

/-- `Amalg` holds on the empty family while side families `{0}`, `{0}` share interface value `0`
that the family does not realize. -/
theorem amalg_empty :
    let S : PreSurgery (∅ : Set Unit) ℕ ℕ ℕ := ⟨fun _ => 0, fun _ => 0, id, id, fun _ h => h.elim⟩
    Amalg S ∧ (0 ∈ S.ι '' ({0} : Set ℕ) ∧ 0 ∈ S.κ '' ({0} : Set ℕ)) ∧
      0 ∉ (fun m => S.ι (S.ins m)) '' (∅ : Set Unit) := by
  intro S
  exact ⟨(amalg_iff _).2 fun _ h => h.elim, ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩, fun ⟨_, h, _⟩ => h.elim⟩

/-- `iface_of_join` for an arbitrary compatibility. -/
theorem iface_of_join_general {M X Y I : Type} {Γ : Set M} (ins : M → X) (out : M → Y)
    (ι : X → I) (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop)
    (h : (fun m => (ins m, out m)) '' Γ = join Γ₁ Γ₂ K) (v : I) :
    v ∈ (fun m => ι (ins m)) '' Γ ↔ ∃ x ∈ Γ₁, ∃ y ∈ Γ₂, K x y ∧ ι x = v := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hj : (ins m, out m) ∈ join Γ₁ Γ₂ K := h ▸ ⟨m, hm, rfl⟩
    exact ⟨ins m, hj.1, out m, hj.2.1, hj.2.2, rfl⟩
  · rintro ⟨x, hx, y, hy, hk, rfl⟩
    have hj : (x, y) ∈ join Γ₁ Γ₂ K := ⟨hx, hy, hk⟩
    rw [← h] at hj
    obtain ⟨m, hm, he⟩ := hj
    exact ⟨m, hm, by simp only [Prod.mk.injEq] at he; simp [he.1]⟩

end B1A02.Critic1
