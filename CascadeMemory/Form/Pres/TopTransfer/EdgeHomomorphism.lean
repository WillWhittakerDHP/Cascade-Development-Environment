import Form.Pres
import CascadeMemory.Form.Pres.TopTransfer.EdgeConditions

/-!
# The top transfer as a homomorphism on the endpoints of connections

* Routes from `S` to `T` transfer, also between two presentations, along any map that sends connections to connections
  and preserves `den` of the names in `S` and `T` at the endpoints of connections (`ans_of_edgeHom`).  No condition on
  leaves is needed.
* `EdgeOK` says that owners of endpoints are holders and connections are licensed.  It holds iff `toTop` is such a map
  into the top (`edgeOK_iff`), so routes transfer to the top (`ans_top_of_edgeOK`).  Completions satisfy it
  (`edgeOK_of_completes`).
* `EdgeOK` is not necessary for the transfer.  In `Examples.HomomorphismNotToTop` an endpoint is owned by a closed
  whole, and every route transfers along a map other than `toTop`.
* Nor is any such map into the top.  In `Examples.VacuousTransfer` a connection is unlicensed, no such map exists, and
  every route transfers because there are none.

The structures of `EdgeConditions.Witnesses` have well-declared presentations.  `Unlicensed` keeps the condition on
owners (`Witnesses.Unlicensed.edgeOK_own`).  `NonHolderOwner` fails it while keeping the point clause of ownership
(`Witnesses.NonHolderOwner.own_point`), and `OffLeafEdge` fails it too.
-/

namespace Cascade.Form.Pres.TopTransfer.EdgeHomomorphism
open _root_.Form

theorem ans_of_edgeHom {P P' : Pres} {G H : Comp} (f : Nat → Nat)
    (hE : ∀ e ∈ G.E, (f e.1, f e.2) ∈ H.E) {S T : List Nat} {ℓ : Nat}
    (hd : ∀ x ∈ S ++ T, ∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], P.den G x a → P'.den H x (f a))
    (h : P.Ans G S T ℓ) : P'.Ans H S T ℓ := by
  let L := G.E.flatMap (fun e => [e.1, e.2])
  have hL : ∀ e ∈ G.E, e.1 ∈ L ∧ e.2 ∈ L := fun e he =>
    ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩
  have hd' : ∀ x ∈ S ++ T, ∀ a ∈ L, P.den G x a → P'.den H x (f a) := by
    intro x hx a ha hxa
    obtain ⟨e, he, hae⟩ := List.mem_flatMap.1 ha
    exact hd x hx e he a hae hxa
  unfold Pres.Ans at h ⊢
  rw [RouteP.restrict hL] at h
  refine RouteP.map f hE ?_ ?_ h
  · rintro a ⟨⟨x, hx, hdx⟩, ha⟩; exact ⟨x, hx, hd' x (List.mem_append_left _ hx) a ha hdx⟩
  · rintro c ⟨⟨y, hy, hdy⟩, hc⟩; exact ⟨y, hy, hd' y (List.mem_append_right _ hy) c hc hdy⟩

/-- Endpoints of connections are unowned or owned by holders. -/
def EdgeOwn (P : Pres) (G : Comp) : Prop :=
  ∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ o, G.owner a = some o → P.isHolder o = true

/-- Connections are licensed between the owners of their endpoints. -/
def EdgeLic (P : Pres) (G : Comp) : Prop :=
  ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true

/-- Owners of endpoints are holders, and connections are licensed. -/
def EdgeOK (P : Pres) (G : Comp) : Prop := EdgeOwn P G ∧ EdgeLic P G

theorem toTop_spec' (P : Pres) {G : Comp} {a : Nat}
    (h : ∀ o, G.owner a = some o → P.isHolder o = true) :
    P.toTop G a ∈ P.topLeaves ∧ P.topOwner (P.toTop G a) = G.owner a := by
  unfold Pres.toTop
  cases ho : G.owner a with
  | none =>
    simp only [Pres.topLeaves, List.mem_append, List.mem_singleton, or_true, true_and,
      Pres.topOwner]
    simp [P.hub_not_holder]
  | some o =>
    have hm : o ∈ P.holders := (P.mem_holders).2 (h o ho)
    exact ⟨List.mem_append_left _ hm, by simp [Pres.topOwner, hm]⟩

theorem holder_of_den_top (P : Pres) {G : Comp} {a o : Nat} (ho : G.owner a = some o)
    (hd : P.den P.top o (P.toTop G a)) : P.isHolder o = «true» := by
  have h1 : P.toTop G a = o := by simp [Pres.toTop, ho]
  rw [h1, P.den_top] at hd
  exact (P.mem_holders).1 hd.1

theorem edgeOK_iff (P : Pres) (G : Comp) :
    EdgeOK P G ↔
      (∀ e ∈ G.E, (P.toTop G e.1, P.toTop G e.2) ∈ P.topE) ∧
      (∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ x, P.den G x a → P.den P.top x (P.toTop G a)) := by
  constructor
  · rintro ⟨hown, hlic⟩
    refine ⟨fun e he => ?_, fun e he a ha x hx => ?_⟩
    · obtain ⟨l1, o1⟩ := toTop_spec' P (hown e he e.1 (by simp))
      obtain ⟨l2, o2⟩ := toTop_spec' P (hown e he e.2 (by simp))
      exact (P.mem_topE).2 ⟨l1, l2, by rw [o1, o2]; exact hlic e he⟩
    · obtain ⟨o, ho, hxo⟩ := hx
      refine ⟨o, ?_, hxo⟩
      have h1 : P.toTop G a = o := by simp [Pres.toTop, ho]
      have h2 := (toTop_spec' P (hown e he a ha)).2
      rw [h1] at h2 ⊢; exact h2.trans ho
  · rintro ⟨hE, hd⟩
    have hown : ∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ o, G.owner a = some o → P.isHolder o = «true» :=
      fun e he a ha o ho => holder_of_den_top P ho (hd e he a ha o ⟨o, ho, P.self_mem_ups o⟩)
    refine ⟨hown, fun e he => ?_⟩
    have h := ((P.mem_topE).1 (hE e he)).2.2
    rwa [(toTop_spec' P (hown e he e.1 (by simp))).2,
      (toTop_spec' P (hown e he e.2 (by simp))).2] at h

theorem ans_top_of_edgeOK (P : Pres) {G : Comp}
    (hown : ∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ o, G.owner a = some o → P.isHolder o = true)
    (hlic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true)
    {S T : List Nat} {ℓ : Nat} (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ := by
  obtain ⟨hE, hd⟩ := (edgeOK_iff P G).1 ⟨hown, hlic⟩
  exact ans_of_edgeHom (P.toTop G) hE (fun x _ e he a ha => hd e he a ha x) h

theorem edgeOK_of_completes (P : Pres) {G : Comp} (hG : P.Completes G) : EdgeOK P G :=
  ⟨fun e he a ha o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (hG.own _ (hG.edges e he).1 o ho).1
    · exact (hG.own _ (hG.edges e he).2 o ho).1, hG.lic⟩

/-! ## The structures of `EdgeConditions.Witnesses` -/

namespace Witnesses.Unlicensed
open EdgeConditions.Witnesses.Unlicensed (P G)
theorem wd : P.wellDeclared = true ∧ P.presOK = true ∧ P.knownOK = «true» := by decide
theorem edgeOK_own : EdgeOwn P EdgeConditions.Witnesses.Unlicensed.G := by
  intro e he a _ o ho
  simp only [EdgeConditions.Witnesses.Unlicensed.G, List.mem_singleton] at he; subst he
  simp only [EdgeConditions.Witnesses.Unlicensed.G, Option.some.injEq] at ho; subst ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at *
  rename_i ha; rcases ha with rfl | rfl <;> decide
end Witnesses.Unlicensed

namespace Witnesses.NonHolderOwner
open EdgeConditions.Witnesses.NonHolderOwner (P G)
theorem wd : P.wellDeclared = true ∧ P.presOK = true ∧ P.knownOK = «true» := by decide
theorem own_point : ∀ a ∈ EdgeConditions.Witnesses.NonHolderOwner.G.leaves, ∀ o,
    EdgeConditions.Witnesses.NonHolderOwner.G.owner a = some o → P.isPoint o = true → a = o := by
  intro a _ o ho _
  simpa [EdgeConditions.Witnesses.NonHolderOwner.G] using ho
theorem not_own_holder : ¬ ∀ a ∈ EdgeConditions.Witnesses.NonHolderOwner.G.leaves, ∀ o,
    EdgeConditions.Witnesses.NonHolderOwner.G.owner a = some o → P.isHolder o = «true» :=
  fun h => absurd (h 1 (by simp [EdgeConditions.Witnesses.NonHolderOwner.G]) 1 rfl) (by decide)
theorem not_edgeOK_own : ¬ EdgeOwn P EdgeConditions.Witnesses.NonHolderOwner.G :=
  fun h => absurd (h (1, 1) (by simp [EdgeConditions.Witnesses.NonHolderOwner.G]) 1 (by simp) 1 rfl) (by decide)
end Witnesses.NonHolderOwner

namespace Witnesses.OffLeafEdge
open EdgeConditions.Witnesses.NonHolderOwner (P)
open EdgeConditions.Witnesses.OffLeafEdge (G)
theorem not_edgeOK_own : ¬ EdgeOwn P EdgeConditions.Witnesses.OffLeafEdge.G :=
  fun h => absurd (h (1, 1) (by simp [EdgeConditions.Witnesses.OffLeafEdge.G]) 1 (by simp) 1 rfl) (by decide)
end Witnesses.OffLeafEdge

/-! ## EdgeOK is not necessary for the transfer -/

/- A closed whole 1 with points 2 and 3 as parts and no closed boundary, and a loop on a leaf owned by the whole.  The
owner is not a holder, yet every route transfers, along the constant map to 2 and not along `toTop`. -/
namespace Examples.HomomorphismNotToTop
open EdgeConditions.Witnesses.NonHolderOwner (G)
/-- Closed whole 1 with point parts 2 and 3; nothing closed or excluded. -/
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [], [], [], [], []⟩
theorem wd : P.wellDeclared = true ∧ P.presOK = true ∧ P.knownOK = «true» := by decide
theorem lic : ∀ e ∈ EdgeConditions.Witnesses.NonHolderOwner.G.E,
    P.lic (EdgeConditions.Witnesses.NonHolderOwner.G.owner e.1)
      (EdgeConditions.Witnesses.NonHolderOwner.G.owner e.2) = «true» := by decide
theorem not_edgeOK : ¬ EdgeOK P EdgeConditions.Witnesses.NonHolderOwner.G :=
  fun h => absurd (h.1 (1, 1) (by simp [EdgeConditions.Witnesses.NonHolderOwner.G]) 1 (by simp) 1 rfl) (by decide)
theorem transfer (S T : List Nat) (ℓ : Nat) (h : P.Ans EdgeConditions.Witnesses.NonHolderOwner.G S T ℓ) :
    P.Ans P.top S T ℓ := by
  refine ans_of_edgeHom (fun _ => 2) ?_ ?_ h
  · intro e he; simp only [EdgeConditions.Witnesses.NonHolderOwner.G, List.mem_singleton] at he; subst he; decide
  · intro x _ e he a ha hx
    simp only [EdgeConditions.Witnesses.NonHolderOwner.G, List.mem_singleton] at he; subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha; subst ha
    obtain ⟨o, ho, hxo⟩ := hx
    simp only [EdgeConditions.Witnesses.NonHolderOwner.G, Option.some.injEq] at ho; subst ho
    have hsub : ∀ y ∈ P.ups 1, y ∈ P.ups 2 := by decide
    exact (P.den_top).2 ⟨by decide, hsub x hxo⟩
theorem ans : P.Ans EdgeConditions.Witnesses.NonHolderOwner.G [1] [1] 1 :=
  ⟨1, 1, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩,
    le_rfl, le_rfl, .cons (by simp [EdgeConditions.Witnesses.NonHolderOwner.G]) (.nil 1)⟩
end Examples.HomomorphismNotToTop

/- A closed point 1 with its loop excluded, and an unowned leaf 5 connected into 1 across its closed boundary.  Every
field of a completion holds except licensing. -/
namespace Examples.VacuousTransfer
def P : Pres := ⟨[1], [], [], [1], [], [], [], [(1, 1)]⟩
def G : Comp := ⟨[1, 5], fun n => if n = 1 then some 1 else none, [(5, 1)]⟩
theorem wd : P.wellDeclared = true ∧ P.presOK = true ∧ P.knownOK = «true» := by decide
theorem edges : ∀ e ∈ VacuousTransfer.G.E,
    e.1 ∈ VacuousTransfer.G.leaves ∧ e.2 ∈ VacuousTransfer.G.leaves := by decide
theorem own : ∀ a ∈ VacuousTransfer.G.leaves, ∀ o, VacuousTransfer.G.owner a = some o →
    P.isHolder o = true ∧ (P.isPoint o = true → a = o) := by
  intro a ha o ho
  simp only [VacuousTransfer.G, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · simp [VacuousTransfer.G] at ho; subst ho; decide
  · simp [VacuousTransfer.G] at ho
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ VacuousTransfer.G.leaves, P.den VacuousTransfer.G x a := by
  intro x hx _
  simp only [P, List.mem_singleton] at hx; subst hx
  exact ⟨1, by simp [VacuousTransfer.G], 1, by simp [VacuousTransfer.G], P.self_mem_ups 1⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ VacuousTransfer.G.E,
    P.den VacuousTransfer.G e.1 f.1 ∧ P.den VacuousTransfer.G e.2 f.2 := by simp [P]
theorem not_lic : ¬ ∀ e ∈ VacuousTransfer.G.E,
    P.lic (VacuousTransfer.G.owner e.1) (VacuousTransfer.G.owner e.2) = «true» := by decide
theorem no_ans (S T : List Nat) (ℓ : Nat) : ¬ P.Ans VacuousTransfer.G S T ℓ := by
  rintro ⟨a, c, k, ⟨x, _, o, ho, _⟩, _, h1, _, w⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ := w.src_mem
  simp only [VacuousTransfer.G, List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, -⟩ := hm
  simp [VacuousTransfer.G] at ho
theorem transfer (S T : List Nat) (ℓ : Nat) (h : P.Ans VacuousTransfer.G S T ℓ) : P.Ans P.top S T ℓ :=
  absurd h (no_ans S T ℓ)
theorem no_hom : ¬ ∃ f : Nat → Nat, (∀ e ∈ VacuousTransfer.G.E, (f e.1, f e.2) ∈ P.topE) ∧
    (∀ e ∈ VacuousTransfer.G.E, ∀ a ∈ [e.1, e.2], ∀ x, P.den VacuousTransfer.G x a → P.den P.top x (f a)) := by
  rintro ⟨f, hE, hd⟩
  have h1 := hd (5, 1) (by simp [VacuousTransfer.G]) 1 (by simp) 1 ⟨1, by simp [VacuousTransfer.G], P.self_mem_ups 1⟩
  rw [P.den_top] at h1
  have hh : P.holders = [1] := by decide
  rw [hh, List.mem_singleton] at h1
  have he := hE (5, 1) (by simp [VacuousTransfer.G])
  simp only [h1.1] at he
  have hl := ((P.mem_topE).1 he).1
  have key : ∀ b ∈ P.topLeaves, (b, 1) ∉ P.topE := by decide
  exact key _ hl he
end Examples.VacuousTransfer

end Cascade.Form.Pres.TopTransfer.EdgeHomomorphism
