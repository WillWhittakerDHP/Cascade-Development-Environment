import Form.Pres

/-!
# CT-03 judge (formalizer-1): the top transfer as an edge-endpoint homomorphism

On adopted 1.0.1.  Independent re-check of the CT-03 witnesses and of the hypothesis of
`ans_top_of_edgeOK` (probe `ct01-probe`, `Form.Pres.ans_top_of_edgeOK`).

* `ans_of_edgeHom`: routes transfer along any map that sends connections to connections and
  preserves `den` on connection endpoints (no leaf list, no edge closure needed).
* `edgeOK_iff`: the probe's hypothesis (owners of endpoints are holders, connections licensed) is
  *exactly* "`toTop` is such a map into the top".  Hence `ans_top_of_edgeOK` is the `toTop`
  instance of `ans_of_edgeHom` (`ans_top_of_edgeOK'`).
* Witness re-checks `LicW`, `OwnW`, `EdgesW` (own copies of the definitions).
* `HomNotToTop`: the condition is not necessary for the transfer: a structure violating the holder
  clause whose routes still all transfer, along a homomorphism other than `toTop`.
* `Vacuous`: not even a homomorphism into the top is necessary: a structure with an unlicensed
  connection, no homomorphism into the top, and (vacuously) every route transferring.
-/

namespace Research.CT03Judge
open Form

/-- **Route transfer along an edge-endpoint homomorphism.** -/
theorem ans_of_edgeHom (P : Pres) {G H : Comp} (f : Nat → Nat)
    (hE : ∀ e ∈ G.E, (f e.1, f e.2) ∈ H.E)
    (hd : ∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ x, P.den G x a → P.den H x (f a))
    {S T : List Nat} {ℓ : Nat} (h : P.Ans G S T ℓ) : P.Ans H S T ℓ := by
  let L := G.E.flatMap (fun e => [e.1, e.2])
  have hL : ∀ e ∈ G.E, e.1 ∈ L ∧ e.2 ∈ L := fun e he =>
    ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩
  have hd' : ∀ a ∈ L, ∀ x, P.den G x a → P.den H x (f a) := by
    intro a ha x hx
    obtain ⟨e, he, hae⟩ := List.mem_flatMap.1 ha
    exact hd e he a hae x hx
  unfold Pres.Ans at h ⊢
  rw [RouteP.restrict hL] at h
  refine RouteP.map f hE ?_ ?_ h
  · rintro a ⟨⟨x, hx, hdx⟩, ha⟩; exact ⟨x, hx, hd' a ha x hdx⟩
  · rintro c ⟨⟨y, hy, hdy⟩, hc⟩; exact ⟨y, hy, hd' c hc y hdy⟩

/-- The probe's `hown`: endpoints of connections are unowned or owned by holders. -/
def EdgeOwn (P : Pres) (G : Comp) : Prop :=
  ∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ o, G.owner a = some o → P.isHolder o = true

/-- The probe's `hlic`: connections are licensed. -/
def EdgeLic (P : Pres) (G : Comp) : Prop :=
  ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true

/-- The probe's hypothesis of `ans_top_of_edgeOK`. -/
def EdgeOK (P : Pres) (G : Comp) : Prop := EdgeOwn P G ∧ EdgeLic P G

/-- `toTop` is an edge-endpoint homomorphism into the top. -/
def TopHomOnEdges (P : Pres) (G : Comp) : Prop :=
  (∀ e ∈ G.E, (P.toTop G e.1, P.toTop G e.2) ∈ P.topE) ∧
  (∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ x, P.den G x a → P.den P.top x (P.toTop G a))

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
    (hd : P.den P.top o (P.toTop G a)) : P.isHolder o = true := by
  have h1 : P.toTop G a = o := by simp [Pres.toTop, ho]
  rw [h1, P.den_top] at hd
  exact (P.mem_holders).1 hd.1

/-- **The probe's hypothesis is exactly: `toTop` is an edge-endpoint homomorphism into the top.** -/
theorem edgeOK_iff (P : Pres) (G : Comp) : EdgeOK P G ↔ TopHomOnEdges P G := by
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
    have hown : ∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ o, G.owner a = some o → P.isHolder o = true :=
      fun e he a ha o ho => holder_of_den_top P ho (hd e he a ha o ⟨o, ho, P.self_mem_ups o⟩)
    refine ⟨hown, fun e he => ?_⟩
    have h := ((P.mem_topE).1 (hE e he)).2.2
    rwa [(toTop_spec' P (hown e he e.1 (by simp))).2,
      (toTop_spec' P (hown e he e.2 (by simp))).2] at h

/-- `ans_top_of_edgeOK` (probe statement) as the `toTop` instance of `ans_of_edgeHom`. -/
theorem ans_top_of_edgeOK' (P : Pres) {G : Comp}
    (hown : ∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ o, G.owner a = some o → P.isHolder o = true)
    (hlic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true)
    {S T : List Nat} {ℓ : Nat} (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ := by
  obtain ⟨hE, hd⟩ := (edgeOK_iff P G).1 ⟨hown, hlic⟩
  exact ans_of_edgeHom P (P.toTop G) hE hd h

/-- Every completion satisfies `EdgeOK` (so `ans_top` is an instance). -/
theorem edgeOK_of_completes (P : Pres) {G : Comp} (hG : P.Completes G) : EdgeOK P G :=
  ⟨fun e he a ha o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (hG.own _ (hG.edges e he).1 o ho).1
    · exact (hG.own _ (hG.edges e he).2 o ho).1, hG.lic⟩

/-! ## Witness re-checks -/

namespace LicW
def P : Pres := ⟨[1, 2], [], [], [1], [], [], [], []⟩
def G : Comp := ⟨[1, 2], some, [(1, 2)]⟩
theorem wd : P.wellDeclared = true ∧ P.presOK = true ∧ P.knownOK = true := by decide
theorem edges : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves := by decide
theorem own : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o →
    P.isHolder o = true ∧ (P.isPoint o = true → a = o) := by
  intro a ha o ho
  simp only [G, Option.some.injEq] at ha ho; subst ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a :=
  fun x hx _ => ⟨x, by simpa [G, P] using hx, x, rfl, P.self_mem_ups x⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by simp [P]
theorem not_lic : ¬ ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide
theorem edgeOK_own : EdgeOwn P G := by
  intro e he a _ o ho
  simp only [G, List.mem_singleton] at he; subst he
  simp only [G, Option.some.injEq] at ho; subst ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at *
  rename_i ha; rcases ha with rfl | rfl <;> decide
theorem ans : P.Ans G [1] [2] 1 :=
  ⟨1, 2, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨2, by simp, 2, rfl, P.self_mem_ups 2⟩,
    le_rfl, le_rfl, .cons (by simp [G]) (.nil 2)⟩
theorem not_ans_top : ¬ P.Ans P.top [1] [2] 1 := by rw [P.ans_top_iff]; decide
end LicW

namespace OwnW
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [2, 3], [], [], [],
  [(2, 2), (2, 3), (3, 2), (3, 3)]⟩
def G : Comp := ⟨[1, 2, 3], some, [(1, 1)]⟩
theorem wd : P.wellDeclared = true ∧ P.presOK = true ∧ P.knownOK = true := by decide
theorem edges : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves := by decide
/-- The point clause of `own` holds. -/
theorem own_point : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → P.isPoint o = true → a = o := by
  intro a _ o ho _
  simpa [G] using ho
/-- The holder clause of `own` fails (leaf 1, owned by the closed whole 1). -/
theorem not_own_holder : ¬ ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → P.isHolder o = true :=
  fun h => absurd (h 1 (by simp [G]) 1 rfl) (by decide)
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a :=
  fun x hx _ => ⟨x, by simpa [G, P] using hx, x, rfl, P.self_mem_ups x⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by simp [P]
theorem lic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide
theorem not_edgeOK_own : ¬ EdgeOwn P G :=
  fun h => absurd (h (1, 1) (by simp [G]) 1 (by simp) 1 rfl) (by decide)
theorem ans : P.Ans G [1] [1] 1 :=
  ⟨1, 1, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩,
    le_rfl, le_rfl, .cons (by simp [G]) (.nil 1)⟩
theorem not_ans_top : ¬ P.Ans P.top [1] [1] 1 := by rw [P.ans_top_iff]; decide
end OwnW

namespace EdgesW
open OwnW (P)
def G : Comp := ⟨[2, 3], some, [(1, 1)]⟩
theorem own : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o →
    P.isHolder o = true ∧ (P.isPoint o = true → a = o) := by
  intro a ha o ho
  simp only [G, Option.some.injEq] at ha ho; subst ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a := by
  intro x hx _
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨2, by simp [G], 2, rfl, by decide⟩
  · exact ⟨2, by simp [G], 2, rfl, by decide⟩
  · exact ⟨3, by simp [G], 3, rfl, by decide⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by simp [P]
theorem lic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide
theorem not_edges : ¬ ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves := by decide
/-- EdgesW also violates the probe's `hown` (endpoint 1 owned by the non-holder 1): it separates
`edges` within the Completes-shaped conditions, not within `EdgeOK`. -/
theorem not_edgeOK_own : ¬ EdgeOwn P G :=
  fun h => absurd (h (1, 1) (by simp [G]) 1 (by simp) 1 rfl) (by decide)
theorem ans : P.Ans G [1] [1] 1 :=
  ⟨1, 1, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩,
    le_rfl, le_rfl, .cons (by simp [G]) (.nil 1)⟩
end EdgesW

/-! ## EdgeOK is not necessary for the transfer -/

/- A closed whole 1 with open-boundary points 2, 3; a loop on a leaf owned by the whole.
The holder clause fails, yet every route transfers, along the constant map to 2 (not `toTop`). -/
namespace HomNotToTop
def P : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [], [], [], [], []⟩
def G : Comp := ⟨[1, 2, 3], some, [(1, 1)]⟩
theorem wd : P.wellDeclared = true ∧ P.presOK = true ∧ P.knownOK = true := by decide
theorem edges : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves := by decide
theorem lic : ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide
theorem not_edgeOK : ¬ EdgeOK P G :=
  fun h => absurd (h.1 (1, 1) (by simp [G]) 1 (by simp) 1 rfl) (by decide)
theorem transfer (S T : List Nat) (ℓ : Nat) (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ := by
  refine ans_of_edgeHom P (fun _ => 2) ?_ ?_ h
  · intro e he; simp only [G, List.mem_singleton] at he; subst he; decide
  · intro e he a ha x hx
    simp only [G, List.mem_singleton] at he; subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha; subst ha
    obtain ⟨o, ho, hxo⟩ := hx
    simp only [G, Option.some.injEq] at ho; subst ho
    have hsub : ∀ y ∈ P.ups 1, y ∈ P.ups 2 := by decide
    exact (P.den_top).2 ⟨by decide, hsub x hxo⟩
theorem ans : P.Ans G [1] [1] 1 :=
  ⟨1, 1, 1, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩, ⟨1, by simp, 1, rfl, P.self_mem_ups 1⟩,
    le_rfl, le_rfl, .cons (by simp [G]) (.nil 1)⟩
end HomNotToTop

/- A closed point 1 with its self-loop excluded; an unowned leaf 5 connected into 1 across 1's
closed boundary (unlicensed).  Completes holds except `lic`; no edge-endpoint homomorphism into the
top exists; every route transfers vacuously (there are none). -/
namespace Vacuous
def P : Pres := ⟨[1], [], [], [1], [], [], [], [(1, 1)]⟩
def G : Comp := ⟨[1, 5], fun n => if n = 1 then some 1 else none, [(5, 1)]⟩
theorem wd : P.wellDeclared = true ∧ P.presOK = true ∧ P.knownOK = true := by decide
theorem edges : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves := by decide
theorem own : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o →
    P.isHolder o = true ∧ (P.isPoint o = true → a = o) := by
  intro a ha o ho
  simp only [G, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · simp [G] at ho; subst ho; decide
  · simp [G] at ho
theorem pres : ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ a ∈ G.leaves, P.den G x a := by
  intro x hx _
  simp only [P, List.mem_singleton] at hx; subst hx
  exact ⟨1, by simp [G], 1, by simp [G], P.self_mem_ups 1⟩
theorem kn : ∀ e ∈ P.known, ∃ f ∈ G.E, P.den G e.1 f.1 ∧ P.den G e.2 f.2 := by simp [P]
theorem not_lic : ¬ ∀ e ∈ G.E, P.lic (G.owner e.1) (G.owner e.2) = true := by decide
theorem no_ans (S T : List Nat) (ℓ : Nat) : ¬ P.Ans G S T ℓ := by
  rintro ⟨a, c, k, ⟨x, _, o, ho, _⟩, _, h1, _, w⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ := w.src_mem
  simp only [G, List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, -⟩ := hm
  simp [G] at ho
theorem transfer (S T : List Nat) (ℓ : Nat) (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ :=
  absurd h (no_ans S T ℓ)
theorem no_hom : ¬ ∃ f : Nat → Nat, (∀ e ∈ G.E, (f e.1, f e.2) ∈ P.topE) ∧
    (∀ e ∈ G.E, ∀ a ∈ [e.1, e.2], ∀ x, P.den G x a → P.den P.top x (f a)) := by
  rintro ⟨f, hE, hd⟩
  have h1 := hd (5, 1) (by simp [G]) 1 (by simp) 1 ⟨1, by simp [G], P.self_mem_ups 1⟩
  rw [P.den_top] at h1
  have hh : P.holders = [1] := by decide
  rw [hh, List.mem_singleton] at h1
  have he := hE (5, 1) (by simp [G])
  simp only [h1.1] at he
  have hl := ((P.mem_topE).1 he).1
  have key : ∀ b ∈ P.topLeaves, (b, 1) ∉ P.topE := by decide
  exact key _ hl he
end Vacuous

end Research.CT03Judge
