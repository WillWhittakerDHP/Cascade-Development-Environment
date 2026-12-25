import CascadeMemory.Correspondence.Harel.CompletionOrganization
import CascadeMemory.Organization.Supplier.Splicing
import CascadeMemory.Reorganization.Refinement.AtomCorrespondence

/-!
# Organizations given by what they say of their wholes

* **Wholes renamed** (`exists_org_rename`).  For any well-formed organizations `F Y` and any map `x` of wholes there is
  one well-formed organization whose whole `Y < N` says what the whole `x Y` of `F Y` says, at every key and bearer.
* **Several organizations in one** (`exists_joint`).  Finitely many well-formed organizations have one well-formed
  organization that contains the wholes of each, at different names, and says of them what each says.  It satisfies the
  reflexive disjointness clause if they all do; they need not.
* **Without nesting** (`exists_flat`).  Every organization, well formed or not, has a well-formed one with the same
  constituents, in which every constituent is a member and no whole has components.  It gives the questions about
  constituency the same answers (`exists_flat_answer`).
* **Reach alone** (`exists_org_reaches`).  Any relation between finitely many bearers and wholes that grows with the
  number of steps is the reach of one well-formed organization, at all bearers and lengths.  So the routes that a
  structurally sound presentation has in all its completions are the reach of one (`exists_org_certain`).  The supplier
  of a single completion never is, as a referent lies in itself and no route has `0` steps
  (`completionAtoms_not_organizational`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.RenamedWholes

open Reference Realization Splicing Reorganization.Refinement

/-- The same key, asked of the whole `Y`. -/
def atWhole (Y : ℕ) : Key → Key
  | .constituent _ => .constituent Y
  | .member _ => .member Y
  | .inComponent _ c => .inComponent Y c
  | .reaches _ ℓ => .reaches Y ℓ

theorem exists_org_rename {F : ℕ → Org} (x : ℕ → ℕ) (hF : ∀ Y, (F Y).wellFormed = true) (N : ℕ) :
    ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ((∀ Y, (F Y).H.disjointStar = true) → O.H.disjointStar = true) ∧
      ∀ k, k.whole < N → ∀ b, (O.atoms.holds k b ↔ (F k.whole).atoms.holds (atWhole (x k.whole) k) b) := by
  have law Y := organizational_atoms (hF Y)
  choose R L hR hL using fun Y => exists_bounds (hF Y)
  let A : Atoms := ⟨fun Y b => (F Y).atoms.constituent (x Y) b, fun Y b => (F Y).atoms.member (x Y) b,
    fun Y c b => (F Y).atoms.inComponent (x Y) c b, fun b Y ℓ => (F Y).atoms.reaches b (x Y) ℓ⟩
  have hA : Organizational A := ⟨fun Y => (law Y).reaches_zero _, fun Y => (law Y).reaches_succ _,
    fun Y => (law Y).constituent_of_member _, fun Y => (law Y).components _, fun Y => (law Y).overlap _⟩
  have hh k b : A.holds k b ↔ (F k.whole).atoms.holds (atWhole (x k.whole) k) b := by cases k <;> rfl
  obtain ⟨O, hO, hn, hs, hag⟩ := exists_org_eq hA (N := N) (L := (Finset.range N).sup L) (R := (Finset.range N).sup R)
    (fun k b hk h => (hR _ _ b ((hh k b).1 h)).trans_le (Finset.le_sup (Finset.mem_range.2 hk)))
    (fun Y b ℓ hY h => reaches_mono (law Y) (Finset.le_sup (Finset.mem_range.2 hY)) (hL Y _ b ℓ h))
  exact ⟨O, hO, hn ▸ Nat.le_add_right _ _, fun h => hs fun Y => componentsDisjoint_atoms (hF Y) (h Y) _,
    fun k hk b => (hag k hk b).trans (hh k b)⟩

theorem exists_joint {P : Type} [Finite P] {O : P → Org} (hO : ∀ p, (O p).wellFormed = true) :
    ∃ (J : Org) (g : P → ℕ → ℕ), J.wellFormed = true ∧ ((∀ p, (O p).H.disjointStar = true) → J.H.disjointStar = true) ∧
      (∀ p, AtomCorrespondence (O p) J (g p) fun _ => True) ∧
      ∀ {p q X Y}, X < (O p).n → Y < (O q).n → g p X = g q Y → p = q ∧ X = Y := by
  classical
  cases nonempty_fintype P
  rcases isEmpty_or_nonempty P with h0 | h0
  · obtain ⟨J, hJ, -, hs, -⟩ := exists_org_eq (A := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False,
      fun _ _ _ => False⟩)
      ⟨by simp, by simp, by simp, by simp, by simp⟩ (N := 0) (L := 0) (R := 0) (by simp) (by simp)
    exact ⟨J, fun p => h0.elim p, hJ, fun _ => hs fun _ _ _ _ h => h.elim, fun p => h0.elim p, fun {p} => h0.elim p⟩
  let e := Fintype.equivFin P
  let c : P → ℕ → ℕ := fun p X => Nat.pair (e p) X
  let d : ℕ → P := fun Y => Function.invFun (fun p => (e p).val) (Y.unpair).1
  have hd p X : d (c p X) = p := by
    simp only [d, c, Nat.unpair_pair]; exact Function.leftInverse_invFun (Fin.val_injective.comp e.injective) p
  obtain ⟨J, hJ, hn, hs, h⟩ := exists_org_rename (F := fun Y => O (d Y)) (fun Y => Y.unpair.2) (fun Y => hO _)
    ((Finset.univ.sup fun p => (Finset.range (O p).n).sup (c p)) + 1)
  have lt {p X} (hX : X < (O p).n) : c p X < (Finset.univ.sup fun p => (Finset.range (O p).n).sup (c p)) + 1 :=
    Nat.lt_succ_of_le ((Finset.le_sup (f := c p) (Finset.mem_range.2 hX)).trans
      (Finset.le_sup (f := fun p => (Finset.range (O p).n).sup (c p)) (Finset.mem_univ p)))
  let g : P → ℕ → ℕ := fun p X => if X < (O p).n then c p X else J.n + X
  have key p (k : Key) (b : ℕ) : J.atoms.holds (atWhole (g p k.whole) k) b ↔ (O p).atoms.holds k b := by
    by_cases hX : k.whole < (O p).n
    · have := h (atWhole (c p k.whole) k) (by have := lt hX; cases k <;> exact this) b
      simp only [g, hX, ite_true]
      refine this.trans ?_
      cases k <;> simp only [atWhole, Key.whole, hd] <;> simp only [c, Nat.unpair_pair]
    · have h1 : ¬ g p k.whole < J.n := by simp [g, hX]
      cases k <;> exact iff_of_false (fun h => h1 h.1) fun h => hX h.1
  refine ⟨J, g, hJ, fun h => hs fun _ => h _, fun p => ⟨fun X b _ => key p (.constituent X) b, fun X b _ =>
    key p (.member X) b,
    fun X c b _ => key p (.inComponent X c) b, fun X ℓ b _ => key p (.reaches X ℓ) b⟩, fun {p q X Y} hX hY h => ?_⟩
  simp only [g, hX, hY, ite_true] at h
  exact ⟨by rw [← hd p X, h, hd], by simpa [c] using congrArg (·.unpair.2) h⟩

theorem exists_flat {O : Org} : ∃ (O' : Org) (g : ℕ → ℕ), O'.wellFormed = true ∧ (∀ X < O.n, g X = X) ∧
    (∀ X b, O'.atoms.constituent (g X) b ↔ O.atoms.constituent X b) ∧
    ∀ X < O.n, ∀ b, (O'.atoms.member X b ↔ O'.atoms.constituent X b) ∧ ∀ c, ¬ O'.atoms.inComponent X c b := by
  let A : Atoms := ⟨O.atoms.constituent, O.atoms.constituent, fun _ _ _ => False, fun b X _ => O.atoms.constituent X b⟩
  have hb : ∀ X b, O.atoms.constituent X b → b < ((List.finRange O.n).flatMap O.μ).sum + 1 := fun X b ⟨_, y, _, _,
    hy⟩ =>
    Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_flatMap.2 ⟨y, List.mem_finRange y, hy⟩))
  obtain ⟨O', hO, hn, -, h⟩ := exists_org_eq (A := A) ⟨fun _ _ => Iff.rfl, fun _ _ _ => id, fun _ _ => id,
    fun _ ⟨_, _, h⟩ => h.elim, fun _ _ _ _ _ h => h.elim⟩ (N := O.n) (L := 0) (R := _)
    (by rintro (X | X | _ | X) b - h; exacts [hb X b h, hb X b h, h.elim, hb X b h]) (fun _ _ _ _ => id)
  refine ⟨O', fun X => if X < O.n then X else O'.n, hO, fun X hX => ite_eq_left hX, fun X b => ?_, fun X hX b =>
    ⟨(h (.member X) hX b).trans (h (.constituent X) hX b).symm, fun c hc => (h (.inComponent X c) hX b).1 hc⟩⟩
  by_cases hX : X < O.n
  · simp only [hX, ite_true]; exact h (.constituent X) hX b
  · simp only [hX, ite_false]; exact iff_of_false (fun h => lt_irrefl _ h.1) fun h => hX h.1

theorem exists_flat_answer (I : Input) (hc : ∀ c ∈ I.constraints, c.constOnly = true) (hL : LawsOrgFree I.laws) :
    ∃ (O' : Org) (g : ℕ → ℕ), O'.wellFormed = true ∧ (∀ X < I.org.n, g X = X) ∧
      ∀ q : Question, q.presup.constOnly = true ∧ q.body.constOnly = true →
        semanticAnswer (I.reorganizeBy O' g) ⟨q.presup.mapConst g, q.body.mapConst g⟩ = semanticAnswer I q := by
  obtain ⟨O', g, h1, h2, h3, -⟩ := exists_flat (O := I.org)
  exact ⟨O', g, h1, h2, fun q hq => semanticAnswer_constituency (fun X b _ => h3 X b) hc hL hq⟩

theorem exists_org_reaches {C : ℕ → ℕ → ℕ → Prop} (m : ℕ) (hm : ∀ s t ℓ, C s t ℓ → s < m)
    (mono : ∀ s t ℓ, C s t ℓ → C s t (ℓ + 1)) : ∃ O : Org, O.wellFormed = true ∧ m ≤ O.n ∧
      ∀ s t ℓ, t < m → (O.atoms.reaches s t ℓ ↔ C s t ℓ) := by
  classical
  have h : Organizational ⟨fun t s => C s t 0, fun _ _ => False, fun _ _ _ => False, C⟩ :=
    ⟨fun _ _ => Iff.rfl, fun t s => mono s t, fun _ _ h => h.elim, fun _ ⟨_, _, h⟩ => h.elim, fun _ _ _ _ _ h => h.elim⟩
  let f : ℕ × ℕ → ℕ := fun p => if e : ∃ ℓ, C p.1 p.2 ℓ then Nat.find e else 0
  obtain ⟨O, hO, hn, -, ha⟩ := exists_org_eq h (N := m) (R := m) (L := (Finset.range m ×ˢ Finset.range m).sup f)
    (by rintro (t | _ | _ | t) s - hs; exacts [hm _ _ _ hs, hs.elim, hs.elim, hm _ _ _ hs]) fun t s ℓ ht hs => by
      have e : ∃ ℓ, C (s, t).1 (s, t).2 ℓ := ⟨ℓ, hs⟩
      have := Finset.le_sup (f := f) (Finset.mk_mem_product (Finset.mem_range.2 (hm _ _ _ hs)) (Finset.mem_range.2 ht))
      exact reaches_mono h this (by simpa only [f, dite_eq_left e] using Nat.find_spec e)
  exact ⟨O, hO, hn ▸ Nat.le_add_right _ _, fun s t ℓ ht => ha (.reaches t ℓ) ht s⟩

section Presentations

open _root_.Form _root_.Form.Pres

theorem exists_org_certain {P : Pres} (hs : P.struct = true) {G₀ : Comp} (h₀ : P.Completes G₀) (N : ℕ) :
    ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∀ s t ℓ, t < N →
      (O.atoms.reaches s t ℓ ↔ ∀ G, P.Completes G → P.Ans G [s] [t] ℓ) := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ P.refs, a < m := ⟨_, fun a ha => Nat.lt_succ_of_le (List.le_sum_of_mem ha)⟩
  obtain ⟨O, hO, hn, h⟩ := exists_org_reaches (C := fun s t ℓ => ∀ G, P.Completes G → P.Ans G [s] [t] ℓ) (N + m)
    (fun s t ℓ h => by
      obtain ⟨a, b, k, ⟨⟨s', hs', o, ho, hx⟩, ha⟩, -⟩ := (P.RouteP_leaves h₀).1 (h _ h₀)
      obtain rfl := List.mem_singleton.1 hs'
      exact Nat.lt_add_left _ (hm s' (P.struct_up hs (P.mem_refs_of_isHolder (h₀.own _ ha o ho).1) hx).1))
    fun s t ℓ h G hG => by
      obtain ⟨a, b, j, ha, hb, h1, h2, w⟩ := h G hG
      exact ⟨a, b, j, ha, hb, h1, by omega, w⟩
  exact ⟨O, hO, by omega, fun s t ℓ ht => h s t ℓ (by omega)⟩

theorem completionAtoms_not_organizational (P : Pres) (G : Comp) (hG : P.Completes G) :
    ¬ Organizational (Cascade.Form.Pres.completionAtoms P G) := fun h => by
  obtain ⟨_, _, k, _, _, h1, h2, _⟩ := (P.RouteP_leaves hG).1 ((h.reaches_zero 0 0).2 (P.self_mem_ups 0))
  omega

end Presentations

end Cascade.Organization.Supplier.RenamedWholes
