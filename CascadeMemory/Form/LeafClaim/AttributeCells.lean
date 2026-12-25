import Form.Ops.Decompose
import Form.Witness
import Mathlib.Data.Fintype.Powerset
import Form.LeafClaim

/-!
# Attributes of unnamed leaves carried by cells

Under an open holder `r` of a well-declared presentation, declare one open part of unsettled existence for each value
of a finite attribute type `A` (for `k` yes/no attributes `A = Finset (Fin k)`, giving `2 ^ k` cells), with new and
distinct names (`ExposeOK`), and close the rest of `r`.
A completion together with a value for each leaf owned by `r` becomes one completion of the cells (`reown_completes`),
and "the leaf has a value satisfying `q`" becomes a disjunction of `within` atoms (`holds_has`).  When `A` is nonempty
and `r` had no declared part before, the leaves of `r` are exactly those owned by the cells (`den_iff_owner`); leaves of
parts declared before are in no cell and carry no value.
In a run beside settled points any values on any nonempty list of leaves other than the points, with any connections
among them and the points, are realized (`every_profile`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.AttributeCells
open _root_.Form _root_.Form.Pres _root_.Form.LeafClaim

variable {A : Type} [Fintype A] (P : Pres) (r : Nat) (name : A → Nat)

/-- The names of the cells. -/
noncomputable def names : List Nat := (Finset.univ.toList : List A).map name

/-- `P` with the interior of `r` divided into one open cell of unsettled existence for each value in `A`. -/
noncomputable def cells : Pres :=
  { P.expose r (names name) true false with openI := P.openI.filter (· ≠ r) ++ names name }

/-- The situation in which each leaf owned by `r` is owned by the cell of its value. -/
def reown (G : Comp) (w : Nat → A) : Comp :=
  { G with owner := fun a => if G.owner a = some r then some (name (w a)) else G.owner a }

/-- "The leaf bound to `i` has a value satisfying `q`." -/
noncomputable def has (q : A → Bool) (i : Nat) : Claim :=
  ((Finset.univ.toList : List A).filter q).foldr (fun p φ => .or (.within i (name p)) φ) .ff

variable {P r name} {G : Comp} {w : Nat → A}

theorem name_mem (p : A) : name p ∈ names name := by simp [names]

theorem cells_ups (o : Nat) :
    (cells P r name).ups o = (P.expose r (names name) true false).ups o :=
  upsF_congr (P.expose r (names name) true false) (cells P r name) _ _ fun _ _ => rfl

theorem cells_lic (oa oc : Option Nat) :
    (cells P r name).lic oa oc = (P.expose r (names name) true false).lic oa oc := by
  have : (cells P r name).upsO = (P.expose r (names name) true false).upsO := by
    funext o; cases o <;> simp [upsO, cells_ups]
  simp only [lic, excl, sameSide, auth, sepD, this, cells_ups]; rfl

theorem den_cell (h : ExposeOK P r (names name)) (hG : (cells P r name).Completes G) {a : Nat} (ha : a ∈ G.leaves)
    (p : A) : (cells P r name).den G (name p) a ↔ G.owner a = some (name p) := by
  refine ⟨?_, fun e => ⟨_, e, self_mem_ups _ _⟩⟩
  rintro ⟨o, ho, hx⟩
  rw [cells_ups] at hx
  have hp := h.fresh _ (name_mem p)
  have hr : o ∈ P.refs ++ names name := mem_refs_of_isHolder _ (hG.own a ha o ho).1
  rcases List.mem_append.1 hr with hr | hr
  · rw [ups_expose_old h hr] at hx
    exact absurd (P.struct_up h.st hr hx).1 hp
  · rw [ups_expose_part h hr, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ho
    · exact absurd (P.struct_up h.st h.w_ref hx).1 hp

theorem owner_ne [Nonempty A] (h : ExposeOK P r (names name)) (hG : (cells P r name).Completes G) {a : Nat}
    (ha : a ∈ G.leaves) : G.owner a ≠ some r := by
  intro ho
  have hr : r ∉ names name := fun hr => h.fresh r hr h.w_ref
  have := (hG.own a ha r ho).1
  simp [isHolder, hasChild, cells, hr] at this
  exact this.2.2 _ (name_mem (Classical.arbitrary A))

theorem den_iff_owner [Nonempty A] (h : ExposeOK P r (names name)) (hr : ∀ o ∈ P.refs, r ∈ P.ups o → o = r)
    (hG : (cells P r name).Completes G) {a : Nat} (ha : a ∈ G.leaves) :
    (cells P r name).den G r a ↔ ∃ p, G.owner a = some (name p) := by
  constructor
  · rintro ⟨o, ho, hx⟩
    have hh : o ∈ P.refs ++ names name := mem_refs_of_isHolder _ (hG.own a ha o ho).1
    rcases List.mem_append.1 hh with hh | hh
    · rw [cells_ups, ups_expose_old h hh] at hx
      exact absurd (hr o hh hx ▸ ho) (owner_ne h hG ha)
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hh
      exact ⟨p, ho⟩
  · rintro ⟨p, ho⟩
    refine ⟨_, ho, ?_⟩
    rw [cells_ups, ups_expose_part h (name_mem p)]
    exact List.mem_cons_of_mem _ (self_mem_ups _ _)

theorem den_reown (h : ExposeOK P r (names name)) (hG : P.Completes G) {x a : Nat} (hx : x ∈ P.refs)
    (ha : a ∈ G.leaves) : (cells P r name).den (reown r name G w) x a ↔ P.den G x a := by
  simp only [den, cells_ups]
  by_cases e : G.owner a = some r
  · simp [reown, e, mem_ups_expose h (.inr (name_mem _)) hx, rd, name_mem]
  · simp only [reown, e, if_false]
    refine exists_congr fun o => and_congr_right fun ho => ?_
    rw [ups_expose_old h (mem_refs_of_isHolder _ (hG.own a ha o ho).1)]

theorem reown_completes (h : ExposeOK P r (names name)) (hG : P.Completes G) :
    (cells P r name).Completes (reown r name G w) := by
  have old : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → o ∈ P.refs := fun a ha o ho =>
    mem_refs_of_isHolder _ (hG.own a ha o ho).1
  have hr : r ∉ names name := fun hr => h.fresh r hr h.w_ref
  have own : ∀ a ∈ G.leaves, ∀ o, (reown r name G w).owner a = some o → o ∈ P.refs ∨ o ∈ names name := by
    intro a ha o ho
    by_cases e : G.owner a = some r
    · simp only [reown, e, if_true, Option.some.injEq] at ho
      exact .inr (ho ▸ name_mem _)
    · simp only [reown, e, if_false] at ho; exact .inl (old a ha o ho)
  have back : ∀ a ∈ G.leaves, ((reown r name G w).owner a).map (rd r (names name)) = G.owner a := by
    intro a ha
    by_cases e : G.owner a = some r
    · simp [reown, e, rd, name_mem]
    · simp only [reown, e, if_false]; exact map_rd_old h (old a ha)
  refine ⟨hG.edges, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · by_cases e : G.owner a = some r
    · simp only [reown, e, if_true, Option.some.injEq] at ho
      subst ho
      simp [cells, isHolder, isPoint, name_mem]
    · simp only [reown, e, if_false] at ho
      have hor : o ≠ r := fun eo => e (eo ▸ ho)
      have hor' := old a ha o ho
      have hc : (cells P r name).hasChild o = P.hasChild o := hasChild_expose_old (opn := true) (present := false) hor
      have hn : o ∉ names name := fun hn => h.fresh o hn hor'
      have := hG.own a ha o ho
      simp only [isHolder, isPoint, hc] at this ⊢
      simpa [cells, hor, hn, hor'] using this
  · simp only [cells, expose_refs, expose_maybe, List.mem_append, Bool.false_eq_true, if_false, not_or] at hx hu
    have hx := hx.resolve_right hu.2
    obtain ⟨a, ha, hd⟩ := hG.pres x hx hu.1
    exact ⟨a, ha, (den_reown h hG hx ha).2 hd⟩
  · obtain ⟨h1, h2⟩ := hG.edges e he
    rw [cells_lic, lic_expose h (own _ h1) (own _ h2), back _ h1, back _ h2]
    exact hG.lic e he
  · obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
    have hr := mentions_edge h.ment (Or.inl he)
    obtain ⟨l1, l2⟩ := hG.edges f hf
    exact ⟨f, hf, (den_reown h hG hr.1 l1).2 h1, (den_reown h hG hr.2 l2).2 h2⟩

theorem holds_has (h : ExposeOK P r (names name)) (hG : (cells P r name).Completes G) (q : A → Bool) (i : Nat)
    (ρ : Env) : Claim.holds (cells P r name) G ρ (has name q i) ↔
      ∃ a ∈ G.leaves, ρ i = some a ∧ ∃ p, q p = true ∧ G.owner a = some (name p) := by
  have key : ∀ l : List A, Claim.holds (cells P r name) G ρ
      (l.foldr (fun p φ => .or (.within i (name p)) φ) .ff) ↔
      ∃ p ∈ l, ∃ a, ρ i = some a ∧ a ∈ G.leaves ∧ (cells P r name).den G (name p) a := by
    intro l
    induction l with
    | nil => simp [Claim.holds, PF.holds]
    | cons p l ih => simp only [Claim.holds] at ih; simp [Claim.holds, PF.holds, ih, leafOf]
  rw [has, key]
  constructor
  · rintro ⟨p, hp, a, hi, ha, hd⟩
    exact ⟨a, ha, hi, p, by simpa using hp, (den_cell h hG ha p).1 hd⟩
  · rintro ⟨a, ha, hi, p, hp, ho⟩
    exact ⟨p, by simpa using hp, a, hi, ha, (den_cell h hG ha p).2 ho⟩

/-- A run `r` with an open interior beside settled points, nothing closed, known or excluded. -/
def run (r : Nat) (pts : List Nat) : Pres := ⟨r :: pts, [], [r], [], [], [], [], []⟩

/-- The leaves `L` of the run beside the points, with connections `E`. -/
def runComp (r : Nat) (pts L : List Nat) (E : List Edge) : Comp :=
  ⟨L ++ pts, fun a => if a ∈ L then some r else some a, E⟩

theorem run_ups (r : Nat) (pts : List Nat) (o : Nat) : (run r pts).ups o = [o] := by
  simp [Pres.ups, run, upsF, parentOf]

theorem run_exposeOK {pts : List Nat} (hinj : Function.Injective name) (fresh : ∀ p, name p ∉ r :: pts) :
    ExposeOK (run r pts) r (names name) := by
  refine ⟨by simp [run], by simp [run], by simpa [names, run] using fresh,
    (Finset.nodup_toList _).map hinj, by simp [mentionsOK, run], ?_, ?_⟩
  · simp [Pres.struct, run_ups]
  · simp [Pres.term, run, termB, parentOf]

theorem every_profile {pts L : List Nat} {E : List Edge} (hinj : Function.Injective name)
    (fresh : ∀ p, name p ∉ r :: pts) (hr : r ∉ pts) (hL : L ≠ []) (disj : ∀ a ∈ L, a ∉ pts)
    (hE : ∀ e ∈ E, e.1 ∈ L ++ pts ∧ e.2 ∈ L ++ pts) :
    let Q := cells (run r pts) r name
    let G := reown r name (runComp r pts L E) w
    Q.Completes G ∧ (∀ a ∈ G.leaves, Q.den G r a ↔ a ∈ L) ∧ (∀ p, Q.Exists G (name p) ↔ ∃ a ∈ L, w a = p) ∧
      ∀ a ∈ L, ∀ q i ρ, ρ i = some a → (Claim.holds Q G ρ (has name q i) ↔ q (w a) = true) := by
  intro Q G
  have ups := run_ups r pts
  have h : ExposeOK (run r pts) r (names name) := run_exposeOK hinj fresh
  have h0 : (run r pts).Completes (runComp r pts L E) := by
    refine ⟨hE, fun a ha o ho => ?_, fun x hx _ => ?_, fun e _ => by simp [lic, excl, run], by simp [run]⟩
    · by_cases e : a ∈ L
      · obtain rfl : r = o := by simpa [runComp, e] using ho
        simp [isHolder, isPoint, run]
      · obtain rfl : a = o := by simpa [runComp, e] using ho
        have : a ∈ pts := by simpa [runComp, e] using ha
        simp [isHolder, run, hasChild, this]
    · rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L hL
        exact ⟨a, by simp [runComp, ha], x, by simp [runComp, ha], self_mem_ups _ _⟩
      · exact ⟨x, by simp [runComp, hx], x, by simp [runComp, show x ∉ L from fun e => disj x e hx], self_mem_ups _ _⟩
  have hG : Q.Completes G := reown_completes h h0
  have own : ∀ a ∈ L, G.owner a = some (name (w a)) := fun a ha => by simp [G, reown, runComp, ha]
  have mem : ∀ a ∈ L, a ∈ G.leaves := fun a ha => List.mem_append_left _ ha
  refine ⟨hG, fun a ha => ?_, fun p => ?_, fun a ha q i ρ hi => ?_⟩
  · rw [den_reown h h0 (by simp [run]) ha]
    by_cases e : a ∈ L
    · simp [den, runComp, ups, e]
    · have : a ∈ pts := by simpa [G, reown, runComp, e] using ha
      simp only [den, runComp, ups, e, if_false, iff_false]
      rintro ⟨_, ⟨rfl⟩, hx⟩
      exact hr (List.mem_singleton.1 hx ▸ this)
  · constructor
    · rintro ⟨a, ha, hd⟩
      have ho := (den_cell h hG ha p).1 hd
      by_cases e : a ∈ L
      · rw [own a e, Option.some.injEq] at ho
        exact ⟨a, e, hinj ho⟩
      · have hp : a ∈ pts := by simpa [G, reown, runComp, e] using ha
        have har : a ≠ r := fun h => hr (h ▸ hp)
        obtain rfl : a = name p := by simpa [G, reown, runComp, e, har] using ho
        exact absurd (List.mem_cons_of_mem _ hp) (fresh p)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, mem a ha, _, own a ha, self_mem_ups _ _⟩
  · rw [holds_has h hG]
    constructor
    · rintro ⟨b, _, hb, p, hp, ho⟩
      obtain rfl : a = b := Option.some.inj (hi.symm.trans hb)
      rw [own a ha, Option.some.injEq] at ho
      exact hinj ho ▸ hp
    · exact fun hq => ⟨a, mem a ha, hi, _, hq, own a ha⟩

end Cascade.Form.LeafClaim.AttributeCells
