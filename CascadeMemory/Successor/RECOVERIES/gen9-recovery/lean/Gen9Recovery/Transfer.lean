import Cascade.Answer.Field
import Cascade.Family
import Cascade.Verdict
import Cascade.Relational
import Mathlib.Tactic.FinCases

/-!
# G9R-C scratch — two recovery checks over Version N's own definitions

Part A (Gen 9 records C-22, C-23, C-30): the Gen 9 relational correspondence between two families of
accounts (`Covers`, `CoveredBy`, `Agree` ⇒ four-status transfer) stated over N's answer field for an
ARBITRARY answer type, and derived from N's `Cascade.Family.field_view` applied to the two legs of the
span.  With the answer type `Cascade.Ans` it is the Gen 9 partial-question report theorem.

Part B (Gen 9 record C-14): a per-fibre *entry-to-exit* premise — the premise Gen 9 named and never
formulated — is sufficient for lifting a coarse route (existential endpoints, N's `push f (TransGen R)`),
holds for a directed relation where N's fibre condition of `Cascade.Abstraction.zoom_exact` fails.
-/

namespace Gen9Recovery.Transfer
open Cascade.Answer

/-! ## Part A — correspondence between families -/
section Transfer
variable {M N A : Type}

/-- Every member of `Γ` has a related partner in `Δ`. -/
def Covers (Rel : M → N → Prop) (Γ : Set M) (Δ : Set N) : Prop := ∀ m ∈ Γ, ∃ n ∈ Δ, Rel m n
/-- Every member of `Δ` has a related partner in `Γ`. -/
def CoveredBy (Rel : M → N → Prop) (Γ : Set M) (Δ : Set N) : Prop := ∀ n ∈ Δ, ∃ m ∈ Γ, Rel m n
/-- Related members answer alike. -/
def AgreeOn (Rel : M → N → Prop) (Γ : Set M) (Δ : Set N) (q : M → A) (q' : N → A) : Prop :=
  ∀ m ∈ Γ, ∀ n ∈ Δ, Rel m n → q m = q' n

/-- The span of related admissible pairs. -/
def span (Rel : M → N → Prop) (Γ : Set M) (Δ : Set N) : Set (M × N) :=
  {p | p.1 ∈ Γ ∧ p.2 ∈ Δ ∧ Rel p.1 p.2}

theorem fst_span {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} (hc : Covers Rel Γ Δ) :
    Prod.fst '' span Rel Γ Δ = Γ := by
  ext m; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro hm; obtain ⟨n, hn, hr⟩ := hc m hm; exact ⟨(m, n), ⟨hm, hn, hr⟩, rfl⟩

theorem snd_span {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} (hb : CoveredBy Rel Γ Δ) :
    Prod.snd '' span Rel Γ Δ = Δ := by
  ext n; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.2.1
  · intro hn; obtain ⟨m, hm, hr⟩ := hb n hn; exact ⟨(m, n), ⟨hm, hn, hr⟩, rfl⟩

/-- **Field transfer along a relation of accounts**, from N's view theorem on the two legs of the span. -/
theorem field_eq_of_related {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} {q : M → A} {q' : N → A}
    (hc : Covers Rel Γ Δ) (hb : CoveredBy Rel Γ Δ) (ha : AgreeOn Rel Γ Δ q q') :
    Field Γ q = Field Δ q' := by
  have h1 : Field (span Rel Γ Δ) (fun p => q p.1) = Field (Prod.fst '' span Rel Γ Δ) q :=
    Cascade.Family.field_view (α := Prod.fst) (q' := q) (fun _ _ => rfl)
  have h2 : Field (span Rel Γ Δ) (fun p => q p.1) = Field (Prod.snd '' span Rel Γ Δ) q' :=
    Cascade.Family.field_view (α := Prod.snd) (q' := q') (fun p hp => ha p.1 hp.1 p.2 hp.2.1 hp.2.2)
  rw [fst_span hc] at h1
  rw [snd_span hb] at h2
  exact h1.symm.trans h2

/-- One-way form: forward coverage alone gives inclusion of fields (possibility transfers forward). -/
theorem field_sub_of_covers {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} {q : M → A} {q' : N → A}
    (hc : Covers Rel Γ Δ) (ha : AgreeOn Rel Γ Δ q q') : Field Γ q ⊆ Field Δ q' := by
  rintro a ⟨m, hm, rfl⟩
  obtain ⟨n, hn, hr⟩ := hc m hm
  exact ⟨n, hn, (ha m hm n hn hr).symm⟩

/-- Determination transfers both ways (N's `Field.Determined` includes non-emptiness). -/
theorem determined_iff_of_related {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} {q : M → A} {q' : N → A}
    (hc : Covers Rel Γ Δ) (hb : CoveredBy Rel Γ Δ) (ha : AgreeOn Rel Γ Δ q q') (a : A) :
    Field.Determined Γ q a ↔ Field.Determined Δ q' a := by
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    obtain ⟨n, hn, _⟩ := hc m hm
    refine ⟨⟨n, hn⟩, fun n' hn' => ?_⟩
    obtain ⟨m', hm', hr'⟩ := hb n' hn'
    rw [← ha m' hm' n' hn' hr']; exact h m' hm'
  · rintro ⟨⟨n, hn⟩, h⟩
    obtain ⟨m, hm, _⟩ := hb n hn
    refine ⟨⟨m, hm⟩, fun m' hm' => ?_⟩
    obtain ⟨n', hn', hr'⟩ := hc m' hm'
    rw [ha m' hm' n' hn' hr']; exact h n' hn'

/-- **Readability is cofibre constancy**, for any answer type: a question on `Γ` has a reading on `Δ`
agreeing along the relation iff members of `Γ` sharing a partner in `Δ` answer alike. -/
theorem readable_iff_cofiber_constant [Nonempty A] {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N}
    {q : M → A} :
    (∃ q' : N → A, AgreeOn Rel Γ Δ q q') ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, ∀ n ∈ Δ, Rel m n → Rel m' n → q m = q m' := by
  classical
  constructor
  · rintro ⟨q', h⟩ m hm m' hm' n hn hr hr'
    exact (h m hm n hn hr).trans (h m' hm' n hn hr').symm
  · intro h
    refine ⟨fun n => if hx : ∃ m, m ∈ Γ ∧ Rel m n then q hx.choose else Classical.arbitrary A, ?_⟩
    intro m hm n hn hr
    have hx : ∃ m, m ∈ Γ ∧ Rel m n := ⟨m, hm, hr⟩
    simp only [dif_pos hx]
    exact h m hm _ hx.choose_spec.1 n hn hr hx.choose_spec.2

/-- The Gen 9 partial-question report: a pair (applicability, body) read as N's three-valued answer. -/
def polar (app body : M → Prop) [DecidablePred app] [DecidablePred body] (m : M) : Cascade.Ans :=
  if app m then (if body m then .yes else .no) else .inapplicable

/-- Gen 9's two premises (applicability agrees; the body agrees where applicable) are exactly agreement of
the three-valued answers; so `report_of_related` is `field_eq_of_related` at the answer type `Cascade.Ans`. -/
theorem polar_agree {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N}
    {app body : M → Prop} {app' body' : N → Prop}
    [DecidablePred app] [DecidablePred body] [DecidablePred app'] [DecidablePred body']
    (happ : ∀ m ∈ Γ, ∀ n ∈ Δ, Rel m n → (app m ↔ app' n))
    (hbody : ∀ m ∈ Γ, ∀ n ∈ Δ, Rel m n → app m → (body m ↔ body' n)) :
    AgreeOn Rel Γ Δ (polar app body) (polar app' body') := by
  intro m hm n hn hr
  unfold polar
  by_cases h : app m
  · have h' : app' n := (happ m hm n hn hr).1 h
    have hb := hbody m hm n hn hr h
    by_cases hbm : body m
    · simp [h, h', hbm, hb.1 hbm]
    · have : ¬ body' n := fun x => hbm (hb.2 x)
      simp [h, h', hbm, this]
  · have h' : ¬ app' n := fun x => h ((happ m hm n hn hr).2 x)
    simp [h, h']

theorem report_of_related {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N}
    {app body : M → Prop} {app' body' : N → Prop}
    [DecidablePred app] [DecidablePred body] [DecidablePred app'] [DecidablePred body']
    (hc : Covers Rel Γ Δ) (hb : CoveredBy Rel Γ Δ)
    (happ : ∀ m ∈ Γ, ∀ n ∈ Δ, Rel m n → (app m ↔ app' n))
    (hbody : ∀ m ∈ Γ, ∀ n ∈ Δ, Rel m n → app m → (body m ↔ body' n)) :
    Field Γ (polar app body) = Field Δ (polar app' body') :=
  field_eq_of_related hc hb (polar_agree happ hbody)

end Transfer

/-! ## Part B — entry-to-exit lifting -/
section Lift
open Cascade.Relational
variable {α β : Type}

/-- **Entry-to-exit reachability**: in every fibre, each point entered from another fibre reaches each
point from which a step leaves to another fibre. -/
def EntryExit (f : α → β) (R : α → α → Prop) : Prop :=
  ∀ m m', f m = f m' → (∃ a, R a m ∧ f a ≠ f m) → (∃ c, R m' c ∧ f c ≠ f m') →
    Relation.ReflTransGen R m m'

/-- The pushed relation off the diagonal (steps between different fibres). -/
def pushOff (f : α → β) (R : α → α → Prop) (x y : β) : Prop := x ≠ y ∧ push f R x y

/-- **Entry-to-exit reachability lifts every coarse route between distinct fibres** to a fine route between
some members of the end fibres. -/
theorem lift_of_entryExit {f : α → β} {R : α → α → Prop} (h : EntryExit f R) {x y : β}
    (hxy : Relation.TransGen (pushOff f R) x y) : push f (Relation.TransGen R) x y := by
  have key : ∃ a c, f a = x ∧ f c = y ∧ Relation.TransGen R a c ∧ ∃ p, R p c ∧ f p ≠ f c := by
    induction hxy with
    | single hs =>
      obtain ⟨hne, a, c, rfl, rfl, hr⟩ := hs
      exact ⟨a, c, rfl, rfl, .single hr, a, hr, hne⟩
    | tail _ hs ih =>
      obtain ⟨a, c, ha, hc, hac, hentry⟩ := ih
      obtain ⟨hne, m', c', hm', hc', hr⟩ := hs
      have hfib : f c = f m' := hc.trans hm'.symm
      have hexit : ∃ d, R m' d ∧ f d ≠ f m' := ⟨c', hr, by rw [hc', hm']; exact fun e => hne e.symm⟩
      have hreach := h c m' hfib hentry hexit
      refine ⟨a, c', ha, hc', Relation.TransGen.tail' (hac.to_reflTransGen.trans hreach) hr,
        m', hr, ?_⟩
      rw [hm', hc']; exact hne
  obtain ⟨a, c, ha, hc, hac, _⟩ := key
  exact ⟨a, c, ha, hc, hac⟩

/-- N's fibre condition (the hypothesis of `Cascade.Abstraction.zoom_exact`, Gen 9's `FiberConnected`). -/
def FibreReach (f : α → β) (R : α → α → Prop) : Prop := ∀ u v, f u = f v → Relation.ReflTransGen R u v

/-- N's fibre condition implies entry-to-exit reachability. -/
theorem entryExit_of_fibreReach {f : α → β} {R : α → α → Prop} (h : FibreReach f R) : EntryExit f R :=
  fun m m' hf _ _ => h m m' hf

namespace Chain
/-- The directed chain `0 → 1 → 2 → 3`. -/
def R : Fin 4 → Fin 4 → Prop := fun a b => a.val + 1 = b.val
/-- Merge the two middle nodes. -/
def f : Fin 4 → Fin 3 := fun a => if a = 0 then 0 else if a = 3 then 2 else 1

theorem reach_mono {a b : Fin 4} (h : Relation.ReflTransGen R a b) : a.val ≤ b.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => have : _ + 1 = _ := hs; omega

/-- **A directed relation satisfying entry-to-exit reachability and not N's fibre condition.** -/
theorem entryExit_not_fibreReach : EntryExit f R ∧ ¬ FibreReach f R := by
  constructor
  · intro m m' hf ⟨a, ha, hna⟩ ⟨c, hc, hnc⟩
    have ha' : a.val + 1 = m.val := ha
    have hc' : m'.val + 1 = c.val := hc
    fin_cases m <;> fin_cases m' <;> simp [f] at hf
    · exact .refl
    · exact .refl
    · exact .single (by show (1 : Fin 4).val + 1 = (2 : Fin 4).val; rfl)
    · -- entry `2`, exit `1`: but `2` is entered only from `1`, in the same fibre
      exfalso
      fin_cases a <;> simp [f] at ha' hna
    · exact .refl
    · exact .refl
  · intro h
    have := reach_mono (h 2 1 (by simp [f]))
    exact absurd this (by decide)
end Chain

end Lift
end Gen9Recovery.Transfer
