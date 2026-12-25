import CascadeMemory.Reference.Identity.CandidateGrowth
import Form.Distance
import Form.JointPotential

/-!
# Global contract fidelity is decidable

Global fidelity quantifies over all argument lists.  Meanings and contracts read finitely many argument positions, and
an undeclared referent has no leaf in any completion, so only the free attribute and membership values tell apart two
referents that nothing names.  A violation therefore moves to a list of bounded length whose entries are named or come
from a bounded stock of fresh numbers, and `globallyFaithfulB` tries these lists (`globallyFaithfulB_iff`, for a
structurally sound presentation).
-/

set_option autoImplicit false

namespace Cascade.Form.Joint
open _root_.Form _root_.Form.Joint _root_.Form.Joint.JInput
open Cascade.Reference.Identity.CandidateGrowth (exists_perm_lt)

variable (J : JInput)

/-- The referent whose free value an atom reads. -/
def bearers : Atom → List ℕ
  | .attr _ b => [b]
  | .mem b _ => [b]
  | _ => []

/-- The terms of the supplied meanings and contracts. -/
def slotTerms : List Arg :=
  J.meanings.flatMap (·.body.terms) ++ J.contracts.flatMap fun K => K.lo.terms ++ K.hi.terms

/-- A number above every referent that is declared or named by a meaning, a contract or an admission condition. -/
def nameBound : ℕ :=
  (J.pres.refs ++ (slotTerms J).filterMap Arg.extOf ++
    J.refChoices.flatMap fun l => (J.potLf (rhoOf l) ⟨.tt, .tt⟩).atoms.flatMap bearers).toFinset.sup id + 1

/-- A number above every argument position that a meaning or a contract reads. -/
def argBound : ℕ :=
  ((slotTerms J).map fun | .arg i => i | .ext _ => 0).toFinset.sup id + 1

/-- The argument lists of length at most `argBound J` over the numbers below `nameBound J + argBound J`. -/
def auditArgs : List (List ℕ) :=
  (List.range (argBound J + 1)).flatMap fun n =>
    (List.replicate n (List.range (nameBound J + argBound J))).sections

/-- No potentially admitted situation makes a supplied meaning leave its contract at an argument list of
`auditArgs J`. -/
def globallyFaithfulB : Bool :=
  J.refChoices.all fun l => J.contracts.all fun K => (auditArgs J).all fun args =>
    !J.pres.sat (.and (J.potLf (rhoOf l) ⟨.tt, .tt⟩) (J.badLf (K.name, args)))

variable {J}

theorem mem_auditArgs {args : List ℕ} :
    args ∈ auditArgs J ↔ args.length ≤ argBound J ∧ ∀ b ∈ args, b < nameBound J + argBound J := by
  simp only [auditArgs, List.mem_flatMap, List.mem_range, List.mem_sections, Nat.lt_succ_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨by simpa using h.length_eq.trans_le (by simpa using hn), fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    simpa using (List.forall₂_iff_get.1 h).2 i hi (h.length_eq ▸ hi)
  · rintro ⟨hn, h⟩
    refine ⟨_, hn, List.forall₂_iff_get.2 ⟨by simp, fun i hi _ => ?_⟩⟩
    simpa using h _ (List.getElem_mem hi)

/-- The valuation read through a renaming of the referents. -/
def renameVal (σ : Equiv.Perm ℕ) (v : Val) : Val :=
  { v with attr := fun a b => v.attr a (σ.symm b), mem := fun b t => v.mem (σ.symm b) t }

theorem ans_map {P : Pres} (hs : P.struct = true) {G : Comp} (hG : P.Completes G) {σ : Equiv.Perm ℕ}
    (hσ : ∀ b ∈ P.refs, σ b = b) (S T : List ℕ) (ℓ : ℕ) : P.Ans G (S.map σ) (T.map σ) ℓ ↔ P.Ans G S T ℓ := by
  have key (S : List ℕ) (a : ℕ) (ha : a ∈ G.leaves) :
      (∃ x ∈ S.map σ, P.den G x a) ↔ ∃ x ∈ S, P.den G x a := by
    simp only [List.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun x => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · rwa [σ.injective (hσ _ (P.den_mem_refs hs hG ha h))] at h
    · rwa [hσ _ (P.den_mem_refs hs hG ha h)]
  exact RouteP.congr_on hG.edges (key S) (key T)

theorem exists_map {P : Pres} (hs : P.struct = true) {G : Comp} (hG : P.Completes G) {σ : Equiv.Perm ℕ}
    (hσ : ∀ b ∈ P.refs, σ b = b) (x : ℕ) : P.Exists G (σ x) ↔ P.Exists G x := by
  refine exists_congr fun a => and_congr_right fun ha => ⟨fun h => ?_, fun h => ?_⟩
  · rwa [σ.injective (hσ _ (P.den_mem_refs hs hG ha h))] at h
  · rwa [hσ _ (P.den_mem_refs hs hG ha h)]

theorem mapM_map {α : Type} {f g : α → Option ℕ} {σ : ℕ → ℕ} (S : List α) (h : ∀ t ∈ S, g t = (f t).map σ) :
    S.mapM g = (S.mapM f).map (List.map σ) := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [List.mapM_cons, h a (by simp), ih fun t ht => h t (by simp [ht])]
    cases f a <;> cases S.mapM f <;> rfl

theorem inst_rename {P : Pres} (hs : P.struct = true) {G : Comp} (hG : P.Completes G) {σ : Equiv.Perm ℕ}
    (hσ : ∀ b ∈ P.refs, σ b = b) (v : Val) {α : Type} {f g : α → Option ℕ} (φ : SF α)
    (h : ∀ t ∈ φ.terms, g t = (f t).map σ) :
    Option.Rel (fun ψ ψ' : Lf => ψ.holds P G v ↔ ψ'.holds P G (renameVal σ v)) (φ.inst f) (φ.inst g) := by
  induction φ with
  | tt => exact .some .rfl
  | ff => exact .some .rfl
  | atom a =>
    cases a with
    | route S T ℓ =>
      simp only [SF.inst, SAtom.inst, mapM_map S fun t ht => h t (by simp [SF.terms, SAtom.terms, ht]),
        mapM_map T fun t ht => h t (by simp [SF.terms, SAtom.terms, ht])]
      cases S.mapM f <;> cases T.mapM f <;> first | exact .none | exact .some (ans_map hs hG hσ ..).symm
    | ex t =>
      simp only [SF.inst, SAtom.inst, h t (by simp [SF.terms, SAtom.terms])]
      cases f t <;> first | exact .none | exact .some (exists_map hs hG hσ _).symm
    | attr a t =>
      simp only [SF.inst, SAtom.inst, h t (by simp [SF.terms, SAtom.terms])]
      cases f t <;> first | exact .none | exact .some (by simp [Lf.holds, Pres.AHolds, renameVal])
    | mem t ty =>
      simp only [SF.inst, SAtom.inst, h t (by simp [SF.terms, SAtom.terms])]
      cases f t <;> first | exact .none | exact .some (by simp [Lf.holds, Pres.AHolds, renameVal])
  | not p ih =>
    have := ih h
    simp only [SF.inst]
    revert this; cases p.inst f <;> cases p.inst g <;> rintro (h | _) <;>
      first | exact .none | exact .some (not_congr h)
  | and p q ihp ihq =>
    have hp := ihp fun t ht => h t (by simp [SF.terms, ht])
    have hq := ihq fun t ht => h t (by simp [SF.terms, ht])
    simp only [SF.inst]
    revert hp hq
    cases p.inst f <;> cases p.inst g <;> cases q.inst f <;> cases q.inst g <;> rintro (h | _) (h' | _) <;>
      first | exact .none | exact .some (and_congr h h')
  | or p q ihp ihq =>
    have hp := ihp fun t ht => h t (by simp [SF.terms, ht])
    have hq := ihq fun t ht => h t (by simp [SF.terms, ht])
    simp only [SF.inst]
    revert hp hq
    cases p.inst f <;> cases p.inst g <;> cases q.inst f <;> cases q.inst g <;> rintro (h | _) (h' | _) <;>
      first | exact .none | exact .some (or_congr h h')

theorem globallyFaithfulB_iff (hs : J.pres.struct = true) : globallyFaithfulB J = true ↔ J.GloballyFaithful := by
  have lt_name {b : ℕ} {L : List ℕ} (h : b ∈ L) : b < L.toFinset.sup id + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.2 h))
  simp only [globallyFaithfulB, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, J.pres.sat_iff hs, Lf.holds]
  constructor
  · intro h s hp n args lo hi hc
    by_contra hbad
    obtain ⟨ρ, G, v⟩ := s
    obtain ⟨hρ, hG, hv⟩ := (J.potential_iff_lf ρ G v ⟨.tt, .tt⟩).1 hp
    obtain ⟨hl, hr⟩ := J.rho_mem hρ
    obtain ⟨K, hK, rfl⟩ : ∃ K ∈ J.contracts, K.name = n := by
      unfold contractLf contractOf at hc
      split at hc
      · next K e => exact ⟨K, List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
      · cases hc
    obtain ⟨σ, hσ, hσl⟩ := exists_perm_lt (nameBound J) (args.take (argBound J))
    have hrefs : ∀ b ∈ J.pres.refs, σ b = b := fun b hb => hσ b (lt_name (by simp [hb]))
    let args' := (args.take (argBound J)).map σ
    have term {t : Arg} (ht : t ∈ slotTerms J) : argF args' t = (argF args t).map σ := by
      cases t with
      | arg i =>
        have : i < argBound J := lt_name (List.mem_map.2 ⟨_, ht, rfl⟩)
        simp [args', argF, this]
      | ext x =>
        have : σ x = x := hσ x (lt_name (by
          simp only [List.mem_append, List.mem_filterMap]; exact .inl (.inr ⟨_, ht, rfl⟩)))
        simp [argF, this]
    have inst {φ : SF Arg} (hφ : ∀ t ∈ φ.terms, t ∈ slotTerms J) :=
      inst_rename hs hG hrefs v φ fun t ht => term (hφ t ht)
    have hargs : args' ∈ auditArgs J := mem_auditArgs.2 ⟨by simp [args'], fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      exact (hσl x hx).trans_le (by simp)⟩
    refine h _ hl K hK args' hargs ⟨G, renameVal σ v, hG, ?_, ?_⟩
    · rw [hr]
      rw [Lf.holds_iff_eval] at hv ⊢
      rw [← hv]
      refine Lf.eval_congr _ fun a ha => ?_
      have hb : ∀ b ∈ bearers a, σ.symm b = b := fun b hb => (σ.symm_apply_eq).2 (hσ b (lt_name (by
        simp only [List.mem_append, List.mem_flatMap]
        exact .inr ⟨_, hl, a, by rwa [hr], hb⟩))).symm
      rw [Bool.eq_iff_iff, Pres.truth_iff, Pres.truth_iff]
      cases a <;> simp_all [Pres.AHolds, renameVal, bearers]
    · rw [J.badLf_holds ρ]
      have slot : J.slotSem ⟨ρ, G, v⟩ K.name args ↔ J.slotSem ⟨ρ, G, renameVal σ v⟩ K.name args' := by
        unfold slotSem slotLf
        cases hm : J.meaningOf K.name with
        | none => simp
        | some φ =>
          have hφ : ∀ t ∈ φ.terms, t ∈ slotTerms J := fun t ht => by
            unfold meaningOf at hm
            obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.1 hm
            simp only [slotTerms, List.mem_append, List.mem_flatMap]
            exact .inl ⟨m, List.mem_of_find?_eq_some e, ht⟩
          have := inst hφ
          revert this
          simp only [Option.bind_some]
          cases φ.inst (argF args) <;> cases φ.inst (argF args') <;> rintro (h | _) <;> simp_all
      unfold contractLf at hc ⊢
      cases e : J.contractOf K.name with
      | none => simp [e] at hc
      | some C =>
        have hC := List.mem_of_find?_eq_some e
        have mem {t : Arg} (ht : t ∈ C.lo.terms ++ C.hi.terms) : t ∈ slotTerms J := by
          simp only [slotTerms, List.mem_append (s := J.meanings.flatMap _), List.mem_flatMap]
          exact .inr ⟨C, hC, ht⟩
        have h1 := inst (φ := C.lo) fun t ht => mem (by simp [ht])
        have h2 := inst (φ := C.hi) fun t ht => mem (by simp [ht])
        revert h1 h2 hc
        simp only [e]
        cases C.lo.inst (argF args) <;> cases C.lo.inst (argF args') <;> cases C.hi.inst (argF args) <;>
          cases C.hi.inst (argF args') <;> rintro hc (h1 | _) (h2 | _) <;> simp_all
  · rintro h l hl K - args - ⟨G, v, hG, hp, hb⟩
    obtain ⟨lo, hi, hc, hn⟩ := (J.badLf_holds (rhoOf l) G v _).1 hb
    exact hn (h ⟨rhoOf l, G, v⟩ ((J.potential_iff_lf _ G v ⟨.tt, .tt⟩).2 ⟨J.rhoOf_dom hl, hG, hp⟩) _ _ _ _ hc)

end Cascade.Form.Joint
