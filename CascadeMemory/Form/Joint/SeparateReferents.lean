import Cascade.Assembly
import Form.Joint

/-!
# When a report on one description leaves the others alone

Split the descriptions of a joint input into a set `D` and the rest.  The conditions of `Separates` are read off the
input: no referent is a candidate on both sides; the candidates of `D` exist in every completion; and each report, each
constraint and the type content of each typing entry lies on one side.  To lie on a side is to name only its
descriptions and to read attributes and types only of their candidate referents (`JOn`, `LfOn`).  The two sides are not
alike: the completion is common, and what reads structure (a link, a route, an existence) counts as belonging to the
rest.

Then any two admissible situations mix into an admissible one, which has the references, attributes and types of the one
on `D` and is otherwise the other (`jAdm_mix`).  So a report on one side, however treated, if it leaves some situation,
changes no verdict on the other (`verdict_unchanged`).

The conditions are sufficient.  Without the respective one, the same report on one description settles a question it
left open: a shared candidate, a constraint, type content (`Examples.verdicts`), a referent that need not exist
(`Examples.verdicts_exists`).  In the leaking-pipe input the report is a link and a candidate is shared
(`Form.JointDemo.reach_determined_no`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Cascade.Form.Joint.SeparateReferents

open _root_.Form _root_.Form.Joint _root_.Form.Joint.JInput

variable {J : JInput} {D I B : Set ℕ} {st : Prop} {s s' t u : JSit}

/-- The formula reads attributes and types only of referents in `B`, and anything else only if `st`. -/
def LfOn (B : Set ℕ) (st : Prop) (φ : Lf) : Prop :=
  ∀ a ∈ φ.atoms, match a with
    | .attr _ b | .mem b _ => b ∈ B
    | _ => st

/-- The joint formula names only descriptions in `I`; the slot meanings and role conditions in it, at every choice of
candidate referents, read attributes and types only of referents in `B`; and it reads structure only if `st`. -/
def JOn (J : JInput) (I B : Set ℕ) (st : Prop) : JF → Prop
  | .tt | .ff | .disputes _ _ _ => True
  | .denotes d | .refIs d _ | .attrIs _ d _ | .member d _ => d ∈ I
  | .coref d e => d ∈ I ∧ e ∈ I
  | .route Ds Es _ => st ∧ (∀ d ∈ Ds, d ∈ I) ∧ ∀ e ∈ Es, e ∈ I
  | .exists_ _ => st
  | .slot name Ds => (∀ d ∈ Ds, d ∈ I) ∧
      ∀ args, List.Forall₂ (fun d x => some x ∈ J.candOf d) Ds args → ∀ φ ∈ J.slotLf name args, LfOn B st φ
  | .role d t φ => d ∈ I ∧ ∀ b, some b ∈ J.candOf d → ∀ ψ ∈ J.roleLf b t φ, LfOn B st ψ
  | .not p => JOn J I B st p
  | .and p q | .or p q => JOn J I B st p ∧ JOn J I B st q

/-- The claim names only descriptions in `I`, and is a link only if `st`. -/
def ClaimOn (I : Set ℕ) (st : Prop) (c : Claim) : Prop :=
  (∀ d ∈ Claim.descs c, d ∈ I) ∧ ∀ d e p, c = .link d e p → st

/-- The candidate referents of the descriptions in `D`. -/
def cand (J : JInput) (D : Set ℕ) : Set ℕ := {x | ∃ d ∈ D, some x ∈ J.candOf d}

/-- The input separates `D` from the rest.  Every clause is about the supplied lists, but for `exist`, which is about
the completions of the presentation. -/
structure Separates (J : JInput) (D : Set ℕ) : Prop where
  ref : ∀ d ∉ D, ∀ x, some x ∈ J.candOf d → x ∉ cand J D
  exist : ∀ G, J.pres.Completes G → ∀ x ∈ cand J D, J.pres.Exists G x
  rep : ∀ r ∈ J.reports, ClaimOn D False r.claim ∨ ClaimOn Dᶜ True r.claim
  cons : ∀ c ∈ J.constraints, JOn J D (cand J D) False c ∨ JOn J Dᶜ (cand J D)ᶜ True c
  typ : ∀ e ∈ J.typing, ∀ φ, J.necLf e = some φ ∨ J.suffLf e = some φ →
    (e.1 ∈ cand J D ∧ LfOn (cand J D) False φ) ∨ (e.1 ∉ cand J D ∧ LfOn (cand J D)ᶜ True φ)

/-- The two situations agree on the descriptions in `I`, on the attributes and types of the referents in `B`, and, if
`st`, on everything else; the descriptions in `I` refer to candidates in `B`. -/
structure Agree (J : JInput) (I B : Set ℕ) (st : Prop) (t u : JSit) : Prop where
  ref : ∀ d ∈ I, t.ref d = u.ref d
  dom : ∀ d ∈ I, ∀ x, u.ref d = some x → some x ∈ J.candOf d ∧ x ∈ B
  attr : ∀ b ∈ B, ∀ a, t.v.attr a b = u.v.attr a b
  mem : ∀ b ∈ B, ∀ T, t.v.mem b T = u.v.mem b T
  rest : st → t.G = u.G ∧ t.v.prop = u.v.prop ∧ t.v.slot = u.v.slot

theorem Agree.lf (h : Agree J I B st t u) {φ : Lf} (hφ : LfOn B st φ) :
    φ.holds J.pres t.G t.v ↔ φ.holds J.pres u.G u.v := by
  induction φ with
  | tt | ff => rfl
  | atom a =>
    have ha := hφ a (by simp [Lf.atoms])
    cases a <;> simp only at ha <;> simp only [Lf.holds, Pres.AHolds]
    case attr => rw [h.attr _ ha]
    case mem => rw [h.mem _ ha]
    all_goals simp only [h.rest ha]
  | not p ih => exact not_congr (ih hφ)
  | and p q ih₁ ih₂ =>
    exact and_congr (ih₁ fun a ha => hφ a (by simp [Lf.atoms, ha]))
      (ih₂ fun a ha => hφ a (by simp [Lf.atoms, ha]))
  | or p q ih₁ ih₂ =>
    exact or_congr (ih₁ fun a ha => hφ a (by simp [Lf.atoms, ha]))
      (ih₂ fun a ha => hφ a (by simp [Lf.atoms, ha]))

theorem Agree.jholds (h : Agree J I B st t u) {φ : JF} (hφ : JOn J I B st φ) : J.jholds t φ ↔ J.jholds u φ := by
  unfold JInput.jholds
  induction φ with
  | tt | ff | disputes => rfl
  | denotes d | refIs d => simp only [jholdsS, h.ref d hφ]
  | coref d e => simp only [jholdsS, h.ref d hφ.1, h.ref e hφ.2]
  | attrIs a d =>
    simp only [jholdsS, h.ref d hφ]
    exact exists_congr fun b => and_congr_right fun hb => by rw [h.attr b (h.dom d hφ b hb).2]
  | member d T =>
    simp only [jholdsS, h.ref d hφ]
    exact exists_congr fun b => and_congr_right fun hb => by rw [h.mem b (h.dom d hφ b hb).2]
  | route Ds Es =>
    simp only [jholdsS, (h.rest hφ.1).1, List.filterMap_congr fun d hd => h.ref d (hφ.2.1 d hd),
      List.filterMap_congr fun d hd => h.ref d (hφ.2.2 d hd)]
  | exists_ => simp only [jholdsS, (h.rest hφ).1]
  | slot name Ds =>
    have e : ∀ Ds : List ℕ, (∀ d ∈ Ds, d ∈ I) → Ds.mapM t.ref = Ds.mapM u.ref ∧
        ∀ args, Ds.mapM u.ref = some args → List.Forall₂ (fun d x => some x ∈ J.candOf d) Ds args := by
      intro Ds hD
      induction Ds with
      | nil => simp
      | cons d Ds ih =>
        obtain ⟨hd, hD⟩ := List.forall_mem_cons.1 hD
        refine ⟨by simp [List.mapM_cons, h.ref d hd, (ih hD).1], fun args ha => ?_⟩
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at ha
        obtain ⟨x, hx, xs, hxs, rfl⟩ := ha
        exact .cons (h.dom d hd x hx).1 ((ih hD).2 xs hxs)
    simp only [jholdsS, (e Ds hφ.1).1]
    cases ha : Ds.mapM u.ref with
    | none => rfl
    | some args => exact exists_congr fun φ => and_congr_right fun he => h.lf (hφ.2 args ((e Ds hφ.1).2 args ha) φ he)
  | role d T φ =>
    simp only [jholdsS, h.ref d hφ.1]
    exact exists_congr fun b => and_congr_right fun hb => exists_congr fun ψ => and_congr_right fun he =>
      h.lf (hφ.2 b (h.dom d hφ.1 b hb).1 ψ he)
  | not p ih => exact not_congr (ih hφ)
  | and p q ih₁ ih₂ => exact and_congr (ih₁ hφ.1) (ih₂ hφ.2)
  | or p q ih₁ ih₂ => exact or_congr (ih₁ hφ.1) (ih₂ hφ.2)

theorem Agree.report (h : Agree J I B st t u) {r : JReport} (hr : ClaimOn I st r.claim) :
    J.reportOK t r ↔ J.reportOK u r := by
  obtain ⟨hd, hl⟩ := hr
  have den : claimDen t r.claim ↔ claimDen u r.claim := forall₂_congr fun d hd' => by rw [h.ref d (hd d hd')]
  have body : J.claimBody t r.claim ↔ J.claimBody u r.claim := by
    cases hc : r.claim <;> simp only [hc, Claim.descs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hd
    case attr d a val =>
      simp only [claimBody, h.ref d hd]
      exact forall₂_congr fun b hb => by rw [h.attr b (h.dom d hd b hb).2]
    case cls d T val =>
      simp only [claimBody, h.ref d hd]
      exact forall₂_congr fun b hb => by rw [h.mem b (h.dom d hd b hb).2]
    case link d e p => simp only [claimBody, h.ref d hd.1, h.ref e hd.2, (h.rest (hl d e p hc)).1]
    case ident d e p => simp only [claimBody, h.ref d hd.1, h.ref e hd.2]
  unfold reportOK
  split
  · exact and_congr den body
  · exact body
  all_goals rfl

open Classical in
/-- The situation `s`, with the descriptions in `D` referring as in `s'` and their candidate referents having the
attributes and types they have in `s'`.  The completion is that of `s`. -/
noncomputable def mix (J : JInput) (D : Set ℕ) (s s' : JSit) : JSit where
  ref d := if d ∈ D then s'.ref d else s.ref d
  G := s.G
  v := { s.v with
    attr := fun a b => if b ∈ cand J D then s'.v.attr a b else s.v.attr a b
    mem := fun b t => if b ∈ cand J D then s'.v.mem b t else s.v.mem b t }

theorem agree_mix (hs' : J.JAdm s') : Agree J D (cand J D) False (mix J D s s') s' where
  ref _ hd := if_pos hd
  dom d hd _ hx := ⟨hx ▸ hs'.dom d, d, hd, hx ▸ hs'.dom d⟩
  attr _ hb _ := if_pos hb
  mem _ hb _ := if_pos hb
  rest := False.elim

theorem agree_mix_compl (h : Separates J D) (hs : J.JAdm s) : Agree J Dᶜ (cand J D)ᶜ True (mix J D s s') s where
  ref _ hd := if_neg hd
  dom d hd x hx := ⟨hx ▸ hs.dom d, h.ref d hd x (hx ▸ hs.dom d)⟩
  attr _ hb _ := if_neg hb
  mem _ hb _ := if_neg hb
  rest _ := ⟨rfl, rfl, rfl⟩

theorem jAdm_mix (h : Separates J D) (hs : J.JAdm s) (hs' : J.JAdm s') : J.JAdm (mix J D s s') := by
  have h₁ : Agree J D (cand J D) False (mix J D s s') s' := agree_mix hs'
  have h₂ : Agree J Dᶜ (cand J D)ᶜ True (mix J D s s') s := agree_mix_compl h hs
  have hm (b : ℕ) : (∀ T, (mix J D s s').v.mem b T = s'.v.mem b T) ∨ ∀ T, (mix J D s s').v.mem b T = s.v.mem b T :=
    (em (b ∈ cand J D)).imp (h₁.mem b) (h₂.mem b)
  refine ⟨fun d => ?_, fun d x hx => ?_, hs.comp,
    fun r hr => (h.rep r hr).elim (fun H => (h₁.report H).2 (hs'.rep r hr)) fun H => (h₂.report H).2 (hs.rep r hr),
    fun c hc => (h.cons c hc).elim (fun H => (h₁.jholds H).2 (hs'.cons c hc)) fun H => (h₂.jholds H).2 (hs.cons c hc),
    fun e he n hn => ?_, fun e he f hf => ?_, fun e he e' he' hb hne hx => ?_, fun e he e' he' hb hg => ?_⟩
  · by_cases hd : d ∈ D
    · exact h₁.ref d hd ▸ hs'.dom d
    · exact h₂.ref d hd ▸ hs.dom d
  · by_cases hd : d ∈ D
    · exact h.exist _ hs.comp x (h₁.dom d hd x (h₁.ref d hd ▸ hx)).2
    · exact hs.exist d x (h₂.ref d hd ▸ hx)
  · rcases h.typ e he n (.inl hn) with ⟨hb, H⟩ | ⟨hb, H⟩
    · rw [h₁.mem _ hb, h₁.lf H]; exact hs'.typ.1 e he n hn
    · rw [h₂.mem _ hb, h₂.lf H]; exact hs.typ.1 e he n hn
  · rcases h.typ e he f (.inr hf) with ⟨hb, H⟩ | ⟨hb, H⟩
    · rw [h₁.mem _ hb, h₁.lf H]; exact hs'.typ.2.1 e he f hf
    · rw [h₂.mem _ hb, h₂.lf H]; exact hs.typ.2.1 e he f hf
  · rcases hm e.1 with H | H
    · rw [← hb, H, H, hb]; simpa only [hb] using hs'.typ.2.2.1 e he e' he' hb hne hx
    · rw [← hb, H, H, hb]; simpa only [hb] using hs.typ.2.2.1 e he e' he' hb hne hx
  · rcases hm e.1 with H | H
    · rw [← hb, H, H]; simpa only [hb] using hs'.typ.2.2.2 e he e' he' hb hg
    · rw [← hb, H, H]; simpa only [hb] using hs.typ.2.2.2 e he e' he' hb hg

theorem verdict_unchanged (h : Separates J D) {r : JReport} {q : JQ}
    (hrq : (ClaimOn D False r.claim ∧ JOn J Dᶜ (cand J D)ᶜ True q.pre ∧ JOn J Dᶜ (cand J D)ᶜ True q.body) ∨
      (ClaimOn Dᶜ True r.claim ∧ JOn J D (cand J D) False q.pre ∧ JOn J D (cand J D) False q.body))
    (hne : ∃ s, J.JAdm s ∧ J.reportOK s r) :
    ({ J with reports := r :: J.reports } : JInput).jVerdict q = J.jVerdict q := by
  classical
  set J' : JInput := { J with reports := r :: J.reports }
  have hholds (s : JSit) (φ : JF) : J'.jholds s φ ↔ J.jholds s φ := J.jholds_congr (J' := J') rfl rfl rfl s φ
  have hadm (s : JSit) : J'.JAdm s ↔ J.JAdm s ∧ J.reportOK s r :=
    ⟨fun H => ⟨⟨H.dom, H.exist, H.comp, fun r' hr' => H.rep r' (.tail _ hr'), fun c hc => (hholds s c).1 (H.cons c hc),
        H.typ⟩, H.rep r (.head _)⟩,
      fun ⟨H, H'⟩ => ⟨H.dom, H.exist, H.comp, fun r' hr' => (List.mem_cons.1 hr').elim (fun e => e ▸ H') (H.rep r'),
        fun c hc => (hholds s c).2 (H.cons c hc), H.typ⟩⟩
  have hans (s : JSit) : J'.jAns s q = J.jAns s q := if_congr (hholds s _) (if_congr (hholds s _) rfl rfl) rfl
  have key (a : Cascade.Ans) : J'.JPossible q a ↔ J.JPossible q a := by
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, ((hadm s).1 hs).1, (hans s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨s', hs', hr⟩ := hne
      rcases hrq with ⟨H, hp, hb⟩ | ⟨H, hp, hb⟩
      · refine ⟨mix J D s s', (hadm _).2 ⟨jAdm_mix h hs hs', ((agree_mix hs').report H).2 hr⟩, (hans _).trans ?_⟩
        exact if_congr ((agree_mix_compl h hs).jholds hp) (if_congr ((agree_mix_compl h hs).jholds hb) rfl rfl) rfl
      · refine ⟨mix J D s' s, (hadm _).2 ⟨jAdm_mix h hs' hs, ((agree_mix_compl h hs').report H).2 hr⟩,
          (hans _).trans ?_⟩
        exact if_congr ((agree_mix hs).jholds hp) (if_congr ((agree_mix hs).jholds hb) rfl rfl) rfl
  unfold jVerdict
  congr 2 <;> exact decide_eq_decide.2 (key _)

/-! Description `0` is reported to have attribute `0`; does description `1` have it? -/
namespace Examples

/-- Two pieces, `1` and `2`. -/
def P : Pres := ⟨[1, 2], [], [], [], [], [], [], []⟩

def base (p : Policy) : JInput where
  pres := P
  nDesc := 2
  cands := [[some 1], [some 2]]
  reports := [⟨0, .attr 0 0 true⟩]
  policy := [(0, p)]

def q : JQ := ⟨.tt, .attrIs 0 1 true⟩

/-- Both descriptions may refer to piece `1`. -/
def shared (p : Policy) : JInput := { base p with cands := [[some 1], [some 1]] }

/-- A constraint links the two attributes. -/
def constrained (p : Policy) : JInput := { base p with constraints := [.or (.attrIs 0 0 false) (.attrIs 0 1 true)] }

/-- Type content of `1` links the attributes of the two pieces. -/
def lawful (p : Policy) : JInput := { base p with
  interp := ⟨[⟨"T", [], [], []⟩], [], []⟩
  tdefs := [⟨"T", .atom (.attr 0 (.ext 2)), .atom (.attr 0 .bearer)⟩]
  typing := [(1, "T", [])] }

theorem separates_base (p : Policy) : Separates (base p) {0} where
  ref d hd x hx := by
    rintro ⟨_, rfl, h⟩
    obtain rfl : x = 1 := by simpa [candOf, base] using h
    rcases d with _ | _ | d
    · exact hd rfl
    · simp [candOf, base] at hx
    · simp [candOf, base] at hx
  exist G hG x := by
    rintro ⟨_, rfl, h⟩
    obtain rfl : x = 1 := by simpa [candOf, base] using h
    exact hG.pres 1 (by simp [base, P]) (by simp [base, P])
  rep r hr := by
    obtain rfl : r = ⟨0, .attr 0 0 true⟩ := by simpa [base] using hr
    exact .inl ⟨by simp [Claim.descs], by simp⟩
  cons := by simp [base]
  typ := by simp [base]

theorem verdicts :
    (base .strict).jVerdict q = .underdetermined ⟨true, true, false⟩ ∧
      ∀ J ∈ [shared, constrained, lawful], (J .record).jVerdict q = .underdetermined ⟨true, true, false⟩ ∧
        (J .strict).jVerdict q = .determined .yes := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨((base _).jointAsk_eq (by decide)).symm,
    ⟨((shared _).jointAsk_eq (by decide)).symm, ((shared _).jointAsk_eq (by decide)).symm⟩,
    ⟨((constrained _).jointAsk_eq (by decide)).symm, ((constrained _).jointAsk_eq (by decide)).symm⟩,
    ⟨((lawful _).jointAsk_eq (by decide)).symm, ((lawful _).jointAsk_eq (by decide)).symm⟩⟩

/-- Piece `1` may be missing, and description `0` may refer to nothing. -/
def unsettled (p : Policy) : JInput :=
  { base p with pres := { P with unsettled := [1] }, cands := [[some 1, none], [some 2]] }

theorem verdicts_exists :
    (unsettled .record).jVerdict ⟨.tt, .exists_ 1⟩ = .underdetermined ⟨true, true, false⟩ ∧
      (unsettled .strict).jVerdict ⟨.tt, .exists_ 1⟩ = .determined .yes :=
  ⟨((unsettled _).jointAsk_eq (by decide)).symm, ((unsettled _).jointAsk_eq (by decide)).symm⟩

end Examples

end Cascade.Form.Joint.SeparateReferents
