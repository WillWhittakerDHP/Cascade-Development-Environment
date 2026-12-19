/- Exact declaration excerpts from BookIIQ.Lang, BookIIR.Relevance and CriticR.R04. Import scaffolding adapted to the adopted foundation. -/

import Form.Witness
import Form.Identity

namespace BookIIAttachment
abbrev LVal := Nat → Nat → Bool
end BookIIAttachment

namespace BookIIQ
open Form Form.Pres BookIIAttachment

/-- One-portion formulas. -/
inductive LF where
  | tt
  | ff
  | feat (a : Nat)
  | under (y : Nat)
  | inFrom (s : Nat)
  | not (p : LF)
  | and (p q : LF)
  | or (p q : LF)
  deriving DecidableEq, Repr

namespace LF

/-- Meaning at portion `ℓ` of situation `(G, w)`. -/
def holds (P : Pres) (G : Comp) (w : LVal) (ℓ : Nat) : LF → Prop
  | tt => True
  | ff => False
  | feat a => w a ℓ = true
  | under y => P.den G y ℓ
  | inFrom s => ∃ f ∈ G.E, P.den G s f.1 ∧ f.2 = ℓ
  | not p => ¬ holds P G w ℓ p
  | and p q => holds P G w ℓ p ∧ holds P G w ℓ q
  | or p q => holds P G w ℓ p ∨ holds P G w ℓ q

/-- No incidence atom: the formula reads features and placement only. -/
def edgeFree : LF → Bool
  | inFrom _ => false
  | not p => edgeFree p
  | and p q => edgeFree p && edgeFree q
  | or p q => edgeFree p && edgeFree q
  | _ => true

/-- The holders a formula names. -/
def names : LF → List Nat
  | under y => [y]
  | inFrom s => [s]
  | not p => names p
  | and p q => names p ++ names q
  | or p q => names p ++ names q
  | _ => []

end LF

/-- Quantified organizational claims. -/
inductive QF where
  | tt
  | ff
  | route (S T : List Nat) (ℓ : Nat)
  | ex (x : Nat)
  | exs (x : Nat) (ψ : LF)
  | alls (x : Nat) (ψ : LF)
  | not (p : QF)
  | and (p q : QF)
  | or (p q : QF)
  deriving DecidableEq, Repr

namespace QF

/-- **The independent meaning** of a claim in one situation.  Nothing here is a procedure. -/
def holds (P : Pres) (G : Comp) (w : LVal) : QF → Prop
  | tt => True
  | ff => False
  | route S T ℓ => P.Ans G S T ℓ
  | ex x => P.Exists G x
  | exs x ψ => ∃ ℓ ∈ G.leaves, P.den G x ℓ ∧ ψ.holds P G w ℓ
  | alls x ψ => ∀ ℓ ∈ G.leaves, P.den G x ℓ → ψ.holds P G w ℓ
  | not p => ¬ holds P G w p
  | and p q => holds P G w p ∧ holds P G w q
  | or p q => holds P G w p ∨ holds P G w q

/-- Every local formula of the claim is incidence-free. -/
def edgeFree : QF → Bool
  | exs _ ψ => ψ.edgeFree
  | alls _ ψ => ψ.edgeFree
  | not p => edgeFree p
  | and p q => edgeFree p && edgeFree q
  | or p q => edgeFree p && edgeFree q
  | _ => true

/-- No route atom (routes are read by Book I's edge machinery). -/
def routeFree : QF → Bool
  | route .. => false
  | not p => routeFree p
  | and p q => routeFree p && routeFree q
  | or p q => routeFree p && routeFree q
  | _ => true

/-- The holders a claim names. -/
def names : QF → List Nat
  | route S T _ => S ++ T
  | ex x => [x]
  | exs x ψ => x :: ψ.names
  | alls x ψ => x :: ψ.names
  | not p => names p
  | and p q => names p ++ names q
  | or p q => names p ++ names q
  | _ => []

end QF
end BookIIQ

namespace BookIIR
open Form Form.Pres BookIIAttachment BookIIQ

-- The one-holder presentation (`2` an open, settled run) is the adopted `Form.Pres.OneHolder.P`.

def Gr : Comp := ⟨[100], fun a => if a = 100 then some 2 else none, []⟩
/-- `100` leaks and is a landing. -/
def wr1 : LVal := fun a ℓ => (a == 30 || a == 31) && ℓ == 100
/-- `100` leaks only. -/
def wr2 : LVal := fun a ℓ => a == 30 && ℓ == 100

theorem Gr_completes : OneHolder.P.Completes Gr := (OneHolder.P.completesB_iff _).1 (by decide)

theorem oneHolder_ups (h : Nat) : OneHolder.P.ups h = [h] := rfl

/-- Add `ℓ'` as a copy of the portion `ℓ`: same owner, same features, no connections. -/
def dupC (G : Comp) (ℓ ℓ' : Nat) : Comp :=
  ⟨ℓ' :: G.leaves, fun b => if b = ℓ' then G.owner ℓ else G.owner b, G.E⟩

def dupW (w : LVal) (ℓ ℓ' : Nat) : LVal := fun a b => if b = ℓ' then w a ℓ else w a b

section Dup
variable {P : Pres} {G : Comp} {w : LVal} {ℓ ℓ' : Nat}

theorem dup_den_old {x b : Nat} (hb : b ≠ ℓ') : P.den (dupC G ℓ ℓ') x b ↔ P.den G x b := by
  simp [den, dupC, hb]

theorem dup_den_new {x : Nat} : P.den (dupC G ℓ ℓ') x ℓ' ↔ P.den G x ℓ := by
  simp [den, dupC]

theorem dup_lf_old {b : Nat} (hb : b ≠ ℓ') :
    ∀ ψ : LF, ψ.edgeFree = true → (ψ.holds P (dupC G ℓ ℓ') (dupW w ℓ ℓ') b ↔ ψ.holds P G w b)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .feat a, _ => by simp [LF.holds, dupW, hb]
  | .under y, _ => dup_den_old hb
  | .inFrom _, he => by simp [LF.edgeFree] at he
  | .not p, he => by simp only [LF.holds]; rw [dup_lf_old hb p (by simpa [LF.edgeFree] using he)]
  | .and p q, he => by
    simp only [LF.edgeFree, Bool.and_eq_true] at he
    simp only [LF.holds]; rw [dup_lf_old hb p he.1, dup_lf_old hb q he.2]
  | .or p q, he => by
    simp only [LF.edgeFree, Bool.and_eq_true] at he
    simp only [LF.holds]; rw [dup_lf_old hb p he.1, dup_lf_old hb q he.2]

theorem dup_lf_new :
    ∀ ψ : LF, ψ.edgeFree = true → (ψ.holds P (dupC G ℓ ℓ') (dupW w ℓ ℓ') ℓ' ↔ ψ.holds P G w ℓ)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .feat a, _ => by simp [LF.holds, dupW]
  | .under y, _ => dup_den_new
  | .inFrom _, he => by simp [LF.edgeFree] at he
  | .not p, he => by simp only [LF.holds]; rw [dup_lf_new p (by simpa [LF.edgeFree] using he)]
  | .and p q, he => by
    simp only [LF.edgeFree, Bool.and_eq_true] at he
    simp only [LF.holds]; rw [dup_lf_new p he.1, dup_lf_new q he.2]
  | .or p q, he => by
    simp only [LF.edgeFree, Bool.and_eq_true] at he
    simp only [LF.holds]; rw [dup_lf_new p he.1, dup_lf_new q he.2]

/-- **Duplication invariance**: no incidence- and route-free claim distinguishes a situation from
the one with an extra copy of one of its portions. -/
theorem dup_invariant (hℓ : ℓ ∈ G.leaves) (hℓ' : ℓ' ∉ G.leaves) :
    ∀ χ : QF, χ.edgeFree = true → χ.routeFree = true →
      (χ.holds P (dupC G ℓ ℓ') (dupW w ℓ ℓ') ↔ χ.holds P G w)
  | .tt, _, _ => Iff.rfl
  | .ff, _, _ => Iff.rfl
  | .route .., _, hr => by simp [QF.routeFree] at hr
  | .ex x, _, _ => by
    simp only [QF.holds, Pres.Exists, dupC, List.mem_cons]
    constructor
    · rintro ⟨b, rfl | hb, hd⟩
      · exact ⟨ℓ, hℓ, dup_den_new.1 hd⟩
      · have hne : b ≠ ℓ' := fun e => hℓ' (e ▸ hb)
        exact ⟨b, hb, (dup_den_old hne).1 hd⟩
    · rintro ⟨b, hb, hd⟩
      have hne : b ≠ ℓ' := fun e => hℓ' (e ▸ hb)
      exact ⟨b, Or.inr hb, (dup_den_old hne).2 hd⟩
  | .exs x ψ, he, _ => by
    simp only [QF.edgeFree] at he
    simp only [QF.holds, dupC, List.mem_cons]
    constructor
    · rintro ⟨b, rfl | hb, hd, H⟩
      · exact ⟨ℓ, hℓ, dup_den_new.1 hd, (dup_lf_new ψ he).1 H⟩
      · have hne : b ≠ ℓ' := fun e => hℓ' (e ▸ hb)
        exact ⟨b, hb, (dup_den_old hne).1 hd, (dup_lf_old hne ψ he).1 H⟩
    · rintro ⟨b, hb, hd, H⟩
      have hne : b ≠ ℓ' := fun e => hℓ' (e ▸ hb)
      exact ⟨b, Or.inr hb, (dup_den_old hne).2 hd, (dup_lf_old hne ψ he).2 H⟩
  | .alls x ψ, he, _ => by
    simp only [QF.edgeFree] at he
    simp only [QF.holds, dupC, List.mem_cons]
    constructor
    · intro H b hb hd
      have hne : b ≠ ℓ' := fun e => hℓ' (e ▸ hb)
      exact (dup_lf_old hne ψ he).1 (H b (Or.inr hb) ((dup_den_old hne).2 hd))
    · rintro H b (rfl | hb) hd
      · exact (dup_lf_new ψ he).2 (H ℓ hℓ (dup_den_new.1 hd))
      · have hne : b ≠ ℓ' := fun e => hℓ' (e ▸ hb)
        exact (dup_lf_old hne ψ he).2 (H b hb ((dup_den_old hne).1 hd))
  | .not p, he, hr => by
    simp only [QF.holds]
    rw [dup_invariant hℓ hℓ' p (by simpa [QF.edgeFree] using he) (by simpa [QF.routeFree] using hr)]
  | .and p q, he, hr => by
    simp only [QF.edgeFree, QF.routeFree, Bool.and_eq_true] at he hr
    simp only [QF.holds]
    rw [dup_invariant hℓ hℓ' p he.1 hr.1, dup_invariant hℓ hℓ' q he.2 hr.2]
  | .or p q, he, hr => by
    simp only [QF.edgeFree, QF.routeFree, Bool.and_eq_true] at he hr
    simp only [QF.holds]
    rw [dup_invariant hℓ hℓ' p he.1 hr.1, dup_invariant hℓ hℓ' q he.2 hr.2]

end Dup

/-- "At most one actual portion of `x` carries `a`." -/
def AtMostOne (P : Pres) (G : Comp) (w : LVal) (x a : Nat) : Prop :=
  ∀ ℓ ∈ G.leaves, ∀ ℓ'' ∈ G.leaves, P.den G x ℓ → P.den G x ℓ'' → w a ℓ = true → w a ℓ'' = true → ℓ = ℓ''

theorem Gr2_completes : OneHolder.P.Completes (dupC Gr 100 101) := (OneHolder.P.completesB_iff _).1 (by decide)

end BookIIR

open Form Form.Pres BookIIQ BookIIR
open BookIIAttachment (LVal)

namespace CriticR

theorem dup_route {P : Pres} {G : Comp} {ℓ ℓ' : Nat}
    (hE : ∀ e ∈ G.E, e.1 ≠ ℓ' ∧ e.2 ≠ ℓ') (hown : G.owner ℓ' = none) (S T : List Nat) (k : Nat) :
    P.Ans (dupC G ℓ ℓ') S T k ↔ P.Ans G S T k := by
  unfold Pres.Ans
  have hnot : ∀ x a, P.den G x a → a ≠ ℓ' := by
    rintro x a ⟨o, ho, -⟩ rfl; rw [hown] at ho; cases ho
  constructor
  · apply RouteP.map (fun b => if b = ℓ' then ℓ else b)
    · intro e he
      have h2 := hE e he
      have he' : e ∈ G.E := he
      simpa [h2.1, h2.2] using he'
    · rintro a ⟨x, hx, hd⟩
      refine ⟨x, hx, ?_⟩
      by_cases ha : a = ℓ'
      · subst ha; simpa using dup_den_new.1 hd
      · simpa [ha] using (dup_den_old ha).1 hd
    · rintro a ⟨x, hx, hd⟩
      refine ⟨x, hx, ?_⟩
      by_cases ha : a = ℓ'
      · subst ha; simpa using dup_den_new.1 hd
      · simpa [ha] using (dup_den_old ha).1 hd
  · apply RouteP.map id
    · intro e he; exact he
    · rintro a ⟨x, hx, hd⟩; exact ⟨x, hx, (dup_den_old (hnot x a hd)).2 hd⟩
    · rintro a ⟨x, hx, hd⟩; exact ⟨x, hx, (dup_den_old (hnot x a hd)).2 hd⟩

/-- **Duplication invariance for every incidence-free claim, routes included.** -/
theorem dup_invariant_routes {P : Pres} {G : Comp} {w : LVal} {ℓ ℓ' : Nat}
    (hℓ : ℓ ∈ G.leaves) (hℓ' : ℓ' ∉ G.leaves)
    (hE : ∀ e ∈ G.E, e.1 ≠ ℓ' ∧ e.2 ≠ ℓ') (hown : G.owner ℓ' = none) :
    ∀ χ : QF, χ.edgeFree = true → (χ.holds P (dupC G ℓ ℓ') (dupW w ℓ ℓ') ↔ χ.holds P G w)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .route S T k, _ => dup_route hE hown S T k
  | .ex x, he => dup_invariant hℓ hℓ' (.ex x) he rfl
  | .exs x ψ, he => dup_invariant hℓ hℓ' (.exs x ψ) he rfl
  | .alls x ψ, he => dup_invariant hℓ hℓ' (.alls x ψ) he rfl
  | .not p, he => by
    simp only [QF.holds]
    rw [dup_invariant_routes hℓ hℓ' hE hown p (by simpa [QF.edgeFree] using he)]
  | .and p q, he => by
    simp only [QF.edgeFree, Bool.and_eq_true] at he
    simp only [QF.holds]
    rw [dup_invariant_routes hℓ hℓ' hE hown p he.1, dup_invariant_routes hℓ hℓ' hE hown q he.2]
  | .or p q, he => by
    simp only [QF.edgeFree, Bool.and_eq_true] at he
    simp only [QF.holds]
    rw [dup_invariant_routes hℓ hℓ' hE hown p he.1, dup_invariant_routes hℓ hℓ' hE hown q he.2]

/-- **Counting is not expressible even with route atoms.** -/
theorem atMostOne_not_definable_routes :
    ¬ ∃ χ : QF, χ.edgeFree = true ∧
      ∀ G w, OneHolder.P.Completes G → (χ.holds OneHolder.P G w ↔ AtMostOne OneHolder.P G w 2 30) := by
  rintro ⟨χ, he, H⟩
  have h1 : AtMostOne OneHolder.P Gr wr2 2 30 := by
    intro ℓ hℓ ℓ'' hℓ'' _ _ _ _
    simp only [Gr, List.mem_singleton] at hℓ hℓ''; rw [hℓ, hℓ'']
  have h2 : ¬ AtMostOne OneHolder.P (dupC Gr 100 101) (dupW wr2 100 101) 2 30 := by
    intro h
    have m1 : 101 ∈ (dupC Gr 100 101).leaves := by show 101 ∈ 101 :: Gr.leaves; simp
    have m2 : 100 ∈ (dupC Gr 100 101).leaves := by show 100 ∈ 101 :: Gr.leaves; simp [Gr]
    have o1 : (dupC Gr 100 101).owner 101 = some 2 := by
      show (if 101 = 101 then Gr.owner 100 else Gr.owner 101) = some 2; simp [Gr]
    have o2 : (dupC Gr 100 101).owner 100 = some 2 := by
      show (if 100 = 101 then Gr.owner 100 else Gr.owner 100) = some 2; simp [Gr]
    have := h 101 m1 100 m2 ⟨2, o1, OneHolder.P.self_mem_ups _⟩ ⟨2, o2, OneHolder.P.self_mem_ups _⟩
      (by decide) (by decide)
    omega
  have e := dup_invariant_routes (P := OneHolder.P) (w := wr2) (G := Gr) (ℓ := 100) (ℓ' := 101)
    (by decide) (by decide) (by simp [Gr]) (by simp [Gr]) χ he
  exact h2 ((H _ _ Gr2_completes).1 (e.2 ((H _ _ Gr_completes).2 h1)))

end CriticR
