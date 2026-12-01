import Cascade.Answer.View

/-!
# Cascade.Answer.Unary — unary reference formulas, their meaning and their evaluation

A **unary reference formula** (`uf φ`) is a Boolean combination of atoms about the reference of
the bound description `v 0` and the organization: `denotes`, `refIs`, `constituent`, `member`,
`inComponent` and bounded `reaches`.  Such a formula holds of a description in an interpretation
according to that description's referent alone:

* `usem O c φ` — the declarative meaning at a referent option `c` (`fsem_usem`);
* `uev O c φ` — its executable evaluation through `Cascade.Org`'s verified organization queries,
  equal to `usem` on acyclic organizations (`uev_iff`);
* `inst d φ` — the instance of `φ` at the literal description `d` (`fsem_inst`), and
  `unaryForm ψ`, which recognizes a formula about one literal description as such an instance
  (`unaryForm_spec`).

These are shared lemmas of the `polar/one-description` and `polar/unary-quantifier` routes and of the
description-count mathematics (`Cascade.DescriptionCount`); none of them is a route.
-/

namespace Cascade.Answer
open Cascade Cascade.FinHigraph

/-! ## The unary reference fragment -/

/-- The bound description `v 0`. -/
def ut : Tm → Bool
  | .v 0 => true
  | _ => false

theorem ut_eval {t : Tm} (h : ut t = true) (x : Nat) (env : List Nat) : t.eval (x :: env) = x := by
  match t, h with
  | .v 0, _ => rfl

/-- Unary reference fragment: atoms about the reference of `v 0` and the organization only. -/
def uf : Fml → Bool
  | .tt => true
  | .ff => true
  | .not p => uf p
  | .and p q => uf p && uf q
  | .or p q => uf p && uf q
  | .denotes t => ut t
  | .refIs t _ => ut t
  | .constituent _ t => ut t
  | .member _ t => ut t
  | .inComponent _ _ t => ut t
  | .reaches t _ _ => ut t
  | _ => false

/-- Declarative unary meaning at a referent option. -/
def usem (O : Org) (c : Option Nat) : Fml → Prop
  | .tt => True
  | .ff => False
  | .not p => ¬ usem O c p
  | .and p q => usem O c p ∧ usem O c q
  | .or p q => usem O c p ∨ usem O c q
  | .denotes _ => c ≠ none
  | .refIs _ b => c = some b
  | .constituent X _ => ∃ b, c = some b ∧ ∃ h : X < O.n, ConstituentOf O.H O.μ ⟨X, h⟩ b
  | .member X _ => ∃ b, c = some b ∧ ∃ h : X < O.n, OrdMeans O.H O.μ ⟨X, h⟩ (.atom b)
  | .inComponent X k _ =>
      ∃ b, c = some b ∧ ∃ h : X < O.n, O.H.partitioned ⟨X, h⟩ = true ∧
        ∃ y ∈ O.H.component ⟨X, h⟩ k, ConstituentOf O.H O.μ y b
  | .reaches _ Y ℓ =>
      ∃ b, c = some b ∧ ∃ hY : Y < O.n, ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧
        SubStar O.H a y ∧ ∃ k ≤ ℓ, O.H.Walk k a ⟨Y, hY⟩
  | _ => False

theorem fsem_usem (I : Input) (W : World) (L : List Law) (x : Nat) (env : List Nat) :
    ∀ φ : Fml, uf φ = true → (fsem I W L (x :: env) φ ↔ usem I.org (W.ref x) φ)
  | .tt, _ => by rw [fsem]; simp [usem]
  | .ff, _ => by rw [fsem]; simp [usem]
  | .not p, h => by
    rw [fsem]; simp only [usem]; rw [fsem_usem I W L x env p (by simpa [uf] using h)]
  | .and p q, h => by
    simp only [uf, Bool.and_eq_true] at h
    rw [fsem]; simp only [usem]; rw [fsem_usem I W L x env p h.1, fsem_usem I W L x env q h.2]
  | .or p q, h => by
    simp only [uf, Bool.and_eq_true] at h
    rw [fsem]; simp only [usem]; rw [fsem_usem I W L x env p h.1, fsem_usem I W L x env q h.2]
  | .denotes t, h => by rw [fsem]; simp only [usem, ut_eval (by simpa [uf] using h)]
  | .refIs t b, h => by rw [fsem]; simp only [usem, ut_eval (by simpa [uf] using h)]
  | .constituent X t, h => by rw [fsem]; simp only [usem, ut_eval (by simpa [uf] using h)]
  | .member X t, h => by rw [fsem]; simp only [usem, ut_eval (by simpa [uf] using h)]
  | .inComponent X k t, h => by rw [fsem]; simp only [usem, ut_eval (by simpa [uf] using h)]
  | .reaches t Y l, h => by rw [fsem]; simp only [usem, ut_eval (by simpa [uf] using h)]
  | .exists_ _, h => by simp [uf] at h
  | .coref _ _, h => by simp [uf] at h
  | .attrIs _ _ _, h => by simp [uf] at h
  | .law _ _, h => by simp [uf] at h
  | .allQ _ _, h => by simp [uf] at h
  | .someQ _ _, h => by simp [uf] at h

/-- Executable unary evaluation (through `Cascade.Org`'s verified organization queries). -/
def uev (O : Org) (c : Option Nat) : Fml → Bool
  | .tt => true
  | .ff => false
  | .not p => !uev O c p
  | .and p q => uev O c p && uev O c q
  | .or p q => uev O c p || uev O c q
  | .denotes _ => c.isSome
  | .refIs _ b => c == some b
  | .constituent X _ => match c with
    | some b => if h : X < O.n then decide (b ∈ O.constSet ⟨X, h⟩) else false
    | none => false
  | .member X _ => match c with
    | some b => if h : X < O.n then O.memAtom ⟨X, h⟩ b else false
    | none => false
  | .inComponent X k _ => match c with
    | some b => if h : X < O.n then O.compMember ⟨X, h⟩ k b else false
    | none => false
  | .reaches _ Y ℓ => match c with
    | some b => if h : Y < O.n then decide (b ∈ O.reachSet ⟨Y, h⟩ ℓ) else false
    | none => false
  | _ => false

theorem uev_iff (O : Org) (hc : O.H.acyclicCheck = true) (c : Option Nat) :
    ∀ φ : Fml, uf φ = true → (uev O c φ = true ↔ usem O c φ)
  | .tt, _ => by simp [uev, usem]
  | .ff, _ => by simp [uev, usem]
  | .not p, h => by
    simp only [uev, usem, Bool.not_eq_true']
    rw [← uev_iff O hc c p (by simpa [uf] using h)]; simp
  | .and p q, h => by
    simp only [uf, Bool.and_eq_true] at h
    simp only [uev, usem, Bool.and_eq_true, uev_iff O hc c p h.1, uev_iff O hc c q h.2]
  | .or p q, h => by
    simp only [uf, Bool.and_eq_true] at h
    simp only [uev, usem, Bool.or_eq_true, uev_iff O hc c p h.1, uev_iff O hc c q h.2]
  | .denotes _, _ => by cases c <;> simp [uev, usem]
  | .refIs _ b, _ => by cases c <;> simp [uev, usem]
  | .constituent X _, _ => by
    cases c with
    | none => simp [uev, usem]
    | some b =>
      simp only [uev, usem, Option.some.injEq, exists_eq_left']
      by_cases hX : X < O.n
      · simp [hX, O.mem_constSet hc]
      · simp [hX]
  | .member X _, _ => by
    cases c with
    | none => simp [uev, usem]
    | some b =>
      simp only [uev, usem, Option.some.injEq, exists_eq_left']
      by_cases hX : X < O.n
      · simp [hX, O.memAtom_iff hc]
      · simp [hX]
  | .inComponent X k _, _ => by
    cases c with
    | none => simp [uev, usem]
    | some b =>
      simp only [uev, usem, Option.some.injEq, exists_eq_left']
      by_cases hX : X < O.n
      · simp [hX, O.compMember_iff hc]
      · simp [hX]
  | .reaches _ Y ℓ, _ => by
    cases c with
    | none => simp [uev, usem]
    | some b =>
      simp only [uev, usem, Option.some.injEq, exists_eq_left']
      by_cases hY : Y < O.n
      · simp [hY, O.mem_reachSet hc]
      · simp [hY]
  | .exists_ _, h => by simp [uf] at h
  | .coref _ _, h => by simp [uf] at h
  | .attrIs _ _ _, h => by simp [uf] at h
  | .law _ _, h => by simp [uf] at h
  | .allQ _ _, h => by simp [uf] at h
  | .someQ _ _, h => by simp [uf] at h

/-- Instantiate `v 0` by the literal description `d`. -/
def instT (d : Nat) : Tm → Tm
  | .v 0 => .d d
  | t => t

def inst (d : Nat) : Fml → Fml
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (inst d p)
  | .and p q => .and (inst d p) (inst d q)
  | .or p q => .or (inst d p) (inst d q)
  | .denotes t => .denotes (instT d t)
  | .refIs t b => .refIs (instT d t) b
  | .constituent X t => .constituent X (instT d t)
  | .member X t => .member X (instT d t)
  | .inComponent X c t => .inComponent X c (instT d t)
  | .reaches t Y ℓ => .reaches (instT d t) Y ℓ
  | φ => φ

theorem instT_eval {t : Tm} (h : ut t = true) (d : Nat) (env : List Nat) :
    (instT d t).eval env = d := by
  match t, h with
  | .v 0, _ => rfl

theorem fsem_inst (I : Input) (W : World) (L : List Law) (env : List Nat) (d : Nat) :
    ∀ φ : Fml, uf φ = true → (fsem I W L env (inst d φ) ↔ usem I.org (W.ref d) φ)
  | .tt, _ => by simp only [inst]; rw [fsem]; simp [usem]
  | .ff, _ => by simp only [inst]; rw [fsem]; simp [usem]
  | .not p, h => by
    simp only [inst]; rw [fsem]; simp only [usem]
    rw [fsem_inst I W L env d p (by simpa [uf] using h)]
  | .and p q, h => by
    simp only [uf, Bool.and_eq_true] at h
    simp only [inst]; rw [fsem]; simp only [usem]
    rw [fsem_inst I W L env d p h.1, fsem_inst I W L env d q h.2]
  | .or p q, h => by
    simp only [uf, Bool.and_eq_true] at h
    simp only [inst]; rw [fsem]; simp only [usem]
    rw [fsem_inst I W L env d p h.1, fsem_inst I W L env d q h.2]
  | .denotes t, h => by
    simp only [inst]; rw [fsem]; simp only [usem, instT_eval (by simpa [uf] using h)]
  | .refIs t b, h => by
    simp only [inst]; rw [fsem]; simp only [usem, instT_eval (by simpa [uf] using h)]
  | .constituent X t, h => by
    simp only [inst]; rw [fsem]; simp only [usem, instT_eval (by simpa [uf] using h)]
  | .member X t, h => by
    simp only [inst]; rw [fsem]; simp only [usem, instT_eval (by simpa [uf] using h)]
  | .inComponent X c t, h => by
    simp only [inst]; rw [fsem]; simp only [usem, instT_eval (by simpa [uf] using h)]
  | .reaches t Y l, h => by
    simp only [inst]; rw [fsem]; simp only [usem, instT_eval (by simpa [uf] using h)]
  | .exists_ _, h => by simp [uf] at h
  | .coref _ _, h => by simp [uf] at h
  | .attrIs _ _ _, h => by simp [uf] at h
  | .law _ _, h => by simp [uf] at h
  | .allQ _ _, h => by simp [uf] at h
  | .someQ _ _, h => by simp [uf] at h

/-! ## Recognizing a single-description unary question -/

/-- Replace the literal `d` by `v 0`; fail on any other term or atom. -/
def abstrT (d : Nat) : Tm → Option Tm
  | .d i => if i = d then some (.v 0) else none
  | .v _ => none

def abstr (d : Nat) : Fml → Option Fml
  | .tt => some .tt
  | .ff => some .ff
  | .not p => (abstr d p).map .not
  | .and p q => do pure (.and (← abstr d p) (← abstr d q))
  | .or p q => do pure (.or (← abstr d p) (← abstr d q))
  | .denotes t => (abstrT d t).map .denotes
  | .refIs t b => (abstrT d t).map (.refIs · b)
  | .constituent X t => (abstrT d t).map (.constituent X ·)
  | .member X t => (abstrT d t).map (.member X ·)
  | .inComponent X c t => (abstrT d t).map (.inComponent X c ·)
  | .reaches t Y ℓ => (abstrT d t).map (.reaches · Y ℓ)
  | _ => none

/-- The first literal description of a formula. -/
def firstDesc : Fml → Option Nat
  | .not p => firstDesc p
  | .and p q => (firstDesc p).or (firstDesc q)
  | .or p q => (firstDesc p).or (firstDesc q)
  | .denotes (.d i) | .refIs (.d i) _ | .constituent _ (.d i) | .member _ (.d i)
  | .inComponent _ _ (.d i) | .reaches (.d i) _ _ => some i
  | _ => none

def unaryForm (ψ : Fml) : Option (Nat × Fml) := do
  let d ← firstDesc ψ
  let φ ← abstr d ψ
  pure (d, φ)

theorem abstrT_spec {d : Nat} {t t' : Tm} (h : abstrT d t = some t') : ut t' = true ∧ instT d t' = t := by
  cases t with
  | d i =>
    simp only [abstrT] at h
    split at h
    · cases h; rename_i hi; subst hi; exact ⟨rfl, rfl⟩
    · cases h
  | v k => simp [abstrT] at h

theorem abstr_spec {d : Nat} : ∀ {ψ φ : Fml}, abstr d ψ = some φ → uf φ = true ∧ inst d φ = ψ
  | .tt, φ, h => by simp only [abstr, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | .ff, φ, h => by simp only [abstr, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | .not p, φ, h => by
    simp only [abstr, Option.map_eq_some_iff] at h
    obtain ⟨p', hp, rfl⟩ := h
    obtain ⟨h1, h2⟩ := abstr_spec hp
    exact ⟨by simpa [uf] using h1, by simp [inst, h2]⟩
  | .and p q, φ, h => by
    simp only [abstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p', hp, q', hq, rfl⟩ := h
    obtain ⟨h1, h2⟩ := abstr_spec hp
    obtain ⟨h3, h4⟩ := abstr_spec hq
    exact ⟨by simp [uf, h1, h3], by simp [inst, h2, h4]⟩
  | .or p q, φ, h => by
    simp only [abstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p', hp, q', hq, rfl⟩ := h
    obtain ⟨h1, h2⟩ := abstr_spec hp
    obtain ⟨h3, h4⟩ := abstr_spec hq
    exact ⟨by simp [uf, h1, h3], by simp [inst, h2, h4]⟩
  | .denotes t, φ, h => by
    simp only [abstr, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := abstrT_spec ht
    exact ⟨by simpa [uf] using h1, by simp [inst, h2]⟩
  | .refIs t b, φ, h => by
    simp only [abstr, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := abstrT_spec ht
    exact ⟨by simpa [uf] using h1, by simp [inst, h2]⟩
  | .constituent X t, φ, h => by
    simp only [abstr, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := abstrT_spec ht
    exact ⟨by simpa [uf] using h1, by simp [inst, h2]⟩
  | .member X t, φ, h => by
    simp only [abstr, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := abstrT_spec ht
    exact ⟨by simpa [uf] using h1, by simp [inst, h2]⟩
  | .inComponent X c t, φ, h => by
    simp only [abstr, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := abstrT_spec ht
    exact ⟨by simpa [uf] using h1, by simp [inst, h2]⟩
  | .reaches t Y l, φ, h => by
    simp only [abstr, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := abstrT_spec ht
    exact ⟨by simpa [uf] using h1, by simp [inst, h2]⟩
  | .exists_ _, _, h => by simp [abstr] at h
  | .coref _ _, _, h => by simp [abstr] at h
  | .attrIs _ _ _, _, h => by simp [abstr] at h
  | .law _ _, _, h => by simp [abstr] at h
  | .allQ _ _, _, h => by simp [abstr] at h
  | .someQ _ _, _, h => by simp [abstr] at h

theorem unaryForm_spec {ψ : Fml} {d : Nat} {φ : Fml} (h : unaryForm ψ = some (d, φ)) :
    uf φ = true ∧ inst d φ = ψ := by
  simp only [unaryForm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨d', _, φ', hφ, rfl, rfl⟩ := h
  exact abstr_spec hφ

theorem qf_inst (d : Nat) : ∀ φ : Fml, uf φ = true → qf (inst d φ) = true
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .not p, h => by simp only [inst, qf]; exact qf_inst d p (by simpa [uf] using h)
  | .and p q, h => by
    simp only [uf, Bool.and_eq_true] at h
    simp only [inst, qf, Bool.and_eq_true]; exact ⟨qf_inst d p h.1, qf_inst d q h.2⟩
  | .or p q, h => by
    simp only [uf, Bool.and_eq_true] at h
    simp only [inst, qf, Bool.and_eq_true]; exact ⟨qf_inst d p h.1, qf_inst d q h.2⟩
  | .denotes t, h => by match t, h with | .v 0, _ => rfl
  | .refIs t _, h => by match t, h with | .v 0, _ => rfl
  | .constituent _ t, h => by match t, h with | .v 0, _ => rfl
  | .member _ t, h => by match t, h with | .v 0, _ => rfl
  | .inComponent _ _ t, h => by match t, h with | .v 0, _ => rfl
  | .reaches t _ _, h => by match t, h with | .v 0, _ => rfl
  | .exists_ _, h => by simp [uf] at h
  | .coref _ _, h => by simp [uf] at h
  | .attrIs _ _ _, h => by simp [uf] at h
  | .law _ _, h => by simp [uf] at h
  | .allQ _ _, h => by simp [uf] at h
  | .someQ _ _, h => by simp [uf] at h

end Cascade.Answer
