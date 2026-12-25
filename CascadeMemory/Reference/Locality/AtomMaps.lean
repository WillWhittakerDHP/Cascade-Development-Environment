import Cascade.Invariance
import Organization.Atoms

/-!
# Changing the atoms of a formula

Let `T` map formulas to formulas, commute with the connectives and quantifiers, and fix the calls of laws (`AtomMap`).
Let `D` be a reflexive relation of descriptions and `P` a predicate of atomic formulas.  Take two suppliers and two
interpretations, and suppose that, whenever two assignments give every term `D`-related descriptions, every atomic
formula with `P`, other than a call of a law, has the same truth value in the first as its image under `T` has in the
second, whatever the laws.  Then under assignments with `D`-related values the same holds of every formula whose atomic
subformulas have `P` (`Atomwise`), the laws being mapped by `T` too (`fsemA_atomMap`).  If `P` holds of some call of a
law, the atomic subformulas of the bodies of the laws have to have `P` as well.  `fsemA_congr_atoms` is the case in
which `T` is the identity.
-/

set_option autoImplicit false

namespace Cascade.Reference

/-- Every atomic subformula of a formula, calls of laws included, satisfies `P`. -/
def Atomwise (P : Fml → Prop) : Fml → Prop
  | .not p => Atomwise P p
  | .and p q | .or p q | .allQ p q | .someQ p q => Atomwise P p ∧ Atomwise P q
  | .tt | .ff => True
  | φ => P φ

/-- The atomic formulas other than calls of laws. -/
def Atomic : Fml → Prop
  | .tt | .ff | .not _ | .and _ _ | .or _ _ | .allQ _ _ | .someQ _ _ | .law _ _ => False
  | _ => True

/-- `T` commutes with the connectives and quantifiers and fixes the calls of laws. -/
structure AtomMap (T : Fml → Fml) : Prop where
  tt : T .tt = .tt := by rfl
  ff : T .ff = .ff := by rfl
  not p : T (.not p) = .not (T p) := by intros; rfl
  and p q : T (.and p q) = .and (T p) (T q) := by intros; rfl
  or p q : T (.or p q) = .or (T p) (T q) := by intros; rfl
  allQ p q : T (.allQ p q) = .allQ (T p) (T q) := by intros; rfl
  someQ p q : T (.someQ p q) = .someQ (T p) (T q) := by intros; rfl
  law i a : T (.law i a) = .law i a := by intros; rfl

theorem atomwise_true (φ : Fml) : Atomwise (fun _ => True) φ := by induction φ <;> simp_all [Atomwise]

theorem fsemA_atomMap {T : Fml → Fml} (hT : AtomMap T) {A A' : Atoms} {W W' : World} {n : ℕ} {P : Fml → Prop}
    {D : ℕ → ℕ → Prop} (hD : ∀ x, D x x)
    (hat : ∀ a, Atomic a → P a → ∀ env env' : List ℕ, (∀ t : Tm, D (t.eval env') (t.eval env)) →
      ∀ L L', (fsemA A' n W' L' env' (T a) ↔ fsemA A n W L env a)) :
    ∀ (L : List Law) (env env' : List ℕ) (φ : Fml), (∀ i args, P (.law i args) → ∀ lw ∈ L, Atomwise P lw.body) →
      (∀ k, D (env'.getD k 0) (env.getD k 0)) → Atomwise P φ →
      (fsemA A' n W' (L.map fun lw => { lw with body := T lw.body }) env' (T φ) ↔ fsemA A n W L env φ)
  | L, env, env', .tt, _, _, _ => by rw [hT.tt, fsemA, fsemA]
  | L, env, env', .ff, _, _, _ => by rw [hT.ff, fsemA, fsemA]
  | L, env, env', .not p, hL, he, h => by rw [hT.not, fsemA, fsemA, fsemA_atomMap hT hD hat L env env' p hL he h]
  | L, env, env', .and p q, hL, he, h => by
    rw [hT.and, fsemA, fsemA, fsemA_atomMap hT hD hat L env env' p hL he h.1,
      fsemA_atomMap hT hD hat L env env' q hL he h.2]
  | L, env, env', .or p q, hL, he, h => by
    rw [hT.or, fsemA, fsemA, fsemA_atomMap hT hD hat L env env' p hL he h.1,
      fsemA_atomMap hT hD hat L env env' q hL he h.2]
  | L, env, env', .denotes _, _, he, h | L, env, env', .exists_ _, _, he, h | L, env, env', .refIs _ _, _, he, h
  | L, env, env', .coref _ _, _, he, h | L, env, env', .attrIs _ _ _, _, he, h
  | L, env, env', .constituent _ _, _, he, h | L, env, env', .member _ _, _, he, h
  | L, env, env', .inComponent _ _ _, _, he, h | L, env, env', .reaches _ _ _, _, he, h => by
    exact hat _ (by exact trivial) h env env' (ev he) _ _
  | L, env, env', .law i args, hL, he, h => by
    rw [hT.law, fsemA, fsemA]
    cases hl : L[i]? with
    | none => split <;> simp_all
    | some lw =>
      have := (List.getElem?_eq_some_iff.mp hl).1
      have ih := fsemA_atomMap hT hD hat (L.take i) (args.map (Tm.eval env)) (args.map (Tm.eval env')) lw.body
        (fun j a hj l hl => hL j a hj l (List.mem_of_mem_take hl)) (fun k => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases args[k]? with
          | none => exact hD 0
          | some t => exact ev he t) (hL i args h lw (List.mem_of_getElem? hl))
      split
      · rename_i lw' hl'
        obtain rfl : _ = lw' := by simpa [hl] using hl'
        rw [← List.map_take]; exact ih
      · simp_all
  | L, env, env', .allQ κ p, hL, he, h => by
    rw [hT.allQ, fsemA, fsemA]
    exact forall₂_congr fun x _ => imp_congr (fsemA_atomMap hT hD hat L _ _ κ hL (cons he x) h.1)
      (fsemA_atomMap hT hD hat L _ _ p hL (cons he x) h.2)
  | L, env, env', .someQ κ p, hL, he, h => by
    rw [hT.someQ, fsemA, fsemA]
    exact exists_congr fun x => and_congr_right fun _ =>
      and_congr (fsemA_atomMap hT hD hat L _ _ κ hL (cons he x) h.1)
        (fsemA_atomMap hT hD hat L _ _ p hL (cons he x) h.2)
termination_by L _ _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)
where
  ev {env env' : List ℕ} (he : ∀ k, D (env'.getD k 0) (env.getD k 0)) : ∀ t : Tm, D (t.eval env') (t.eval env)
    | .d i => hD i
    | .v k => he k
  cons {env env' : List ℕ} (he : ∀ k, D (env'.getD k 0) (env.getD k 0)) (x : ℕ) :
      ∀ k, D ((x :: env').getD k 0) ((x :: env).getD k 0)
    | 0 => hD x
    | k + 1 => by simpa using he k

theorem fsemA_congr_atoms {A A' : Atoms} {W W' : World} {n : ℕ} {P : Fml → Prop} {D : ℕ → ℕ → Prop} (hD : ∀ x, D x x)
    (hat : ∀ a, Atomic a → P a → ∀ env env' : List ℕ, (∀ t : Tm, D (t.eval env') (t.eval env)) →
      ∀ L L', (fsemA A' n W' L' env' a ↔ fsemA A n W L env a))
    (L : List Law) (env env' : List ℕ) (φ : Fml) (hL : ∀ i args, P (.law i args) → ∀ lw ∈ L, Atomwise P lw.body)
    (he : ∀ k, D (env'.getD k 0) (env.getD k 0)) (h : Atomwise P φ) :
    fsemA A' n W' L env' φ ↔ fsemA A n W L env φ := by
  simpa using fsemA_atomMap (T := id) {} hD hat L env env' φ hL he h

end Cascade.Reference
