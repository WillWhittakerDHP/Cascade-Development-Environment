import Cascade.Reference.Locality
import CascadeMemory.Reference.Locality.Coreference

/-!
# Locality when the language quantifies over bearers

The reference language is enlarged with variables for bearers, tests at them, and quantifiers over a set `D` of bearers.
Replacing descriptions by co-referring ones changes no truth value: this is `sem_local` with `W' = W`, where no
hypothesis on `D` is left.  Locality in the interpretation needs agreement of the attributes at every bearer of `D`,
besides the referents of descriptions (`sem_local`).  Agreement at the referents alone is not enough: in the
interpretation where nothing refers and every attribute is false, making attribute `a` true of `b` makes "some bearer
has `a`" true exactly when `b` is in `D` (`unreferred_visible_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Locality.BearerQuantifiers
open Cascade Cascade.Reference Coreference

/-- What can be asked of a bearer without a description of it. -/
inductive Test
  | exists_
  | attrIs (a : ℕ) (v : Bool)
  | constituent (X : ℕ)
  | member (X : ℕ)
  | inComponent (X c : ℕ)
  | reaches (Y l : ℕ)

def Test.holds (A : Atoms) (W : World) (b : ℕ) : Test → Prop
  | .exists_ => W.ex b = true
  | .attrIs a v => W.val a b = v
  | .constituent X => A.constituent X b
  | .member X => A.member X b
  | .inComponent X c => A.inComponent X c b
  | .reaches Y l => A.reaches b Y l

/-- The enlarged language.  `base` holds the formulas of the reference language that call no law; `law` calls a law
whose body is in the enlarged language.  Bearer variables `y` are de Bruijn indices bound by `someB`.  The other
connectives and the universal quantifiers are definable with `not`. -/
inductive BFml
  | base (φ : Fml)
  | not (p : BFml)
  | and (p q : BFml)
  | someQ (p : BFml)
  | law (i : ℕ) (args : List Tm)
  | test (T : Test) (y : ℕ)
  | refersTo (t : Tm) (y : ℕ)
  | someB (p : BFml)

/-- Truth, for the values `env` of the description variables and `benv` of the bearer variables.  `someQ` ranges over
the `n` descriptions and `someB` over `D`.  An atom at an unassigned bearer variable is false, and the body of a law
sees no bearer variable of its caller. -/
def sem (A : Atoms) (n : ℕ) (D : Set ℕ) (W : World) : List BFml → List ℕ → List ℕ → BFml → Prop
  | _, env, _, .base φ => fsemA A n W [] env φ
  | L, env, benv, .not p => ¬ sem A n D W L env benv p
  | L, env, benv, .and p q => sem A n D W L env benv p ∧ sem A n D W L env benv q
  | L, env, benv, .someQ p => ∃ x < n, sem A n D W L (x :: env) benv p
  | L, env, _, .law i args =>
      match _hL : L[i]? with
      | some body => sem A n D W (L.take i) (args.map (Tm.eval env)) [] body
      | none => False
  | _, _, benv, .test T y => ∃ b, benv[y]? = some b ∧ T.holds A W b
  | _, env, benv, .refersTo t y => ∃ b, benv[y]? = some b ∧ W.ref (t.eval env) = some b
  | L, env, benv, .someB p => ∃ b ∈ D, sem A n D W L env (b :: benv) p
termination_by L _ _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp _hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [BFml.not.sizeOf_spec, BFml.and.sizeOf_spec, BFml.someQ.sizeOf_spec,
        BFml.someB.sizeOf_spec]; omega)

variable {A : Atoms} {n : ℕ} {D : Set ℕ} {W W' : World}

theorem sem_local (href : ∀ d, W'.ref d = W.ref d) (hex : W'.ex = W.ex)
    (hval : ∀ a d b, W.ref d = some b → W'.val a b = W.val a b) (hD : ∀ a, ∀ b ∈ D, W'.val a b = W.val a b) :
    ∀ (L : List BFml) (env env' benv : List ℕ), (∀ k, W.ref (env'.getD k 0) = W.ref (env.getD k 0)) →
      (∀ a, ∀ b ∈ benv, W'.val a b = W.val a b) → ∀ φ, sem A n D W' L env' benv φ ↔ sem A n D W L env benv φ
  | L, env, env', benv, h, _, .base φ => by
    rw [sem, sem]; exact locality_with_coreference A n W W' href hex hval [] env env' h φ
  | L, env, env', benv, h, hb, .not p => by rw [sem, sem, sem_local href hex hval hD L env env' benv h hb p]
  | L, env, env', benv, h, hb, .and p q => by
    rw [sem, sem, sem_local href hex hval hD L env env' benv h hb p, sem_local href hex hval hD L env env' benv h hb q]
  | L, env, env', benv, h, hb, .someQ p => by
    rw [sem, sem]
    exact exists_congr fun x => and_congr_right fun _ =>
      sem_local href hex hval hD L _ _ benv (env_cons_local W h x) hb p
  | L, env, env', benv, h, _, .law i args => by
    rw [sem, sem]
    split
    · rename_i body hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      exact sem_local href hex hval hD (L.take i) _ _ [] (env_map_local W h args) (by simp) body
    · exact Iff.rfl
  | L, env, env', benv, _, hb, .test T y => by
    rw [sem, sem]
    refine exists_congr fun b => and_congr_right fun hy => ?_
    cases T <;> simp [Test.holds, hex, hb _ b (List.mem_of_getElem? hy)]
  | L, env, env', benv, h, _, .refersTo t y => by rw [sem, sem]; simp only [href, tm_ref_local W h]
  | L, env, env', benv, h, hb, .someB p => by
    rw [sem, sem]
    exact exists_congr fun b => and_congr_right fun hbD =>
      sem_local href hex hval hD L env env' (b :: benv) h (fun a => List.forall_mem_cons.2 ⟨hD a b hbD, hb a⟩) p
termination_by L _ _ _ _ _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [BFml.not.sizeOf_spec, BFml.and.sizeOf_spec, BFml.someQ.sizeOf_spec,
        BFml.someB.sizeOf_spec]; omega)

theorem unreferred_visible_iff (a b : ℕ) :
    let W : World := ⟨fun _ => none, fun _ => true, fun _ _ => false⟩
    let φ : BFml := .someB (.test (.attrIs a true) 0)
    ¬ sem A n D W [] [] [] φ ∧ (sem A n D (setAttr W a b true) [] [] [] φ ↔ b ∈ D) := by
  simp [sem, Test.holds, setAttr]

end Cascade.Reference.Locality.BearerQuantifiers
