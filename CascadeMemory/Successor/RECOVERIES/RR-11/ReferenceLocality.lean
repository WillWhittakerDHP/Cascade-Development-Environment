import Cascade.Reference.Locality
import Cascade.Invariance
import Organization.Atoms

/-! RR-11. Adapt the proof of L's fsem_local (retained in Cascade.Invariance)
to N's supplier-parametric semantics. Its three term/environment lemmas remain
applicable without change. The specialization at Org.atoms recovers L's two
environments, which N's same-environment fsemA_local does not quantify over. -/

namespace VersionNRecovery
open Cascade Cascade.Reference

theorem locality_with_coreference (A : Atoms) (nDesc : Nat) (W W' : World) (href : ∀ d, W'.ref d = W.ref d)
    (hex : W'.ex = W.ex) (hval : ∀ a d b, W.ref d = some b → W'.val a b = W.val a b) :
    ∀ (L : List Law) (env env' : List Nat), (∀ k, W.ref (env'.getD k 0) = W.ref (env.getD k 0)) →
      ∀ φ : Fml, fsemA A nDesc W' L env' φ ↔ fsemA A nDesc W L env φ
  | L, env, env', h, .tt => by rw [fsemA, fsemA]
  | L, env, env', h, .ff => by rw [fsemA, fsemA]
  | L, env, env', h, .not p => by rw [fsemA, fsemA, locality_with_coreference A nDesc W W' href hex hval L env env' h p]
  | L, env, env', h, .and p q => by
    rw [fsemA, fsemA, locality_with_coreference A nDesc W W' href hex hval L env env' h p,
      locality_with_coreference A nDesc W W' href hex hval L env env' h q]
  | L, env, env', h, .or p q => by
    rw [fsemA, fsemA, locality_with_coreference A nDesc W W' href hex hval L env env' h p,
      locality_with_coreference A nDesc W W' href hex hval L env env' h q]
  | L, env, env', h, .denotes t => by rw [fsemA, fsemA]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .exists_ b => by rw [fsemA, fsemA, hex]
  | L, env, env', h, .refIs t b => by rw [fsemA, fsemA]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .coref t u => by rw [fsemA, fsemA]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .attrIs a t v => by
    rw [fsemA, fsemA]; simp only [href, tm_ref_local W h]
    exact exists_congr fun b => and_congr_right fun hb => by rw [hval a _ b hb]
  | L, env, env', h, .constituent X t => by rw [fsemA, fsemA]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .member X t => by rw [fsemA, fsemA]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .inComponent X c t => by
    rw [fsemA, fsemA]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .reaches t Y l => by rw [fsemA, fsemA]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .law i args => by
    rw [fsemA, fsemA]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      exact locality_with_coreference A nDesc W W' href hex hval (L.take i) _ _ (env_map_local W h args) lw.body
    · exact Iff.rfl
  | L, env, env', h, .allQ κ p => by
    rw [fsemA, fsemA]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (locality_with_coreference A nDesc W W' href hex hval L _ _ (env_cons_local W h x) κ)
      (locality_with_coreference A nDesc W W' href hex hval L _ _ (env_cons_local W h x) p)
  | L, env, env', h, .someQ κ p => by
    rw [fsemA, fsemA]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (locality_with_coreference A nDesc W W' href hex hval L _ _ (env_cons_local W h x) κ)
      (locality_with_coreference A nDesc W W' href hex hval L _ _ (env_cons_local W h x) p)
termination_by L _ _ _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)



theorem original_locality_instance (I : Input) (W W' : World)
    (href : ∀ d, W'.ref d = W.ref d) (hex : W'.ex = W.ex)
    (hval : ∀ a d b, W.ref d = some b → W'.val a b = W.val a b)
    (L : List Law) (env env' : List Nat)
    (he : ∀ k, W.ref (env'.getD k 0) = W.ref (env.getD k 0)) (φ : Fml) :
    fsem I W' L env' φ ↔ fsem I W L env φ :=
  (Organization.Atoms.fsem_iff_fsemA I W' L env' φ).trans
    ((locality_with_coreference I.org.atoms I.nDesc W W' href hex hval L env env' he φ).trans
      (Organization.Atoms.fsem_iff_fsemA I W L env φ).symm)

end VersionNRecovery
