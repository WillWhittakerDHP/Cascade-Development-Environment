import CascadeMemory.Reference.Locality.AtomMaps

/-!
# Locality with co-referring environments

The truth value of a formula of the reference language depends on an interpretation only through the referents of the
descriptions, existence, and the attributes of the bearers referred to; and it does not change when the variables are
assigned other descriptions with the same referents (`locality_with_coreference`).  `Cascade.Reference.fsemA_local` is
the case of one environment.
-/

namespace Cascade.Reference.Locality.Coreference
open Cascade Cascade.Reference

theorem locality_with_coreference (A : Atoms) (nDesc : Nat) (W W' : World) (href : ∀ d, W'.ref d = W.ref d)
    (hex : W'.ex = W.ex) (hval : ∀ a d b, W.ref d = some b → W'.val a b = W.val a b) (L : List Law)
    (env env' : List Nat) (h : ∀ k, W.ref (env'.getD k 0) = W.ref (env.getD k 0)) (φ : Fml) :
    fsemA A nDesc W' L env' φ ↔ fsemA A nDesc W L env φ := by
  refine fsemA_congr_atoms (P := fun _ => True) (D := fun d e => W.ref d = W.ref e) (fun _ => rfl)
    (fun a ha _ env env' he _ _ => ?_) L env env' φ (fun _ _ _ lw _ => atomwise_true lw.body) h (atomwise_true φ)
  cases a <;> simp_all [Atomic, fsemA]
  exact exists_congr fun b => and_congr_right fun hb => by rw [hval _ _ b hb]

end Cascade.Reference.Locality.Coreference
