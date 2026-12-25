import CascadeMemory.Answer.Setting.KeyedEntry
import CascadeMemory.Answer.Setting.Sum
import Mathlib.Logic.Small.Basic

/-!
# What a sum of settings does not reach

The questions of all settings together are too many for one setting, so there is no sum of all of them; a sum over an
index type listed by a finite list is extended by summing again over a larger one.  And `Cascade.ask` is not such a sum
of its settings, one for each key: no finite list has all the keys, and its policy, shared by the settings, does not
give every choice of one policy for each setting.
-/

set_option autoImplicit false

namespace Cascade.Answer.SettingSum

open KeyedEntry

theorem not_small_questions : ¬ Small.{0} (Σ S : Setting, S.Q) := by
  let f (X : Type) : Σ S : Setting, S.Q :=
    ⟨{ name := "", Q := Unit, A := X, Correct := fun _ _ => True, Id := Empty, routes := [], routes_complete := nofun
       info := nofun, Policy := Unit, default := (), validate := fun _ => none, registry := fun _ => []
       distinct := fun _ => List.nodup_nil }, ()⟩
  have hf : Function.Injective f := fun _ _ h => congrArg (fun x : Σ S : Setting, S.Q => x.1.A) h
  exact fun _ => not_small_type.{0, 0} (small_of_injective hf)

theorem not_exists_list_keys : ¬ ∃ l : List Key, ∀ k, k ∈ l := fun ⟨l, hl⟩ =>
  Set.infinite_range_of_injective (fun _ _ h => Key.standins.inj h) (l.finite_toSet.subset fun k _ => hl k)

theorem exists_policies_not_entry :
    ∃ P : ∀ k, (Key.setting k).setting.Policy, ∀ p : AskPolicy, ¬ ∀ k, (Key.setting k).policy p = P k := by
  refine ⟨fun k => (Key.setting k).policy (if k matches .polar then { AskPolicy.default with states := 1 }
    else AskPolicy.default), fun p h => ?_⟩
  have h₁ : p.states = 1 := congrArg SearchPolicy.states (h .polar)
  have h₂ : p.states = 100000 := congrArg SuppliedPolicy.states (h .supplied)
  omega

end Cascade.Answer.SettingSum
