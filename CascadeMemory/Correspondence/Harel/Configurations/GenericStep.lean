import CascadeMemory.Correspondence.Harel.Configurations

/-!
# The value-level step from transition data, uniformly

`opT` is a step on meaning values defined from transition data (`Trans`: source, target, optional `in(g)` condition).

* The guard is read by constituency, executably `atomsBelow` (`ConstituentOf`): `in(g)` holds at a configuration
  value iff one of its entries is the tag of an atomic blob in `σ*(g)`.  This is Harel's `in(g)`
  (`inState_iff_atomsBelow`).
* The update replaces the source's tag by the target's in whichever coordinate holds it.

For every transition between two distinct sibling basic states of the fragment, every guard `in(g)`, `g` any node, or
none, and every configuration, the source step `Trans.fire` and `opT` reach corresponding configurations with the same
labelled outcome (`opT_fire`), so `opT` sends root values to root values (`opT_admissible`).  At `β` it is conjugate to
`stepβ` (`opT_β_commutes`).
-/

namespace Cascade.Correspondence.Harel.Configurations

open Cascade Cascade.FinHigraph

/-- `in(g)` at a configuration value, read through constituency under the tag model. -/
def inV (g : Fin 8) : Value (Fin 8) → Bool
  | .tup [.atom a, .atom d] => (atomsBelow Y19 tag g).contains a || (atomsBelow Y19 tag g).contains d
  | _ => false

theorem inState_iff_atomsBelow : ∀ (g : Fin 8) (c : Cfg), inState g c = inV g (enc c) := by
  decide

/-- The step on values from transition data. -/
def opT (t : Trans) : Value (Fin 8) → Value (Fin 8) × Bool
  | .tup [.atom a, .atom d] =>
      if (match t.guard with | none => true | some g => inV g (.tup [.atom a, .atom d])) then
        if a = t.src then (.tup [.atom t.tgt, .atom d], true)
        else if d = t.src then (.tup [.atom a, .atom t.tgt], true)
        else (.tup [.atom a, .atom d], false)
      else (.tup [.atom a, .atom d], false)
  | v => (v, false)

/-- Source and target are distinct sibling basic states (of `A` or of `D`). -/
def sibling (s t : Fin 8) : Bool :=
  s != t && (((Y19.sub 1).contains s && (Y19.sub 1).contains t) ||
    ((Y19.sub 2).contains s && (Y19.sub 2).contains t))

/-- The guard coded by `Fin 9`: `8` is "no condition", `g < 8` is `in(g)`. -/
def guardOf (g : Fin 9) : Option (Fin 8) := if h : g.val < 8 then some ⟨g.val, h⟩ else none

set_option maxRecDepth 100000 in
theorem opT_fire : ∀ (s t : Fin 8) (g : Fin 9), sibling s t = true → ∀ c : Cfg,
    ∃ c' : Cfg, (Trans.fire ⟨s, t, guardOf g⟩ (ι c)) = (ι c', (opT ⟨s, t, guardOf g⟩ (enc c)).2) ∧
      (opT ⟨s, t, guardOf g⟩ (enc c)).1 = enc c' := by
  decide +kernel

theorem opT_admissible {s t : Fin 8} {g : Fin 9} (h : sibling s t = true) {v : Value (Fin 8)}
    (hv : OrdMeans Y19 tag 0 v) : OrdMeans Y19 tag 0 (opT ⟨s, t, guardOf g⟩ v).1 := by
  obtain ⟨c, rfl⟩ := (means_root_iff v).1 hv
  obtain ⟨c', -, e⟩ := opT_fire s t g h c
  exact (means_root_iff _).2 ⟨c', e.symm⟩

theorem opT_β_commutes (c : Cfg) : opT β (enc c) = (enc (stepβ c).1, (stepβ c).2) := by
  revert c; decide

theorem opT_free_ne : opT β (enc (.C, .E)) ≠ opT βfree (enc (.C, .E)) := by decide

end Cascade.Correspondence.Harel.Configurations
