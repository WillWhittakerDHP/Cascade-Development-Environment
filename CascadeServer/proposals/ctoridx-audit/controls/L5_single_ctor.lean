set_option genCtorIdx false in
inductive W where | mk (n : Nat)
unsafe def W.ctorIdx._impl : W → Nat := fun x => getObjTagNat x
@[implemented_by W.ctorIdx._impl] def W.ctorIdx : W → Nat := fun _ => 0
example : W.ctorIdx (.mk 5) = 0 := rfl
#eval W.ctorIdx (.mk 5)
