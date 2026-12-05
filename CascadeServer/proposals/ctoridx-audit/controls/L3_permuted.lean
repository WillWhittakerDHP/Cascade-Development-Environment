set_option genCtorIdx false in
inductive C where | a | b | c
unsafe def C.ctorIdx._impl : C → Nat := fun x => getObjTagNat x
@[implemented_by C.ctorIdx._impl] def C.ctorIdx : C → Nat := fun x => C.casesOn (motive := fun _ => Nat) x 2 1 0
example : C.ctorIdx .c = 0 := rfl
#eval C.ctorIdx .c
