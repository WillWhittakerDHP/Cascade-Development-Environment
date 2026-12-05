set_option genCtorIdx false in
inductive C where | a | b | c
unsafe def C.ctorIdx._impl : C → Nat := fun x => getObjTagNat x + 1
@[implemented_by C.ctorIdx._impl] def C.ctorIdx : C → Nat := fun x => C.casesOn (motive := fun _ => Nat) x 0 1 2
example : C.ctorIdx .c = 2 := rfl
#eval C.ctorIdx .c
