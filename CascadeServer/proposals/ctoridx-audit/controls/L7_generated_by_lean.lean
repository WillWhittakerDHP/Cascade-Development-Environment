-- Lean's own generator, called by hand after genCtorIdx was off: identical to the generated pair
set_option genCtorIdx false in
inductive C where | a | b | c
run_meta Lean.mkCtorIdx `C
example : C.ctorIdx .c = 2 := rfl
#eval C.ctorIdx .c
