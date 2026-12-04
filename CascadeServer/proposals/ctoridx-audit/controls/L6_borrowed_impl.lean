inductive Color where | red | green | blue
@[implemented_by Color.ctorIdx._impl] def sneaky : Color → Nat := fun _ => 7
example : sneaky .blue = 7 := rfl
#eval sneaky .blue
