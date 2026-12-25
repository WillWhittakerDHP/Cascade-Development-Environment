/-!
# A file that must not compile

The proof is wrong.  If this file compiles, proofs are not being checked.
-/

set_option autoImplicit false

example : 2 + 2 = 5 := by decide
