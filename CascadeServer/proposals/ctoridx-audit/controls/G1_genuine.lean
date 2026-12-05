inductive Color where | red | green | blue
inductive Tree (α : Type) where | leaf | node (l : Tree α) (a : α) (r : Tree α)
inductive Vec (α : Type) : Nat → Type where | nil : Vec α 0 | cons : α → Vec α n → Vec α (n+1)
mutual
inductive Ev : Type where | z | s (o : Od)
inductive Od : Type where | s (e : Ev) | t
end
inductive Rose where | mk (kids : List Rose) | tip
universe u
inductive Two (α : Type u) where | a (x : α) | b
structure Pt where (x y : Nat)
inductive OneC where | mk (n : Nat)
