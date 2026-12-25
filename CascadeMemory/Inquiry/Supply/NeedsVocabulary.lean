import Inquiry.Supply

/-!
# The need list reads only the declared vocabulary

`Inquiry.needs` depends on the input only through its description bound, the number of blobs of its organization and
its laws (`needs_congr`), and so does the need list of a question (`questionNeeds_congr`); reports, policy,
constraints and candidate lists do not enter them.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Supply

open _root_.Inquiry

theorem needs_congr (I I' : Input) (hn : I'.nDesc = I.nDesc) (ho : I'.org.n = I.org.n) (hl : I'.laws = I.laws)
    (nL dep : Nat) (φ : Fml) : needs I' nL dep φ = needs I nL dep φ := by
  have eT : needsT I' = needsT I := by funext dep t; cases t <;> simp [needsT, hn]
  have eB : blobNeed I' = blobNeed I := by funext X; simp [blobNeed, ho]
  have eL : lawNeed I' = lawNeed I := by funext nL i args; simp [lawNeed, hl]
  induction φ generalizing dep <;> simp only [needs, *]

theorem questionNeeds_congr (I I' : Input) (hn : I'.nDesc = I.nDesc) (ho : I'.org.n = I.org.n) (hl : I'.laws = I.laws)
    (q : Question) : questionNeeds I' q = questionNeeds I q := by
  simp only [questionNeeds, needs_congr I I' hn ho hl, hl]

end Cascade.Inquiry.Supply
