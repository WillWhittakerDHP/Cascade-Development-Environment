import Organization.CellScope

/-!
# When a perspective's coverage flag decodes a partial record

A record says of each class and bearer *yes*, *no* or nothing.  Its signed encoding has two classes for each class `j`,
"in `j`" (`2j`) and "not in `j`" (`2j + 1`), in a perspective chosen by `tag`.  Classes sharing a perspective see the
same coverage flag, "in some class of this perspective".  On the listed bearers that flag says for every class whether
the record decides it iff classes with the same tag are decided at the same bearers (`signed_exact_iff`), as with one
perspective for each class (`tag = id`).  The two sign classes of a class return every entry, whatever the tags
(`signed_pair_readback`).
-/

namespace Cascade.Organization.CellScope.SignedCoverage

open _root_.Organization.CellGen

/-- A record over classes and bearers: `some true` decided in, `some false` decided not in, `none` open. -/
abbrev Record := Nat → Nat → Option Bool

/-- Both signs of class `j` receive the perspective `tag j`. -/
def signed (n np : Nat) (tag : Nat → Nat) (bs : List Nat) (r : Record) : Spec :=
  ⟨np, (List.range (2*n)).map (fun k => tag (k/2)), bs,
    fun k b => if k%2 = 0 then r (k/2) b == some true else r (k/2) b == some false⟩

theorem signed_covered_iff (n np : Nat) (tag : Nat → Nat) (bs : List Nat) (r : Record) (p b : Nat) :
    (signed n np tag bs r).inPersp p b = true ↔
      ∃ j < n, tag j = p ∧ (r j b).isSome = true := by
  have hklen : (signed n np tag bs r).K = 2*n := by simp [signed, Spec.K]
  have htag (k : Nat) (hk : k < 2*n) :
      (signed n np tag bs r).ks.getD k 0 = tag (k/2) := by
    simp [signed, List.getD_eq_getElem?_getD, hk]
  unfold Spec.inPersp
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [List.mem_range, hklen] at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨k/2, by omega, (htag k hk).symm.trans h.1, ?_⟩
    have h' := h.2
    rw [signed] at h'
    cases hr : r (k/2) b with
    | none => simp [hr] at h'
    | some v => rfl
  · rintro ⟨j, hj, hjp, h⟩
    cases hr : r j b with
    | none => simp [hr] at h
    | some v =>
      cases v with
      | false =>
        have hk : 2*j+1 < 2*n := by omega
        refine ⟨2*j+1, by rwa [List.mem_range, hklen], ?_⟩
        rw [htag _ hk]
        have hd : (2*j+1)/2=j := by omega
        have hm : (2*j+1)%2=1 := by omega
        simp [signed, hd, hm, hr, hjp]
      | true =>
        have hk : 2*j < 2*n := by omega
        refine ⟨2*j, by rwa [List.mem_range, hklen], ?_⟩
        rw [htag _ hk]
        have hd : (2*j)/2=j := by omega
        have hm : (2*j)%2=0 := by omega
        simp [signed, hd, hm, hr, hjp]

theorem signed_exact_iff (n np : Nat) (tag : Nat → Nat) (bs : List Nat) (r : Record) :
    (∀ j < n, ∀ b ∈ bs, ((signed n np tag bs r).inPersp (tag j) b = true ↔
      (r j b).isSome = true)) ↔
    (∀ i < n, ∀ j < n, tag i = tag j → ∀ b ∈ bs, (r i b).isSome = (r j b).isSome) := by
  constructor
  · intro h i hi j hj hij b hb
    have e := (h i hi b hb).symm.trans (hij ▸ h j hj b hb)
    cases h1 : (r i b).isSome <;> cases h2 : (r j b).isSome <;> simp_all
  · intro h j hj b hb
    rw [signed_covered_iff]
    constructor
    · rintro ⟨i, hi, hij, hdec⟩
      rw [← h i hi j hj hij b hb]; exact hdec
    · exact fun hdec => ⟨j, hj, rfl, hdec⟩

theorem signed_pair_readback (n np : Nat) (tag : Nat → Nat) (bs : List Nat) (r : Record) (k b : Nat) :
    (if (signed n np tag bs r).cls (2*k) b then some true
     else if (signed n np tag bs r).cls (2*k+1) b then some false
     else none) = r k b := by
  have d₀ : 2*k/2 = k := by omega
  have d₁ : (2*k+1)/2 = k := by omega
  have m₀ : 2*k%2 = 0 := by omega
  have m₁ : (2*k+1)%2 = 1 := by omega
  cases hr : r k b with
  | none => simp [signed, d₀, d₁, m₀, m₁, hr]
  | some v => cases v <;> simp [signed, d₀, d₁, m₀, m₁, hr]

end Cascade.Organization.CellScope.SignedCoverage
