import Organization.CellScope

/-! Retrospective extension of the signed per-class encoding in the detached
N-r2 repair. Classes sharing a perspective see the same coverage flag.
We characterize when that flag decodes a supplied partial record entrywise. -/

namespace VersionNRecovery

open Organization.CellGen

abbrev Record := Nat → Nat → Option Bool

/-- Both signs of class j receive its chosen perspective. -/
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

/-- On the listed bearers, coverage decodes the decided/open bit at every
class precisely when equal tags imply equal decision domains. -/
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

/-- Different decision domains force different tags in every entrywise-exact
signed grouping. Conversely, assigning classes by their decision domains
is exact, as given by the reverse direction of signed_exact_iff. -/
theorem incompatible_domains_separate {n np i j b : Nat} {tag : Nat → Nat} {bs : List Nat} {r : Record}
    (hex : ∀ k < n, ∀ x ∈ bs, ((signed n np tag bs r).inPersp (tag k) x = true ↔
      (r k x).isSome = true))
    (hi : i < n) (hj : j < n) (hb : b ∈ bs) (hne : (r i b).isSome ≠ (r j b).isSome) :
    tag i ≠ tag j := fun hij => hne ((signed_exact_iff n np tag bs r).1 hex i hi j hj hij b hb)

/-- If a reader may inspect *both* sign classes, the signed structure itself
retains every entry, regardless of the perspective grouping. The grouping
criterion above concerns a different channel: one coverage flag per tag. -/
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

end VersionNRecovery
