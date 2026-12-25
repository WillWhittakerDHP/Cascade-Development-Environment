import CascadeMemory.Form.Splits.RelativeSplits

/-!
# The partial tables on three bits with both gates

Of the `3 ^ 8` partial tables on three bits, exactly 192 have a proper relative AND split, a proper relative OR split
and a verdict-changing admitted flip in every bit (`card_bothGates`): 48 with four admitted rows, 96 with five and 48
with six.  By `classification` and `RoleForm.majority` they are 48 cores, one for each choice of roles and
polarities.  Each core has the rows `(L, H, Z) = 001, 100, 101, 110` with the majority as verdict, and to it the rows
`000` (no) and `111` (yes) may be added.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RelativeSplit.Bool3

/-- A partial table on three bits with proper relative AND and OR splits and an admitted flip in every bit. -/
def BothGates (t : B3 → Option Bool) : Prop :=
  let Γ := {x | (t x).isSome}
  let Q := fun x => (t x).getD false
  (AndSplit1 Γ Q ∨ AndSplit2 Γ Q ∨ AndSplit3 Γ Q) ∧ (OrSplit1 Γ Q ∨ OrSplit2 Γ Q ∨ OrSplit3 Γ Q) ∧
    Flip1 Γ Q ∧ Flip2 Γ Q ∧ Flip3 Γ Q

/-- The table with roles `ℓ, h, z` at the coordinates `c` and polarities `p`; `o` says whether the rows `000` and `111`
are admitted. -/
def coreTable (c : Fin 3 × Fin 3 × Fin 3) (p : B3) (o : Bool × Bool) (x : B3) : Option Bool :=
  match ori p.1 c.1 x, ori p.2.1 c.2.1 x, ori p.2.2 c.2.2 x with
  | false, true, _ => none
  | false, false, false => if o.1 then some false else none
  | true, true, true => if o.2 then some true else none
  | l, h, z => some (l && (h || z))

def roles : Finset ((Fin 3 × Fin 3 × Fin 3) × B3 × Bool × Bool) :=
  {a | a.1.1 ≠ a.1.2.1 ∧ a.1.1 ≠ a.1.2.2 ∧ a.1.2.1 ≠ a.1.2.2}

theorem bothGates_iff (t : B3 → Option Bool) : BothGates t ↔ ∃ a ∈ roles, coreTable a.1 a.2.1 a.2.2 = t := by
  refine (classification _ _).trans ?_
  simp only [roles, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, k, hij, hik, hjk, pl, ph, pz, h, ⟨a, ha, a1, a2, a3⟩, ⟨b, hb, b1, b2, b3⟩,
      ⟨c, hc, c1, c2, c3⟩, d, hd, d1, d2, d3⟩
    have inj : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ (pl ph pz : Bool) (x y : B3), ori pl i x = ori pl i y →
      ori ph j x = ori ph j y → ori pz k x = ori pz k y → x = y := by decide +kernel
    have inj := inj i j k hij hik hjk pl ph pz
    let row (b : Bool) : Bool := decide (∃ y, (t y).isSome ∧ ori pl i y = b ∧ ori ph j y = b ∧ ori pz k y = b)
    refine ⟨i, j, k, pl, ph, pz, row false, row true, ⟨hij, hik, hjk⟩, funext fun x => ?_⟩
    have hrow (b) (h1 : ori pl i x = b) (h2 : ori ph j x = b) (h3 : ori pz k x = b) : row b = (t x).isSome := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact ⟨fun ⟨y, hy, e1, e2, e3⟩ => inj y x (e1.trans h1.symm) (e2.trans h2.symm) (e3.trans h3.symm) ▸ hy,
        fun hx => ⟨x, hx, h1, h2, h3⟩⟩
    have ia (h1 : ori pl i x = false) (h2 : ori ph j x = false) (h3 : ori pz k x = true) : (t x).isSome :=
      inj a x (a1.trans h1.symm) (a2.trans h2.symm) (a3.trans h3.symm) ▸ ha
    have ib (h1 : ori pl i x = true) (h2 : ori ph j x = false) (h3 : ori pz k x = false) : (t x).isSome :=
      inj b x (b1.trans h1.symm) (b2.trans h2.symm) (b3.trans h3.symm) ▸ hb
    have ic (h1 : ori pl i x = true) (h2 : ori ph j x = false) (h3 : ori pz k x = true) : (t x).isSome :=
      inj c x (c1.trans h1.symm) (c2.trans h2.symm) (c3.trans h3.symm) ▸ hc
    have id (h1 : ori pl i x = true) (h2 : ori ph j x = true) (h3 : ori pz k x = false) : (t x).isSome :=
      inj d x (d1.trans h1.symm) (d2.trans h2.symm) (d3.trans h3.symm) ▸ hd
    have hx : (t x).isSome → _ := h x
    have h0 := hrow false
    have h1 := hrow true
    unfold coreTable
    dsimp only at hx ⊢
    clear hrow h
    generalize ori pl i x = l, ori ph j x = m, ori pz k x = z, t x = o, row false = u, row true = v at *
    clear * - hx h0 h1 ia ib ic id
    rcases l with _ | _ <;> rcases m with _ | _ <;> rcases z with _ | _ <;> rcases o with _ | _ | _ <;> simp_all
  · rintro ⟨i, j, k, pl, ph, pz, lo, hi, ⟨hij, hik, hjk⟩, rfl⟩
    refine ⟨i, j, k, hij, hik, hjk, pl, ph, pz, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Set.mem_setOf_eq] <;>
      revert i j k pl ph pz lo hi <;> decide +kernel

theorem coreTable_injOn : Set.InjOn (fun a : (Fin 3 × Fin 3 × Fin 3) × B3 × Bool × Bool =>
    coreTable a.1 a.2.1 a.2.2) roles := by
  let digit (o : Option Bool) : ℕ := o.elim 0 fun b => b.toNat + 1
  let code (t : B3 → Option Bool) : ℕ := [(false, false, false), (false, false, true), (false, true, false),
    (false, true, true), (true, false, false), (true, false, true), (true, true, false), (true, true, true)].foldl
      (fun n x => 3 * n + digit (t x)) 0
  have : (roles.val.map fun a => code (coreTable a.1 a.2.1 a.2.2)).Nodup := by decide +kernel
  exact fun a ha b hb e => Multiset.inj_on_of_nodup_map this a ha b hb (congrArg code e)

theorem card_bothGates : {t | BothGates t}.ncard = 192 ∧
    {t | BothGates t ∧ Finset.card {x | (t x).isSome} = 4}.ncard = 48 ∧
    {t | BothGates t ∧ Finset.card {x | (t x).isSome} = 5}.ncard = 96 ∧
    {t | BothGates t ∧ Finset.card {x | (t x).isSome} = 6}.ncard = 48 := by
  have h (P : (B3 → Option Bool) → Prop) [DecidablePred P] :
      {t | BothGates t ∧ P t}.ncard = (roles.filter fun a => P (coreTable a.1 a.2.1 a.2.2)).card := by
    rw [← Finset.card_image_of_injOn (coreTable_injOn.mono fun a ha => (Finset.mem_filter.1 ha).1),
      ← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun t => ?_)
    simp only [bothGates_iff, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image]
    exact ⟨fun ⟨⟨a, ha, e⟩, hP⟩ => ⟨a, ⟨ha, e ▸ hP⟩, e⟩, fun ⟨a, ⟨ha, hP⟩, e⟩ => ⟨⟨a, ha, e⟩, e ▸ hP⟩⟩
  refine ⟨by simpa using (h fun _ => True).trans (by decide +kernel),
    (h _).trans ?_, (h _).trans ?_, (h _).trans ?_⟩ <;>
    decide +kernel

end Cascade.Form.Splits.RelativeSplit.Bool3
