import Combined.Public

/-!
# The slack of the direct path's certificates

An answered run of `Combined.Public.runT` counts at most its certificate `C` (`Combined.Public.runT_answered`).  Putting
`k` entries with other names before the catalogue raises the count and the certificate of the same answer by exactly
`2 * k`, as long as the raised allowance is below `cap` (`runT_padded`).  So `C - work` stays constant along such a
family.

The two saturating evaluators of a certificate, `Combined.Public.gsat` and `NE.satC`, do not have one count
(`gsat_work_add_one`): `gsat` charges two steps more at each sum and product.
-/

set_option autoImplicit false

namespace Cascade.Ops.CertificateSlack

open Prep Reduce Combined Combined.Public
open _root_.Ops

theorem gsat_work_add_one : ∀ e : NE, (gsat e).work + 1 = e.satC.work + e.nodes
  | .lit _ => rfl
  | .pow2 _ => rfl
  | .add a b => by
    have := gsat_work_add_one a; have := gsat_work_add_one b; simp only [gsat, NE.satC, NE.nodes]; omega
  | .mul a b => by
    have := gsat_work_add_one a; have := gsat_work_add_one b; simp only [gsat, NE.satC, NE.nodes]; omega

theorem preTE_shift (p ap j fs dl R k) : (preTE p ap (j + k) fs dl R).eval = (preTE p ap j fs dl R).eval + 2 * k := by
  simp only [preTE, prefE, shapeE, NE.eval_add', NE.eval_mul', L, NE.eval_lit, NE.eval_ofNat]; ring

theorem runCore_shift {I : Input} {sh : Shape} {j fs dl : ℕ} {p : Params} {t ps Tarr ap} {B k : ℕ} {v pl C tr}
    (hB : B + 2 * k < cap) (h : (runCore I sh j fs dl p t ps Tarr ap B).val = (.answered v pl C, tr)) :
    runCore I sh (j + k) fs dl p t ps Tarr ap (B + 2 * k) =
      ⟨(.answered v pl (C + 2 * k), tr), (runCore I sh j fs dl p t ps Tarr ap B).work⟩ := by
  have hw R : (gsat (preTE p ap (j + k) fs dl R)).work = (gsat (preTE p ap j fs dl R)).work := rfl
  have hv R := gsat_val (preTE p ap (j + k) fs dl R)
  have hv' R := gsat_val (preTE p ap j fs dl R)
  have hg e c : gAdd (min cap e) c = min cap (e + c) := by unfold gAdd; split <;> omega
  simp only [preTE_shift] at hv
  unfold runCore at h ⊢
  simp only [hv, hv', hw, hg] at h ⊢
  split_ifs at h with h1 h2 h3 <;> cases h
  rw [if_neg (by simp at h1 ⊢; omega), if_neg h2, if_neg (by omega), if_neg h1, if_neg h2, if_neg h3]
  congr 4
  omega

theorem findIdxC_add {α : Type} (p : α → Bool) (k : ℕ) : ∀ (l : List α) (i : ℕ),
    findIdxC p l (i + k) = ⟨(findIdxC p l i).val.map (Prod.map id (· + k)), (findIdxC p l i).work⟩
  | [], _ => rfl
  | a :: l, i => by
    simp only [findIdxC, show i + k + 1 = i + 1 + k by omega, findIdxC_add p k l]
    split <;> rfl

theorem runT_padded {S S₀ : Catalogue} {I : Input} {r : Request} {B C : ℕ} {v pl tr}
    (h₀ : ∀ sh, shapeOf S r = some sh → ∀ q ∈ S₀, q.1 ≠ sh.name) (hB : B + 2 * S₀.length < cap)
    (h : (runT S I r B).val = (.answered v pl C, tr)) :
    runT (S₀ ++ S) I r (B + 2 * S₀.length) =
      ⟨(.answered v pl (C + 2 * S₀.length), tr), (runT S I r B).work + 2 * S₀.length⟩ := by
  unfold runT at h ⊢
  rcases hs : (shapeT S r).val with _ | ⟨sh, j, fs, dl⟩
  · simp [hs] at h
  have hsh := (shapeT_some hs).1
  have h₀' : ∀ q ∈ S₀, (fun p : ℕ × Supply => p.1 == sh.name) q = false := fun q hq => by simpa using h₀ sh hsh q hq
  obtain ⟨hp, ha, -, hb, hl⟩ := shapeOf_spec hsh
  have hl' : (lookupC S sh.name).val = some (.link sh.edges sh.ℓ sh.dm) := (lookupC_val ..).trans hl
  have hc : shapeC (S₀ ++ S) r = ⟨some sh, (shapeC S r).work + S₀.length⟩ := by
    rw [← show (shapeC S r).val = some sh from hsh]
    simp only [lookupC] at hl'
    unfold shapeC lookupC
    rw [hp, hb]
    simp only [findC_append_none _ _ _ h₀', presupAtomsC_val, ha, hl', Costed.mk.injEq, true_and]
    omega
  have hT : shapeT (S₀ ++ S) r = ⟨some (sh, j + S₀.length, fs, dl), (shapeT S r).work + 2 * S₀.length⟩ := by
    unfold shapeT at hs ⊢
    rw [hc]
    simp only [show (shapeC S r).val = some sh from hsh, findIdxC_append_none _ _ _ _ h₀', findIdxC_add] at hs ⊢
    cases hx : (findIdxC (fun p : ℕ × Supply => p.1 == sh.name) S 0).val with
    | none =>
      have := findIdxC_fst (fun p : ℕ × Supply => p.1 == sh.name) S 0
      obtain ⟨a, ha⟩ : ∃ a, S.find? (fun p => p.1 == sh.name) = some (a, .link sh.edges sh.ℓ sh.dm) := by
        simpa [lookupC] using hl'
      rw [hx, findC_val, ha] at this
      cases this
    | some q =>
      simp_all
      omega
  simp only [hT, hs] at h ⊢
  split at h
  · cases h
  · rename_i had
    simp only [runCore_shift hB h]
    congr 1
    omega

end Cascade.Ops.CertificateSlack
