import Cascade.Language.Horn
import Cascade.Support
import CascadeMemory.Language.GapCodes.PairCode

/-!
# Complement tokens in Horn clauses

A disjunction `a ∨ b` of distinct atoms is not Horn along the positive orientation, but the clause `¬a' ∨ ¬b'` on
complement atoms is (`horn_nogood`, `horn_either_iff`).  Where no atom holds together with its complement the
disjunction gives the clause, and where exactly one of each pair holds they are equivalent (`nogood_of_either`,
`either_iff_nogood`).  Without that the clause does not give the disjunction: they part in a case where none of the four
atoms holds (`exists_nogood_not_either`).

Sources report atoms, over an interval family with negative clauses, among them the exclusions `¬a ∨ ¬a'`.  If the
family is nonempty, exactly the reported atoms hold throughout it (`forall_holds_iff`), and a disjunction holds
throughout exactly when one of its atoms does (`forall_either_iff`): the clause `¬a' ∨ ¬b'`, itself negative, does
not supply it.  Withdrawing a source of `a` then switches off the token of `a` alone, unless another source reports it
(`tokens_withdraw`), and accepting `a` where `a'` is reported leaves no case (`accept_excluded`).
-/

set_option autoImplicit false

namespace Cascade.Language.ComplementTokens

open GapCodes (Bivalent withdrawR)

variable {σ : Signature} {E : Type} {a a' b b' : σ.rel × List E}

/-- `a ∨ b`. -/
def either (a b : σ.rel × List E) : Clause σ E := [⟨true, a⟩, ⟨true, b⟩]

/-- `¬a ∨ ¬b`. -/
def nogood (a b : σ.rel × List E) : Clause σ E := [⟨false, a⟩, ⟨false, b⟩]

theorem horn_nogood : (nogood a b).Horn fun _ => true := by simp [nogood, Clause.Horn, Literal.Rises]

theorem horn_either_iff : (either a b).Horn (fun _ => true) ↔ a = b := by
  constructor
  · intro h; simpa using h ⟨true, a⟩ (by simp [either]) ⟨true, b⟩ (by simp [either]) rfl rfl
  · rintro rfl; simp [either, Clause.Horn]

open Classical in
/-- Which of `a` and `a'` hold in every member of `F`. -/
noncomputable def tokens (F : Set (Interp σ E)) (a a' : σ.rel × List E) : Bool × Bool :=
  (decide (∀ J ∈ F, J.holds a.1 a.2), decide (∀ J ∈ F, J.holds a'.1 a'.2))

theorem either_holds {X : σ.rel → List E → Prop} : (either a b).Holds X ↔ X a.1 a.2 ∨ X b.1 b.2 := by
  simp [either, Clause.Holds, Literal.Holds]

theorem nogood_holds {X : σ.rel → List E → Prop} : (nogood a b).Holds X ↔ ¬ (X a.1 a.2 ∧ X b.1 b.2) := by
  simp [nogood, Clause.Holds, Literal.Holds, imp_iff_not_or]

theorem nogood_of_either {X : σ.rel → List E → Prop} (ha : (nogood a a').Holds X) (hb : (nogood b b').Holds X)
    (h : (either a b).Holds X) : (nogood a' b').Holds X := by
  simp only [either_holds, nogood_holds] at *; tauto

theorem either_iff_nogood {J : Interp σ E} (ha : Bivalent (tokens {J} a a')) (hb : Bivalent (tokens {J} b b')) :
    (either a b).Holds J.holds ↔ (nogood a' b').Holds J.holds := by
  have h := Bool.eq_iff_iff.1 (GapCodes.or_iff_nogood_of_bivalent _ _ ha hb)
  simp only [tokens, Set.mem_singleton_iff, forall_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  rw [either_holds, nogood_holds, h, Classical.not_and_iff_not_or_not]

section Reports
variable {Src : Type} (base : Interp σ E) (up : σ.rel → List E → Prop) (Cs : Set (Clause σ E))
  (atom : Src → σ.rel × List E) (S : Set Src)

/-- The cases left by the clauses `Cs` when the sources in `S` are accepted, `s` reporting `atom s`. -/
def reported : Set (Interp σ E) :=
  Support.fam (Clause.family base (fun _ _ => False) up Cs) (fun s J => J.holds (atom s).1 (atom s).2) S

variable {base up Cs atom S}

theorem least_mem (hCs : ∀ c ∈ Cs, ∀ l ∈ c, l.sign = false) (hne : (reported base up Cs atom S).Nonempty) :
    { base with holds := fun r es => ∃ s ∈ S, atom s = (r, es) } ∈ reported base up Cs atom S := by
  obtain ⟨J, ⟨⟨-, -, -, hup⟩, hc⟩, hS⟩ := hne
  have le : ∀ r es, (∃ s ∈ S, atom s = (r, es)) → J.holds r es := by
    rintro r es ⟨s, hs, e⟩; simpa [e] using hS s hs
  refine ⟨⟨⟨rfl, rfl, fun _ _ h => h.elim, fun r es h => hup r es (le r es h)⟩, fun c h => ?_⟩,
    fun s hs => ⟨s, hs, rfl⟩⟩
  obtain ⟨l, hl, hJ⟩ := hc c h
  refine ⟨l, hl, ?_⟩
  simp only [Literal.Holds, hCs c h l hl] at hJ ⊢
  exact fun h => hJ (le _ _ h)

theorem forall_holds_iff (hCs : ∀ c ∈ Cs, ∀ l ∈ c, l.sign = false) (hne : (reported base up Cs atom S).Nonempty) :
    (∀ J ∈ reported base up Cs atom S, J.holds a.1 a.2) ↔ ∃ s ∈ S, atom s = a :=
  ⟨fun h => h _ (least_mem hCs hne), fun ⟨s, hs, e⟩ _ hJ => e ▸ hJ.2 s hs⟩

theorem forall_either_iff (hCs : ∀ c ∈ Cs, ∀ l ∈ c, l.sign = false) (hne : (reported base up Cs atom S).Nonempty) :
    (∀ J ∈ reported base up Cs atom S, (either a b).Holds J.holds) ↔
      (∀ J ∈ reported base up Cs atom S, J.holds a.1 a.2) ∨ ∀ J ∈ reported base up Cs atom S, J.holds b.1 b.2 := by
  simp only [either_holds]
  refine ⟨fun h => ?_, fun h J hJ => h.imp (· J hJ) (· J hJ)⟩
  rw [forall_holds_iff hCs hne, forall_holds_iff hCs hne]
  exact h _ (least_mem hCs hne)

theorem exists_nogood_not_either (hCs : ∀ c ∈ Cs, ∀ l ∈ c, l.sign = false)
    (hne : (reported base up Cs atom S).Nonempty) (hS : ∀ s ∈ S, atom s ≠ a ∧ atom s ≠ b ∧ atom s ≠ a') :
    ∃ J ∈ reported base up Cs atom S, (nogood a' b').Holds J.holds ∧ ¬ (either a b).Holds J.holds := by
  refine ⟨_, least_mem hCs hne, nogood_holds.2 ?_, fun h => (either_holds.1 h).elim ?_ ?_⟩
  · rintro ⟨⟨s, hs, e⟩, -⟩; exact (hS s hs).2.2 e
  · rintro ⟨s, hs, e⟩; exact (hS s hs).1 e
  · rintro ⟨s, hs, e⟩; exact (hS s hs).2.1 e

open Classical in
theorem tokens_withdraw (hCs : ∀ c ∈ Cs, ∀ l ∈ c, l.sign = false) (hne : (reported base up Cs atom S).Nonempty)
    {s : Src} (hs : atom s = a) (ha : a' ≠ a) :
    tokens (reported base up Cs atom (S \ {s})) a a' =
      if ∃ t ∈ S \ {s}, atom t = a then tokens (reported base up Cs atom S) a a'
      else withdrawR (tokens (reported base up Cs atom S) a a') := by
  have hne' := hne.mono (Support.fam_anti (Set.diff_subset (t := {s})))
  have h' : (∃ t ∈ S \ {s}, atom t = a') ↔ ∃ t ∈ S, atom t = a' :=
    ⟨fun ⟨t, ht, e⟩ => ⟨t, ht.1, e⟩, fun ⟨t, ht, e⟩ => ⟨t, ⟨ht, fun h => ha (e ▸ h ▸ hs)⟩, e⟩⟩
  simp only [tokens, forall_holds_iff hCs hne, forall_holds_iff hCs hne', h', withdrawR]
  split_ifs with h
  · have : ∃ t ∈ S, atom t = a := let ⟨t, ht, e⟩ := h; ⟨t, ht.1, e⟩
    simp only [h, this]
  · simp only [h, decide_false]

theorem accept_excluded (hC : nogood a a' ∈ Cs) {s t : Src} (hs : atom s = a) (ht : t ∈ S) (ht' : atom t = a') :
    reported base up Cs atom (insert s S) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hJ => nogood_holds.1 (hJ.1.2 _ hC)
    ⟨hs ▸ hJ.2 s (.inl rfl), ht' ▸ hJ.2 t (.inr ht)⟩

end Reports

end Cascade.Language.ComplementTokens
