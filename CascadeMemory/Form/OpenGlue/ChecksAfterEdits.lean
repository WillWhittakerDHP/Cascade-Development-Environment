import Form.OpenGlue
import Form.Witness

/-!
# Which checks an edit leaves standing

The realizability check `knownOK` and the resolution check `resolved` ask something of each known connection and, for
`resolved`, of each settled referent (`knownOK_iff`, `resolved_iff`).  Whether a known connection is realizable and
whether a settled referent has a settled holder read only the holders below the referents named, and the licences
between them; whether a known connection is attached reads only its two ends. So when two presentations agree on some
holders (`AgreeOn`), a demand all of whose holders are among these has the same outcome in both (`realizable_congr`,
`settledBelow_congr`), and so does an attachment both of whose ends are (`attached_congr`).

When sides are constant along containment above each holder, the holders below a referent that is not on side `i` are
not on side `i` either (`within_of_constant`), so an edit of the inside leaves the demands on interface and outside
referents standing.  With a whole that has holders on both sides, an edit of one side can make a known connection at the
whole unrealizable (`Straddling.rerun`) or leave the settled whole without a settled holder
(`Straddling.rerun_settled`).
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.ChecksAfterEdits
open _root_.Form _root_.Form.Pres

/-- The holders satisfying `p` are the same in `R` and `R'`, with the same wholes, the same settled existence and the
same licences between them. -/
def AgreeOn (R R' : Pres) (p : ℕ → Prop) : Prop := ∀ h ∈ R.holders ++ R'.holders, p h →
  (h ∈ R.holders ∧ h ∈ R'.holders) ∧ R.ups h = R'.ups h ∧ (h ∈ R.unsettled ↔ h ∈ R'.unsettled) ∧
    ∀ h' ∈ R.holders ++ R'.holders, p h' → R.lic (some h) (some h') = R'.lic (some h) (some h')

/-- Every holder below `x`, in either presentation, satisfies `p`. -/
def Within (R R' : Pres) (p : ℕ → Prop) (x : ℕ) : Prop := ∀ h, h ∈ R.holdersBelow x ∨ h ∈ R'.holdersBelow x → p h

/-- Some licensed connection between holders realizes the known connection `e`. -/
def Realizable (R : Pres) (e : Edge) : Prop :=
  ∃ h ∈ R.holdersBelow e.1, ∃ h' ∈ R.holdersBelow e.2, R.lic (some h) (some h') = true

/-- The known connection `e` is licensed between two holders of settled existence. -/
def Attached (R : Pres) (e : Edge) : Prop :=
  R.attachedB e = true ∧ e.1 ∉ R.unsettled ∧ e.2 ∉ R.unsettled

theorem knownOK_iff (R : Pres) : R.knownOK = true ↔ ∀ e ∈ R.known, Realizable R e := by
  simp only [knownOK, Realizable, holdersBelow, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_filter]
  exact forall₂_congr fun e _ => ⟨fun ⟨h, a, h', b, c, d⟩ => ⟨h, ⟨a, c.1⟩, h', ⟨b, c.2⟩, d⟩,
    fun ⟨h, a, h', b, d⟩ => ⟨h, a.1, h', b.1, ⟨a.2, b.2⟩, d⟩⟩

theorem resolved_iff (R : Pres) : R.resolved = true ↔
    (∀ e ∈ R.known, Attached R e) ∧ ∀ x ∈ R.refs, x ∉ R.unsettled → R.settledBelow x = true := by
  simp only [resolved, Attached, attachedB, settledBelow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, or_iff_not_imp_left]
  exact and_congr_left fun _ => forall₂_congr fun _ _ => by tauto

section
variable {R R' : Pres} {p : ℕ → Prop} (h : AgreeOn R R' p)
include h

theorem holdersBelow_congr {x a : ℕ} (hx : Within R R' p x) : a ∈ R.holdersBelow x ↔ a ∈ R'.holdersBelow x := by
  have key := fun ha => h a ha
  simp only [holdersBelow, List.mem_filter, decide_eq_true_eq, List.mem_append] at key ⊢
  constructor
  · intro ha
    have := key (.inl ha.1) (hx a (.inl (by simpa [holdersBelow] using ha)))
    exact ⟨this.1.2, this.2.1 ▸ ha.2⟩
  · intro ha
    have := key (.inr ha.1) (hx a (.inr (by simpa [holdersBelow] using ha)))
    exact ⟨this.1.1, this.2.1.symm ▸ ha.2⟩

theorem realizable_congr {e : Edge} (h₁ : Within R R' p e.1) (h₂ : Within R R' p e.2) :
    Realizable R e ↔ Realizable R' e := by
  have mem {x a} (ha : a ∈ R.holdersBelow x) : a ∈ R.holders ++ R'.holders :=
    List.mem_append_left _ (List.mem_filter.1 ha).1
  unfold Realizable
  constructor
  · rintro ⟨a, ha, b, hb, hl⟩
    exact ⟨a, (holdersBelow_congr h h₁).1 ha, b, (holdersBelow_congr h h₂).1 hb,
      (h a (mem ha) (h₁ a (.inl ha))).2.2.2 b (mem hb) (h₂ b (.inl hb)) ▸ hl⟩
  · rintro ⟨a, ha', b, hb', hl⟩
    have ha := (holdersBelow_congr h h₁).2 ha'
    have hb := (holdersBelow_congr h h₂).2 hb'
    exact ⟨a, ha, b, hb, ((h a (mem ha) (h₁ a (.inl ha))).2.2.2 b (mem hb) (h₂ b (.inl hb))).trans hl⟩

theorem attached_congr {e : Edge} (h₁ : p e.1) (h₂ : p e.2) : Attached R e ↔ Attached R' e := by
  simp only [Attached, attachedB, Bool.and_eq_true, ← mem_holders]
  constructor <;> rintro ⟨⟨⟨a, b⟩, l⟩, u⟩ <;>
  · have mem {x} (hx : x ∈ R.holders ∨ x ∈ R'.holders) := List.mem_append.2 hx
    have ha := h _ (mem (by simp [a])) h₁
    have hb := h _ (mem (by simp [b])) h₂
    have hl := ha.2.2.2 _ (mem (by simp [b])) h₂
    exact ⟨⟨⟨by simp [ha.1], by simp [hb.1]⟩, by simpa [hl] using l⟩, by simpa [ha.2.2.1, hb.2.2.1] using u⟩

theorem settledBelow_congr {x : ℕ} (hx : Within R R' p x) : R.settledBelow x = R'.settledBelow x := by
  have e (P : Pres) : P.settledBelow x = true ↔ ∃ a ∈ P.holdersBelow x, a ∉ P.unsettled := by
    simp only [settledBelow, holdersBelow, List.any_eq_true, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    exact exists_congr fun _ => by tauto
  rw [Bool.eq_iff_iff, e, e]
  refine exists_congr fun a => ?_
  rw [← holdersBelow_congr h hx]
  exact and_congr_right fun ha =>
    not_congr (h a (List.mem_append_left _ (List.mem_filter.1 ha).1) (hx a (.inl ha))).2.2.1

omit h

theorem within_of_constant {s : ℕ → Open.Side} {i : Open.Side} {x : ℕ}
    (hs : ∀ P ∈ [R, R'], ∀ o ∈ P.holders, ∀ y ∈ P.ups o, s y = s o) (hx : s x ≠ i) : Within R R' (s · ≠ i) x := by
  rintro a (ha | ha) <;> simp only [holdersBelow, List.mem_filter, decide_eq_true_eq] at ha
  · exact hs R (by simp) a ha.1 x ha.2 ▸ hx
  · exact hs R' (by simp) a ha.1 x ha.2 ▸ hx

end

namespace Straddling

/-- A whole `1` with parts `2` and `3`, known to connect to `4`; the part `2` may do so. -/
def R : Pres := ⟨[1, 2, 3, 4], [(2, 1), (3, 1)], [], [2, 3, 4], [], [(1, 4)], [(2, 4)], []⟩
/-- After an edit of the inside `2`: it may no longer connect to `4`. -/
def Edited : Pres := { R with possible := [] }

instance (p : ℕ → Prop) [DecidablePred p] (P Q : Pres) : Decidable (AgreeOn P Q p) := by
  unfold AgreeOn; infer_instance

theorem rerun : AgreeOn R Edited (· ≠ 2) ∧ Edited.known = R.known ∧ R.knownOK = true ∧ Edited.knownOK = false := by
  decide

/-- The whole `1`, settled, with the part `2` settled and the part `3` not. -/
def S : Pres := ⟨[1, 2, 3], [(2, 1), (3, 1)], [], [], [3], [], [], []⟩
/-- After an edit of the inside `2`: its existence is unsettled too. -/
def Unsettled : Pres := { S with unsettled := [2, 3] }

theorem rerun_settled : AgreeOn S Unsettled (· ≠ 2) ∧
    (S.presOK && S.knownOK) = (Unsettled.presOK && Unsettled.knownOK) ∧
    S.resolved = true ∧ Unsettled.resolved = false := by
  decide

end Straddling
end Cascade.Form.OpenGlue.ChecksAfterEdits
