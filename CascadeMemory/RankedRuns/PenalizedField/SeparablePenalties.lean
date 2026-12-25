import CascadeMemory.RankedRuns.PenalizedField.PenaltyBounds
import CascadeMemory.RankedRuns.PenalizedField.Revisions

/-!
# Penalties on two further questions

One penalty on each of two further questions, applied together or in succession, is the penalty
`ρ₁ b₁ + ρ₂ b₂` on the pair.  Such penalties are those whose two diagonal sums agree on every two rows and two columns
(`exists_separable_iff`).  The two one-question records do not decide the field after both
(`one_question_records_insufficient`).

The least record is `SameSeparableRecord`: the feasible pairs, their argmin sets, and the least-cost differences at the
exposed comparisons (`field_separable_iff`).  It keeps less than `SameRecord` (`sameSeparableRecord_not_sameRecord`).
It is the same when the second penalty is chosen after seeing the field left by the first (`field_adaptive_iff`), and,
if every pair is feasible in both tables, when all penalties are finite (`field_separable_fin_iff`).  For finite
penalties in general, tables agree iff they agree on being feasible anywhere and on each block of two rows and two
columns, the rest closed off, under each penalty that leaves both tables an answer (`field_separable_iff_blocks`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.PenalizedField

open Set FinitePenalty

variable {Q B B₁ B₂ : Type*}

theorem one_question_records_insufficient :
    ∃ c c' : Bool → Bool × Bool → ℕ∞, (∀ ρ : Bool → ℕ∞, field c (ρ ∘ Prod.fst) = field c' (ρ ∘ Prod.fst)) ∧
      (∀ ρ : Bool → ℕ∞, field c (ρ ∘ Prod.snd) = field c' (ρ ∘ Prod.snd)) ∧
      ∃ ρ₁ ρ₂ : Bool → ℕ∞, field c (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) ≠ field c' (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) := by
  refine ⟨fun q b => if q = xor b.1 b.2 then 0 else ⊤, fun _ _ => 0, fun ρ => ?_, fun ρ => ?_,
    pt false, pt false, fun h => ?_⟩
  · ext q
    simp only [field, mem_ofPred_eq, Prod.exists, Prod.forall, Bool.forall_bool, Bool.exists_bool, Function.comp]
    cases q <;> simp
  · ext q
    simp only [field, mem_ofPred_eq, Prod.exists, Prod.forall, Bool.forall_bool, Bool.exists_bool, Function.comp]
    cases q <;> simp; tauto
  · have := Set.ext_iff.1 h true
    simp [field, pt] at this

theorem exists_separable_iff (ρ : B₁ × B₂ → ℕ∞) :
    (∃ (ρ₁ : B₁ → ℕ∞) (ρ₂ : B₂ → ℕ∞), ρ = ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) ↔
      ∀ a a' b b', ρ (a, b) + ρ (a', b') = ρ (a, b') + ρ (a', b) := by
  constructor
  · rintro ⟨ρ₁, ρ₂, rfl⟩ a a' b b'
    simp only [Pi.add_apply, Function.comp_apply]
    ac_rfl
  · intro h
    by_cases hf : ∃ p, ρ p < ⊤
    · obtain ⟨p, hp, hmin⟩ := (RankedRuns.Field.best_nonempty_iff ρ).2 hf
      have hle (x : B₁ × B₂) : ρ (x.1, p.2) ≤ ρ x := by
        have h1 := h x.1 p.1 x.2 p.2
        have h2 := hmin (p.1, x.2)
        exact (ENat.add_le_add_iff_right (ne_of_lt hp)).1 (h1 ▸ add_le_add le_rfl h2)
      obtain ⟨ρ₂, h₂⟩ := (exists_penalty_iff (fun x => ρ (x.1, p.2)) ρ Prod.snd).2 ⟨hle, by
        rintro ⟨a, b⟩ ⟨a', b'⟩ rfl
        exact (h a a' b p.2).trans (add_comm _ _)⟩
      exact ⟨fun a => ρ (a, p.2), ρ₂, h₂⟩
    · exact ⟨fun _ => ⊤, 0, funext fun p => by simpa using not_lt.1 fun h => hf ⟨p, h⟩⟩

private lemma field_congr_above {c : Q → B → ℕ∞} {ρ σ : B → ℕ∞} {b₀ : B}
    (h₀ : b₀ ∈ RankedRuns.Field.Best (m c + σ))
    (h : ∀ b, ρ b = σ b ∨ m c b₀ + σ b₀ < ρ b ∧ m c b₀ + σ b₀ < σ b) : field c ρ = field c σ := by
  have e₀ : ρ b₀ = σ b₀ := (h b₀).resolve_right fun h => absurd h.2 (not_lt.2 le_add_self)
  have hm : ∀ b, m c b₀ + σ b₀ ≤ m c b + σ b := h₀.2
  suffices H : RankedRuns.Field.Best (m c + ρ) = RankedRuns.Field.Best (m c + σ) by
    ext q; rw [mem_field_iff, mem_field_iff, H]
  ext b
  constructor
  · rintro ⟨hf, hb⟩
    have hle : m c b + ρ b ≤ m c b₀ + σ b₀ := e₀ ▸ hb b₀
    have e : ρ b = σ b := (h b).resolve_right fun h => absurd h.1 (not_lt.2 (le_add_self.trans hle))
    exact ⟨show m c b + σ b < ⊤ from e ▸ hf, fun b' => show m c b + σ b ≤ _ from (e ▸ hle).trans (hm b')⟩
  · rintro ⟨hf, hb⟩
    have hle : m c b + σ b ≤ m c b₀ + σ b₀ := hb b₀
    have e : ρ b = σ b := (h b).resolve_right fun h => absurd h.2 (not_lt.2 (le_add_self.trans hle))
    refine ⟨show m c b + ρ b < ⊤ from e ▸ hf, fun b' => show m c b + ρ b ≤ m c b' + ρ b' from ?_⟩
    rcases h b' with h' | h'
    · rw [e, h']; exact hb b'
    · rw [e]; exact hle.trans (h'.1.le.trans le_add_self)

private lemma pr_raise (f : B → ℕ) (u v : B) : (∀ x, finPen f x ≤ pr u v (f u) (f v) x) ∧
    pr u v (f u) (f v) u = finPen f u ∧ pr u v (f u) (f v) v = finPen f v := by
  refine ⟨fun x => ?_, ?_, ?_⟩ <;> simp only [finPen, pr] <;> split_ifs <;> simp_all

theorem field_separable_iff_blocks (c c' : Q → B₁ × B₂ → ℕ∞) :
    (∀ (ρ₁ : B₁ → ℕ) (ρ₂ : B₂ → ℕ), field c (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd) =
        field c' (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd)) ↔
      ((∃ p, Feas c p) ↔ ∃ p, Feas c' p) ∧ ∀ a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂,
        let σ := pr a₁ a₂ x₁ x₂ ∘ Prod.fst + pr b₁ b₂ y₁ y₂ ∘ Prod.snd
        (field c σ).Nonempty → (field c' σ).Nonempty → field c σ = field c' σ := by
  have fin (ρ₁ : B₁ → ℕ) (ρ₂ : B₂ → ℕ) :
      finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd = finPen fun p => ρ₁ p.1 + ρ₂ p.2 := by
    ext p; simp [finPen]
  constructor
  · intro H
    refine ⟨?_, fun a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ => ?_⟩
    · rw [← field_nonempty_iff c, ← field_nonempty_iff c', ← fin 0 0, H]
    intro σ h h'
    have large (d : Q → B₁ × B₂ → ℕ∞) (h : (field d σ).Nonempty) : ∃ N : ℕ, ∀ L ≥ N,
        field d (finPen (prF a₁ a₂ x₁ x₂ L) ∘ Prod.fst + finPen (prF b₁ b₂ y₁ y₂ L) ∘ Prod.snd) = field d σ := by
      obtain ⟨q, hq⟩ := h
      obtain ⟨p₀, h₀, -⟩ := mem_field_iff.1 hq
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (show m d p₀ + σ p₀ < ⊤ from h₀.1).ne
      refine ⟨n + 1, fun L hL => field_congr_above h₀ fun p => ?_⟩
      have hL' : (n : ℕ∞) < L := by exact_mod_cast hL
      have hA : finPen (prF a₁ a₂ x₁ x₂ L) p.1 = pr a₁ a₂ x₁ x₂ p.1 ∨
          finPen (prF a₁ a₂ x₁ x₂ L) p.1 = L ∧ pr a₁ a₂ x₁ x₂ p.1 = ⊤ := by
        simp only [finPen, prF, pr]; split_ifs <;> simp
      have hB : finPen (prF b₁ b₂ y₁ y₂ L) p.2 = pr b₁ b₂ y₁ y₂ p.2 ∨
          finPen (prF b₁ b₂ y₁ y₂ L) p.2 = L ∧ pr b₁ b₂ y₁ y₂ p.2 = ⊤ := by
        simp only [finPen, prF, pr]; split_ifs <;> simp
      rw [← hn]
      simp only [σ, Pi.add_apply, Function.comp_apply]
      rcases hA with hA | ⟨hA, hA'⟩
      · rcases hB with hB | ⟨hB, hB'⟩
        · exact .inl (by rw [hA, hB])
        · exact .inr ⟨by rw [hB]; exact hL'.trans_le le_add_self, by simp [hB']⟩
      · exact .inr ⟨by rw [hA]; exact hL'.trans_le le_self_add, by simp [hA']⟩
    obtain ⟨N, hN⟩ := large c h
    obtain ⟨N', hN'⟩ := large c' h'
    rw [← hN _ (le_max_left N N'), ← hN' _ (le_max_right N N'), H]
  · rintro ⟨hE, H⟩ ρ₁ ρ₂
    have key : ∀ d d' : Q → B₁ × B₂ → ℕ∞, ((∃ p, Feas d p) → ∃ p, Feas d' p) →
        (∀ a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂, let σ := pr a₁ a₂ x₁ x₂ ∘ Prod.fst + pr b₁ b₂ y₁ y₂ ∘ Prod.snd
          (field d σ).Nonempty → (field d' σ).Nonempty → field d σ = field d' σ) →
        field d (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd) ⊆
          field d' (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd) := by
      intro d d' hE H q hq
      by_contra hq'
      obtain ⟨p, hp, hS⟩ := mem_field_iff.1 hq
      obtain ⟨p', hp'⟩ := hE ⟨p, feas_of_mem_best hp⟩
      obtain ⟨r, hr⟩ := best_nonempty_fin hp' fun p => ρ₁ p.1 + ρ₂ p.2
      rw [← fin] at hr
      obtain ⟨u1, u2, u3⟩ := pr_raise ρ₁ p.1 r.1
      obtain ⟨v1, v2, v3⟩ := pr_raise ρ₂ p.2 r.2
      have hσr : pr p.1 r.1 (ρ₁ p.1) (ρ₁ r.1) r.1 + pr p.2 r.2 (ρ₂ p.2) (ρ₂ r.2) r.2 =
          finPen ρ₁ r.1 + finPen ρ₂ r.2 := by rw [u3, v3]
      obtain ⟨h1, h2⟩ := separates_of_raise
        (σ := pr p.1 r.1 (ρ₁ p.1) (ρ₁ r.1) ∘ Prod.fst + pr p.2 r.2 (ρ₂ p.2) (ρ₂ r.2) ∘ Prod.snd)
        (fun x => add_le_add (u1 x.1) (v1 x.2)) (by simp [u2, v2]) hσr hp hS hr.2 hq'
      refine h2 (H _ _ _ _ _ _ _ _ ⟨q, h1⟩ ?_ ▸ h1)
      obtain ⟨s, hs⟩ := (RankedRuns.Field.best_nonempty_iff (m d' +
        (pr p.1 r.1 (ρ₁ p.1) (ρ₁ r.1) ∘ Prod.fst + pr p.2 r.2 (ρ₂ p.2) (ρ₂ r.2) ∘ Prod.snd))).2
        ⟨r, by
          simp only [RankedRuns.Field.Feasible, mem_ofPred_eq, Pi.add_apply, Function.comp_apply, hσr]
          exact hr.1⟩
      obtain ⟨q', hq'⟩ := S_nonempty (feas_of_mem_best hs)
      exact ⟨q', mem_field_iff.2 ⟨s, hs, hq'⟩⟩
    exact (key c c' hE.1 H).antisymm (key c' c hE.2 fun a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ h h' =>
      (H a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂ h' h).symm)

/-- For feasible pairs `t`, `s` and an answer offered at `t` and not at `s`: whether separable penalties
reveal the comparison of `t` with `s`.  They do if the pairs share a coordinate, or are together cheaper than the two
other corners, by at least `2` if both corners offer the answer too. -/
def Exposed (c : Q → B₁ × B₂ → ℕ∞) (q : Q) (t s : B₁ × B₂) : Prop :=
  t.1 = s.1 ∨ t.2 = s.2 ∨ m c t + m c s < m c (t.1, s.2) + m c (s.1, t.2) ∧
    (q ∈ S c (t.1, s.2) → q ∈ S c (s.1, t.2) → m c t + m c s + 1 < m c (t.1, s.2) + m c (s.1, t.2))

/-- The record for one penalty on each of two further questions: which pairs are feasible, their argmin sets, and the
least-cost differences at the comparisons exposed in either table. -/
def SameSeparableRecord (c c' : Q → B₁ × B₂ → ℕ∞) : Prop :=
  (∀ p, Feas c p ↔ Feas c' p) ∧ (∀ p, Feas c p → S c p = S c' p) ∧
    ∀ q t s, Feas c t → Feas c s → q ∈ S c t → q ∉ S c s → Exposed c q t s ∨ Exposed c' q t s →
      m c t + m c' s = m c' t + m c s

theorem pt_separable (p : B₁ × B₂) : pt p.1 ∘ Prod.fst + pt p.2 ∘ Prod.snd = pt p := by
  ext x
  by_cases h₁ : x.1 = p.1 <;> by_cases h₂ : x.2 = p.2 <;> simp [pt, Prod.ext_iff, h₁, h₂]

private lemma pr_self (b : B) : pr b b 0 0 = pt b := by
  ext x; simp only [pr, pt]; split_ifs <;> simp

private lemma pr_left (a : B₁) (b b' : B₂) (x y : ℕ) :
    pr (a, b) (a, b') x y = pr a a 0 0 ∘ Prod.fst + pr b b' x y ∘ Prod.snd := by
  ext ⟨p₁, p₂⟩
  simp only [pr, Prod.mk.injEq, Pi.add_apply, Function.comp_apply]
  split_ifs <;> simp_all

private lemma pr_right (b : B₂) (a a' : B₁) (x y : ℕ) :
    pr (a, b) (a', b) x y = pr a a' x y ∘ Prod.fst + pr b b 0 0 ∘ Prod.snd := by
  ext ⟨p₁, p₂⟩
  simp only [pr, Prod.mk.injEq, Pi.add_apply, Function.comp_apply]
  split_ifs <;> simp_all

private lemma S_eq {c c' : Q → B → ℕ∞} (hF : ∀ p, Feas c p ↔ Feas c' p) (hS : ∀ p, Feas c p → S c p = S c' p)
    (p : B) : S c p = S c' p := by
  by_cases h : Feas c p
  · exact hS p h
  · have h' := (hF p).not.1 h
    rw [S_of_not_feas h, S_of_not_feas h']

theorem field_eq_of_sameSeparableRecord {c c' : Q → B₁ × B₂ → ℕ∞} (h : SameSeparableRecord c c') (ρ₁ : B₁ → ℕ∞)
    (ρ₂ : B₂ → ℕ∞) : field c (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) = field c' (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) := by
  have key : ∀ c c' : Q → B₁ × B₂ → ℕ∞, SameSeparableRecord c c' →
      field c (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) ⊆ field c' (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) := by
    rintro c c' ⟨hF, hS, hE⟩ q hq
    have hS := S_eq hF hS
    by_contra hq'
    obtain ⟨p, hp, hpS⟩ := mem_field_iff.1 hq
    have hpF := feas_of_mem_best hp
    obtain ⟨r, hr⟩ := (RankedRuns.Field.best_nonempty_iff (m c' + (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd))).2
      ⟨p, show (m c' + _) p < ⊤ from ENat.add_lt_top.2 ⟨feas_iff.1 ((hF p).1 hpF), (ENat.add_lt_top.1 hp.1).2⟩⟩
    have lt (x) (hx : q ∈ S c x) : m c' r + (ρ₁ r.1 + ρ₂ r.2) < m c' x + (ρ₁ x.1 + ρ₂ x.2) := by
      by_contra hle
      have hle := not_lt.1 hle
      exact hq' (mem_field_iff.2 ⟨x, ⟨hle.trans_lt hr.1, fun y => hle.trans (hr.2 y)⟩, hS x ▸ hx⟩)
    have hrS : q ∉ S c r := fun h => (lt r h).false
    have hrF : Feas c r := (hF r).2 (feas_of_mem_best hr)
    have sh (x) (hx : x = (p.1, r.2) ∨ x = (r.1, p.2)) (hf : Feas c x) :
        (q ∈ S c x → m c x + m c' r = m c' x + m c r) ∧ (q ∉ S c x → m c p + m c' x = m c' p + m c x) := by
      rcases hx with rfl | rfl
      · exact ⟨fun h => hE q _ _ hf hrF h hrS (.inl (.inr (.inl rfl))),
          fun h => hE q _ _ hpF hf hpS h (.inl (.inl rfl))⟩
      · exact ⟨fun h => hE q _ _ hf hrF h hrS (.inl (.inl rfl)),
          fun h => hE q _ _ hpF hf hpS h (.inl (.inr (.inl rfl)))⟩
    have hu := sh _ (.inl rfl)
    have hv := sh _ (.inr rfl)
    have hpr0 := hE q p r hpF hrF hpS hrS
    have a1 := lt p hpS
    have a2 := lt (p.1, r.2)
    have a3 := lt (r.1, p.2)
    have b1 : m c p + (ρ₁ p.1 + ρ₂ p.2) ≤ m c r + (ρ₁ r.1 + ρ₂ r.2) := hp.2 r
    have b2 : m c p + (ρ₁ p.1 + ρ₂ p.2) ≤ m c (p.1, r.2) + (ρ₁ p.1 + ρ₂ r.2) := hp.2 _
    have b3 : m c p + (ρ₁ p.1 + ρ₂ p.2) ≤ m c (r.1, p.2) + (ρ₁ r.1 + ρ₂ p.2) := hp.2 _
    have t1 : m c p + (ρ₁ p.1 + ρ₂ p.2) < ⊤ := hp.1
    have t2 : m c' r + (ρ₁ r.1 + ρ₂ r.2) < ⊤ := hr.1
    have t3 := feas_iff.1 ((hF p).1 hpF)
    have t4 := feas_iff.1 hrF
    have hFu := hF (p.1, r.2)
    have hFv := hF (r.1, p.2)
    have fin₁ : ρ₁ p.1 < ⊤ ∧ ρ₂ p.2 < ⊤ := ENat.add_lt_top.1 (ENat.add_lt_top.1 t1).2
    have fin₂ : ρ₁ r.1 < ⊤ ∧ ρ₂ r.2 < ⊤ := ENat.add_lt_top.1 (ENat.add_lt_top.1 t2).2
    have t5 := (ENat.add_lt_top.1 t1).1
    have t6 := (ENat.add_lt_top.1 t2).1
    simp only [feas_iff, Exposed, ← hS] at hu hv hpr0 hFu hFv
    clear hF hS hE hq hq' hp hpS hpF hr lt hrS hrF sh t1 t2
    generalize m c p = p₀ at *
    generalize m c' p = p₀' at *
    generalize m c r = r₀ at *
    generalize m c' r = r₀' at *
    generalize m c (p.1, r.2) = u at *
    generalize m c' (p.1, r.2) = u' at *
    generalize m c (r.1, p.2) = v at *
    generalize m c' (r.1, p.2) = v' at *
    generalize ρ₁ p.1 = x₁ at *
    generalize ρ₁ r.1 = x₂ at *
    generalize ρ₂ p.2 = y₁ at *
    generalize ρ₂ r.2 = y₂ at *
    lift p₀ to ℕ using t5.ne
    lift p₀' to ℕ using t3.ne
    lift r₀ to ℕ using t4.ne
    lift r₀' to ℕ using t6.ne
    lift x₁ to ℕ using fin₁.1.ne
    lift x₂ to ℕ using fin₂.1.ne
    lift y₁ to ℕ using fin₁.2.ne
    lift y₂ to ℕ using fin₂.2.ne
    have hpr := fun h => hpr0 (.inl (.inr (.inr h)))
    have hpr' := fun h => hpr0 (.inr (.inr (.inr h)))
    clear t3 t4 t5 t6 fin₁ fin₂
    induction u using ENat.recTopCoe <;> induction v using ENat.recTopCoe <;>
      induction u' using ENat.recTopCoe <;> induction v' using ENat.recTopCoe <;> simp at hFu hFv <;>
      by_cases qu : q ∈ S c (p.1, r.2) <;> by_cases qv : q ∈ S c (r.1, p.2) <;>
      simp [qu, qv] at hu hv hpr hpr' a2 a3 b2 b3 <;> norm_cast at * <;> omega
  exact (key c c' h).antisymm (key c' c ⟨fun p => (h.1 p).symm, fun p hp => (h.2.1 p ((h.1 p).2 hp)).symm,
    fun q t s ht hs hqt hqs hx => by
      have hS := S_eq h.1 h.2.1
      exact (h.2.2 q t s ((h.1 t).2 ht) ((h.1 s).2 hs) (hS t ▸ hqt) (hS s ▸ hqs) hx.symm).symm⟩)

private lemma exists_levels (a b α j k : ℕ) (u v : ℕ∞) (hj : j ≤ 1) (hk : k ≤ 1) (h : (a + b + j + k : ℕ) ≤ u + v + α) :
    ∃ N x₁ x₂ y₁ y₂ : ℕ, a + (x₁ + y₁) = N + α ∧ b + (x₂ + y₂) = N ∧ (N + j : ℕ) ≤ u + (x₁ + y₂ : ℕ) ∧
      (N + k : ℕ) ≤ v + (x₂ + y₁ : ℕ) := by
  induction u using ENat.recTopCoe with
  | top =>
    induction v using ENat.recTopCoe with
    | top => exact ⟨a + b, b + α, 0, 0, a, by omega, by omega, by simp, by simp⟩
    | coe v =>
      refine ⟨2 * a + b + v + 1, v + 1 + α - k, a + 1, a + b + k, a + v, by omega, by omega, by simp, ?_⟩
      norm_cast; omega
  | coe u =>
    induction v using ENat.recTopCoe with
    | top =>
      refine ⟨2 * b + a + u + 1, b + 1, u + 1 - j, b + u + α, a + b + j, by omega, by omega, ?_, by simp⟩
      norm_cast; omega
    | coe v =>
      norm_cast at h
      refine ⟨2 * b + a + u + 1, b + 1, u + 1 - j, b + u + α, a + b + j, by omega, by omega, ?_, ?_⟩ <;>
        (norm_cast; omega)

private lemma shared_of_blocks {c c' : Q → B → ℕ∞} (hF : ∀ p, Feas c p ↔ Feas c' p) (hS : ∀ p, S c p = S c' p)
    {q : Q} {t s : B} (H : ∀ x y, field c (pr t s x y) = field c' (pr t s x y)) (ht : Feas c t) (hs : Feas c s)
    (hqt : q ∈ S c t) (hqs : q ∉ S c s) : m c t + m c' s = m c' t + m c s := by
  have hne : t ≠ s := fun h => hqs (h ▸ hqt)
  have h1 := Set.ext_iff.1 (H (m c s).toNat (m c t).toNat) q
  have h2 := Set.ext_iff.1 (H (m c' s).toNat (m c' t).toNat) q
  have e₁ := m_eq_toNat ht
  have e₂ := m_eq_toNat hs
  have e₁' := m_eq_toNat ((hF t).1 ht)
  have e₂' := m_eq_toNat ((hF s).1 hs)
  rw [mem_field_pr hne e₁ e₂, mem_field_pr hne e₁' e₂', ← hS, ← hS] at h1 h2
  rw [e₁, e₂, e₁', e₂']
  simp only [hqt, hqs, true_and, false_and, or_false] at h1 h2
  norm_cast
  omega

private lemma shift_le {b b' w n K : ℕ} {u u' : ℕ∞} (hf : u < ⊤ ↔ u' < ⊤) (h : u < ⊤ → u + b' = u' + b)
    (l : (K : ℕ∞) ≤ u + n) (e : b + w ≤ K) : ((b' + w : ℕ) : ℕ∞) ≤ u' + n := by
  induction u using ENat.recTopCoe <;> induction u' using ENat.recTopCoe <;> simp at * <;>
    norm_cast at * <;> omega

private lemma cross_of_blocks {c c' : Q → B₁ × B₂ → ℕ∞} (hF : ∀ p, Feas c p ↔ Feas c' p) (hS : ∀ p, S c p = S c' p)
    {q : Q} {t s : B₁ × B₂} (H : ∀ x₁ x₂ y₁ y₂, let σ := pr t.1 s.1 x₁ x₂ ∘ Prod.fst + pr t.2 s.2 y₁ y₂ ∘ Prod.snd
      field c σ = field c' σ) (ht : Feas c t) (hs : Feas c s) (hqt : q ∈ S c t) (hqs : q ∉ S c s)
    (sh : ∀ t s, t.1 = s.1 ∨ t.2 = s.2 → Feas c t → Feas c s → q ∈ S c t → q ∉ S c s →
      m c t + m c' s = m c' t + m c s)
    (h₁ : t.1 ≠ s.1) (h₂ : t.2 ≠ s.2) (hx : m c t + m c s < m c (t.1, s.2) + m c (s.1, t.2) ∧
      (q ∈ S c (t.1, s.2) → q ∈ S c (s.1, t.2) → m c t + m c s + 1 < m c (t.1, s.2) + m c (s.1, t.2))) :
    m c t + m c' s = m c' t + m c s := by
  classical
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (feas_iff.1 ht).ne
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (feas_iff.1 hs).ne
  obtain ⟨a', ha'⟩ := ENat.ne_top_iff_exists.1 (feas_iff.1 ((hF t).1 ht)).ne
  obtain ⟨b', hb'⟩ := ENat.ne_top_iff_exists.1 (feas_iff.1 ((hF s).1 hs)).ne
  have hFu := hF (t.1, s.2)
  have hFv := hF (s.1, t.2)
  have hu := fun h => sh (t.1, s.2) s (.inr rfl) h hs
  have hu' := fun h => sh t (t.1, s.2) (.inl rfl) ht h hqt
  have hv := fun h => sh (s.1, t.2) s (.inl rfl) h hs
  have hv' := fun h => sh t (s.1, t.2) (.inr rfl) ht h hqt
  simp only [feas_iff, ← ha, ← hb, ← ha', ← hb'] at hFu hFv hu hu' hv hv'
  have vals (x₁ x₂ y₁ y₂ : ℕ) : let σ := pr t.1 s.1 x₁ x₂ ∘ Prod.fst + pr t.2 s.2 y₁ y₂ ∘ Prod.snd
      σ t = ((x₁ + y₁ : ℕ) : ℕ∞) ∧ σ s = ((x₂ + y₂ : ℕ) : ℕ∞) ∧ σ (t.1, s.2) = ((x₁ + y₂ : ℕ) : ℕ∞) ∧
        σ (s.1, t.2) = ((x₂ + y₁ : ℕ) : ℕ∞) ∧
        ∀ p, p = t ∨ p = s ∨ p = (t.1, s.2) ∨ p = (s.1, t.2) ∨ σ p = ⊤ := by
    refine ⟨by simp [pr], by simp [pr, h₁.symm, h₂.symm], by simp [pr, h₂.symm], by simp [pr, h₁.symm], fun p => ?_⟩
    simp only [Prod.ext_iff, Pi.add_apply, Function.comp_apply, pr]
    split_ifs <;> simp_all
  rw [← ha, ← hb] at hx
  rw [← ha, ← hb, ← ha', ← hb']
  rcases lt_trichotomy (a + b') (a' + b) with hlt | heq | hlt
  · exfalso
    obtain ⟨N, x₁, x₂, y₁, y₂, l₁, l₂, l₃, l₄⟩ := exists_levels a b 0 (if q ∈ S c (t.1, s.2) then 1 else 0)
      (if q ∈ S c (s.1, t.2) then 1 else 0) (m c (t.1, s.2)) (m c (s.1, t.2)) (by split_ifs <;> simp)
      (by split_ifs <;> simp) (by
        obtain ⟨hx, hx'⟩ := hx
        clear hu hu' hv hv' hFu hFv
        generalize m c (t.1, s.2) = u at *
        generalize m c (s.1, t.2) = v at *
        clear vals H hS hF hlt
        induction u using ENat.recTopCoe <;> induction v using ENat.recTopCoe <;> simp
        norm_cast at *
        split_ifs <;> simp_all <;> omega)
    obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := vals x₁ x₂ y₁ y₂
    have h := H x₁ x₂ y₁ y₂
    set σ := pr t.1 s.1 x₁ x₂ ∘ Prod.fst + pr t.2 s.2 y₁ y₂ ∘ Prod.snd
    have hq : q ∈ field c σ := mem_field_iff.2 ⟨t, ⟨show m c t + σ t < ⊤ by
        rw [v₁, ← ha]; exact_mod_cast ENat.natCast_lt_top _, fun p => show m c t + σ t ≤ m c p + σ p from ?_⟩, hqt⟩
    · obtain ⟨p, hp, hpS⟩ := mem_field_iff.1 (h ▸ hq)
      have hps : m c' p + σ p ≤ m c' s + σ s := hp.2 s
      rw [v₂, ← hb'] at hps
      rw [← hS] at hpS
      rcases v₅ p with rfl | rfl | rfl | rfl | hp
      · rw [v₁, ← ha'] at hps; norm_cast at hps; omega
      · exact hqs hpS
      · rw [v₃] at hps; rw [if_pos hpS] at l₃
        have := (shift_le (w := x₂ + y₂ + 1) hFu (hu · hpS hqs) l₃ (by omega)).trans hps
        norm_cast at this; omega
      · rw [v₄] at hps; rw [if_pos hpS] at l₄
        have := (shift_le (w := x₂ + y₂ + 1) hFv (hv · hpS hqs) l₄ (by omega)).trans hps
        norm_cast at this; omega
      · rw [hp, add_top] at hps; norm_cast at hps
    · rw [v₁, ← ha]
      rcases v₅ p with rfl | rfl | rfl | rfl | hp
      · rw [v₁, ← ha]
      · rw [v₂, ← hb]; norm_cast; omega
      · rw [v₃]; exact le_trans (by norm_cast; omega) l₃
      · rw [v₄]; exact le_trans (by norm_cast; omega) l₄
      · simp [hp]
  · exact_mod_cast heq
  · exfalso
    obtain ⟨N, x₁, x₂, y₁, y₂, l₁, l₂, l₃, l₄⟩ := exists_levels a b 1 1 1 (m c (t.1, s.2)) (m c (s.1, t.2)) le_rfl
      le_rfl (by
        have hx := hx.1
        clear hu hu' hv hv' hFu hFv vals
        generalize m c (t.1, s.2) = u at *
        generalize m c (s.1, t.2) = v at *
        clear H hS hF
        clear hlt
        induction u using ENat.recTopCoe <;> induction v using ENat.recTopCoe <;> simp
        exact_mod_cast hx)
    obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := vals x₁ x₂ y₁ y₂
    have h := H x₁ x₂ y₁ y₂
    set σ := pr t.1 s.1 x₁ x₂ ∘ Prod.fst + pr t.2 s.2 y₁ y₂ ∘ Prod.snd
    have hft : (m c' + σ) t < ⊤ := show m c' t + σ t < ⊤ by rw [v₁, ← ha']; exact_mod_cast ENat.natCast_lt_top _
    have hq : q ∉ field c' σ := h ▸ fun hq => by
      obtain ⟨p, hp, hpS⟩ := mem_field_iff.1 hq
      have hps : m c p + σ p ≤ m c s + σ s := hp.2 s
      rw [v₂, ← hb] at hps
      rcases v₅ p with rfl | rfl | rfl | rfl | hp
      · rw [v₁, ← ha] at hps; norm_cast at hps; omega
      · exact hqs hpS
      · rw [v₃] at hps; have := l₃.trans hps; norm_cast at this; omega
      · rw [v₄] at hps; have := l₄.trans hps; norm_cast at this; omega
      · rw [hp, add_top] at hps; norm_cast at hps
    obtain ⟨r, hr⟩ := (RankedRuns.Field.best_nonempty_iff (m c' + σ)).2 ⟨t, hft⟩
    have hrS : q ∉ S c' r := fun h => hq (mem_field_iff.2 ⟨r, hr, h⟩)
    suffices H : m c' t + σ t ≤ m c' r + σ r from
      hq (mem_field_iff.2 ⟨t, ⟨hft, fun p => H.trans (hr.2 p)⟩, hS t ▸ hqt⟩)
    rw [← hS] at hrS
    rw [v₁, ← ha']
    rcases v₅ r with rfl | rfl | rfl | rfl | hp
    · exact absurd hqt hrS
    · rw [v₂, ← hb']; norm_cast; omega
    · rw [v₃]; exact_mod_cast shift_le hFu (fun h => by rw [add_comm, ← hu' h hrS, add_comm]) l₃ (by omega)
    · rw [v₄]; exact_mod_cast shift_le hFv (fun h => by rw [add_comm, ← hv' h hrS, add_comm]) l₄ (by omega)
    · simp [hp]

theorem sameSeparableRecord_of_blocks {c c' : Q → B₁ × B₂ → ℕ∞} (H : ∀ a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂,
    let σ := pr a₁ a₂ x₁ x₂ ∘ Prod.fst + pr b₁ b₂ y₁ y₂ ∘ Prod.snd
    field c σ = field c' σ) : SameSeparableRecord c c' := by
  have hpt (p) : field c (pt p) = field c' (pt p) := by
    have h := H p.1 p.1 p.2 p.2 0 0 0 0
    simp only [pr_self, pt_separable] at h
    exact h
  have hF (p) : Feas c p ↔ Feas c' p := by
    have (d : Q → B₁ × B₂ → ℕ∞) : Feas d p ↔ (field d (pt p)).Nonempty :=
      ⟨fun h => (S_nonempty h).imp fun q hq => mem_field_pt.2 ⟨h, hq⟩, fun ⟨q, hq⟩ => (mem_field_pt.1 hq).1⟩
    rw [this, this, hpt]
  have hS' (p) (h : Feas c p) : S c p = S c' p := by
    ext q
    simpa [mem_field_pt, h, (hF p).1 h] using Set.ext_iff.1 (hpt p) q
  have hS := S_eq hF hS'
  have sh (q : Q) (t s) (hts : t.1 = s.1 ∨ t.2 = s.2) (ht : Feas c t) (hs : Feas c s) (hqt : q ∈ S c t)
      (hqs : q ∉ S c s) : m c t + m c' s = m c' t + m c s := by
    refine shared_of_blocks hF hS (fun x y => ?_) ht hs hqt hqs
    obtain ⟨t₁, t₂⟩ := t
    obtain ⟨s₁, s₂⟩ := s
    rcases hts with h | h
    · obtain rfl : t₁ = s₁ := h
      rw [pr_left]; exact H _ _ _ _ _ _ _ _
    · obtain rfl : t₂ = s₂ := h
      rw [pr_right]; exact H _ _ _ _ _ _ _ _
  refine ⟨hF, hS', fun q t s ht hs hqt hqs hx => ?_⟩
  by_cases hts : t.1 = s.1 ∨ t.2 = s.2
  · exact sh q t s hts ht hs hqt hqs
  obtain ⟨h₁, h₂⟩ := not_or.1 hts
  simp only [Exposed, h₁, h₂, false_or] at hx
  rcases hx with hx | hx
  · exact cross_of_blocks hF hS (H _ _ _ _) ht hs hqt hqs (sh q) h₁ h₂ hx
  · refine (cross_of_blocks (fun p => (hF p).symm) (fun p => (hS p).symm) (fun _ _ _ _ => (H _ _ _ _ _ _ _ _).symm)
      ((hF t).1 ht) ((hF s).1 hs) (hS t ▸ hqt) (hS s ▸ hqs) (fun t s hts ht hs hqt hqs => ?_) h₁ h₂ hx).symm
    exact (sh q t s hts ((hF t).2 ht) ((hF s).2 hs) (hS t ▸ hqt) (hS s ▸ hqs)).symm

theorem field_separable_iff (c c' : Q → B₁ × B₂ → ℕ∞) :
    (∀ (ρ₁ : B₁ → ℕ∞) (ρ₂ : B₂ → ℕ∞), field c (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd) =
      field c' (ρ₁ ∘ Prod.fst + ρ₂ ∘ Prod.snd)) ↔ SameSeparableRecord c c' :=
  ⟨fun h => sameSeparableRecord_of_blocks fun _ _ _ _ _ _ _ _ => h _ _, field_eq_of_sameSeparableRecord⟩

theorem field_separable_fin_iff {c c' : Q → B₁ × B₂ → ℕ∞} (hc : ∀ p, Feas c p) (hc' : ∀ p, Feas c' p) :
    (∀ (ρ₁ : B₁ → ℕ) (ρ₂ : B₂ → ℕ), field c (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd) =
      field c' (finPen ρ₁ ∘ Prod.fst + finPen ρ₂ ∘ Prod.snd)) ↔ SameSeparableRecord c c' := by
  refine ⟨fun h => ?_, fun h _ _ => field_eq_of_sameSeparableRecord h _ _⟩
  have ne (d : Q → B₁ × B₂ → ℕ∞) (hd : ∀ p, Feas d p) (a₁ a₂ b₁ b₂ x₁ x₂ y₁ y₂) :
      (field d (pr a₁ a₂ x₁ x₂ ∘ Prod.fst + pr b₁ b₂ y₁ y₂ ∘ Prod.snd)).Nonempty := by
    obtain ⟨r, hr⟩ := (RankedRuns.Field.best_nonempty_iff
      (m d + (pr a₁ a₂ x₁ x₂ ∘ Prod.fst + pr b₁ b₂ y₁ y₂ ∘ Prod.snd))).2 ⟨(a₁, b₁), by
        simpa [RankedRuns.Field.Feasible, pr, ENat.add_lt_top] using feas_iff.1 (hd _)⟩
    exact (S_nonempty (hd r)).imp fun q hq => mem_field_iff.2 ⟨r, hr, hq⟩
  exact sameSeparableRecord_of_blocks fun _ _ _ _ _ _ _ _ =>
    ((field_separable_iff_blocks c c').1 h).2 _ _ _ _ _ _ _ _ (ne c hc _ _ _ _ _ _ _ _) (ne c' hc' _ _ _ _ _ _ _ _)

theorem field_adaptive_iff (c c' : Q → B₁ × B₂ → ℕ∞) :
    (∀ (ρ₁ : B₁ → ℕ∞) (σ : Set Q → B₂ → ℕ∞), field c (ρ₁ ∘ Prod.fst) = field c' (ρ₁ ∘ Prod.fst) ∧
      field c (ρ₁ ∘ Prod.fst + σ (field c (ρ₁ ∘ Prod.fst)) ∘ Prod.snd) =
        field c' (ρ₁ ∘ Prod.fst + σ (field c' (ρ₁ ∘ Prod.fst)) ∘ Prod.snd)) ↔ SameSeparableRecord c c' := by
  rw [← field_separable_iff]
  refine ⟨fun h ρ₁ ρ₂ => (h ρ₁ fun _ => ρ₂).2, fun h ρ₁ σ => ?_⟩
  have h₀ : field c (ρ₁ ∘ Prod.fst) = field c' (ρ₁ ∘ Prod.fst) := by simpa [Pi.zero_comp] using h ρ₁ 0
  exact ⟨h₀, h₀ ▸ h _ _⟩

theorem sameSeparableRecord_not_sameRecord :
    ∃ c c' : Bool → Bool × Bool → ℕ∞, SameSeparableRecord c c' ∧ ¬ SameRecord c c' := by
  let c (x : ℕ) (q : Bool) (p : Bool × Bool) : ℕ∞ :=
    if q = (p.1 && p.2) then (if p = (false, false) then x else 0) else ⊤
  have hm (x p) : m (c x) p = if p = (false, false) then (x : ℕ∞) else 0 := by
    obtain ⟨_ | _, _ | _⟩ := p <;> simp [m, c, iInf_bool_eq]
  have hS (x p) : S (c x) p = {p.1 && p.2} := by
    ext q
    rw [S, mem_ofPred_eq, hm]
    obtain ⟨_ | _, _ | _⟩ := p <;> cases q <;> simp [c]
  have hF (x p) : Feas (c x) p := feas_iff.2 (by rw [hm]; split_ifs <;> simp)
  refine ⟨c 1, c 2, ⟨fun p => by simp [hF], fun p _ => by rw [hS, hS], fun q t s ft fs => ?_⟩, fun h => ?_⟩
  · simp only [Exposed, hm, hS, mem_singleton_iff]; clear ft fs
    revert q t s; decide
  · obtain ⟨k, hk⟩ := h.2.2 ⟨(true, true), (false, true), hF _ _, hF _ _, by simp [hS]⟩
    have h1 := hk (true, true) (hF _ _)
    have h2 := hk (false, false) (hF _ _)
    simp [hm] at h1 h2
    omega

end Cascade.RankedRuns.PenalizedField
