import Research.A009.Settle

/-!
# A009 — the parity criterion for settling with independent switches

Situations are assignments `x : κ → Bool` of independent switches. The live family `live U v`
leaves the switches in the finite set `U` unread and fixes every other switch to the background
`v`. Test `j` reads switch `j`. The question is the parity of the switches in `S`.

Main result `settleable_iff`: parity on `S` is settleable with accessible tests `A` within `b`
readings iff every unread relevant switch is accessible and there are at most `b` of them.
-/

namespace A009.Parity

open A009.Settle Inquiry.Resolution

set_option linter.unusedSectionVars false

variable {κ : Type} [DecidableEq κ]

/-- Live family: switches outside `U` are fixed to the background `v`. -/
def live (U : Finset κ) (v : κ → Bool) : Set (κ → Bool) := {x | ∀ j, j ∉ U → x j = v j}

/-- Test `j` reads switch `j`. -/
def sw : κ → (κ → Bool) → Bool := fun j x => x j

/-- Number of switches of `S` that are on. -/
def psum (S : Finset κ) (x : κ → Bool) : ℕ := ∑ j ∈ S, if x j then 1 else 0

/-- Parity of `x` on `S`, as a Boolean (`true` iff an odd number of switches of `S` are on). -/
def par (S : Finset κ) (x : κ → Bool) : Bool := decide (psum S x % 2 = 1)

/-- The parity question: the acceptable response is the parity. -/
def R (S : Finset κ) (x : κ → Bool) (y : Bool) : Prop := y = par S x

theorem mem_live {U : Finset κ} {v x : κ → Bool} : x ∈ live U v ↔ ∀ j, j ∉ U → x j = v j :=
  Iff.rfl

theorem mem_cell {t : κ → (κ → Bool) → Bool} {Γ : Set (κ → Bool)} {i : κ} {o : Bool}
    {x : κ → Bool} : x ∈ cell t Γ i o ↔ x ∈ Γ ∧ t i x = o := Iff.rfl

/-- Reading an unread switch `j` with outcome `o`: the cell is again a live family. -/
theorem cell_live_of_mem {U : Finset κ} {v : κ → Bool} {j : κ} (hj : j ∈ U) (o : Bool) :
    cell sw (live U v) j o = live (U.erase j) (Function.update v j o) := by
  ext x
  rw [mem_cell, mem_live, mem_live]
  constructor
  · rintro ⟨h, rfl⟩ k hk
    by_cases hkj : k = j
    · subst hkj; simp [sw]
    · rw [Function.update_of_ne hkj]
      exact h k (fun hk' => hk (Finset.mem_erase.2 ⟨hkj, hk'⟩))
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have hkj : k ≠ j := fun e => hk (e ▸ hj)
      rw [h k (fun hk' => hk (Finset.mem_of_mem_erase hk')), Function.update_of_ne hkj]
    · show x j = o
      rw [h j (fun h' => (Finset.notMem_erase j U) h')]; simp

/-- Reading an already-fixed switch with its background outcome leaves the family unchanged. -/
theorem cell_live_of_not_mem {U : Finset κ} {v : κ → Bool} {j : κ} (hj : j ∉ U) :
    cell sw (live U v) j (v j) = live U v := by
  ext x
  rw [mem_cell]
  exact ⟨fun h => h.1, fun h => ⟨h, h j hj⟩⟩

/-- Reading an already-fixed switch with the other outcome leaves nothing. -/
theorem cell_live_of_not_mem_ne {U : Finset κ} {v : κ → Bool} {j : κ} (hj : j ∉ U) {o : Bool}
    (ho : o ≠ v j) : cell sw (live U v) j o = ∅ := by
  ext x
  rw [mem_cell]
  simp only [Set.mem_empty_iff_false, iff_false, not_and]
  intro h hx
  exact ho (hx.symm.trans (h j hj))

theorem psum_update (S : Finset κ) (x : κ → Bool) {j : κ} (hj : j ∈ S) (b : Bool) :
    psum S (Function.update x j b) = psum (S.erase j) x + (if b then 1 else 0) := by
  unfold psum
  rw [← Finset.sum_erase_add S _ hj]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · simp

theorem parity_flip (P : ℕ) (b : Bool) :
    decide ((P + (if b then 1 else 0)) % 2 = 1) ≠
      decide ((P + (if (!b) then 1 else 0)) % 2 = 1) := by
  rw [Ne, decide_eq_decide]
  rcases Nat.mod_two_eq_zero_or_one P with hP | hP <;> cases b <;> simp <;> omega

/-- If an unread switch is relevant, no single response is warranted on the live family. -/
theorem not_warranted (S U : Finset κ) (v : κ → Bool) (h : (S ∩ U).Nonempty) :
    live U v ∉ mentionSome (R S) := by
  rw [mem_mentionSome_iff]
  rintro ⟨y, hy⟩
  obtain ⟨j, hj⟩ := h
  rw [Finset.mem_inter] at hj
  have hmem : ∀ b, Function.update v j b ∈ live U v := by
    intro b k hk
    rw [Function.update_of_ne (show k ≠ j from fun e => hk (e ▸ hj.2))]
  have h1 : y = par S (Function.update v j (v j)) := hy _ (hmem (v j))
  have h2 : y = par S (Function.update v j (!v j)) := hy _ (hmem (!v j))
  rw [par, psum_update S v hj.1] at h1
  rw [par, psum_update S v hj.1] at h2
  rw [h1] at h2
  exact parity_flip _ _ h2

/-- With no relevant unread switch, the parity is warranted outright. -/
theorem warranted_of_empty (S U : Finset κ) (v : κ → Bool) (h : S ∩ U = ∅) :
    live U v ∈ mentionSome (R S) := by
  rw [mem_mentionSome_iff]
  refine ⟨par S v, fun x hx => ?_⟩
  have hjU : ∀ j ∈ S, j ∉ U := fun j hj hjU => by
    have : j ∈ S ∩ U := Finset.mem_inter.2 ⟨hj, hjU⟩
    rw [h] at this; exact absurd this (Finset.notMem_empty j)
  have hs : psum S x = psum S v := by
    unfold psum
    exact Finset.sum_congr rfl (fun j hj => by rw [hx j (hjU j hj)])
  show par S v = par S x
  rw [par, par, hs]

/-- Adversary direction of the criterion. -/
theorem settleable_forward (S : Finset κ) (A : Set κ) (b : ℕ) :
    ∀ (U : Finset κ) (v : κ → Bool), Settleable (R S) sw A b (live U v) →
      (↑(S ∩ U) : Set κ) ⊆ A ∧ (S ∩ U).card ≤ b := by
  induction b with
  | zero =>
    intro U v h
    rw [settleable_zero_iff] at h
    have he : S ∩ U = ∅ := by
      by_contra hne
      exact not_warranted S U v (Finset.nonempty_iff_ne_empty.2 hne) h
    simp [he]
  | succ b ih =>
    intro U v h
    rw [settleable_succ_iff] at h
    rcases h with h | ⟨i, hiA, hi⟩
    · have he : S ∩ U = ∅ := by
        by_contra hne
        exact not_warranted S U v (Finset.nonempty_iff_ne_empty.2 hne) h
      simp [he]
    · by_cases hiU : i ∈ U
      · have h' := hi true
        rw [cell_live_of_mem hiU] at h'
        obtain ⟨hsub, hcard⟩ := ih _ _ h'
        have hset : S ∩ U ⊆ insert i (S ∩ U.erase i) := by
          intro k hk
          rw [Finset.mem_insert, Finset.mem_inter, Finset.mem_erase]
          rw [Finset.mem_inter] at hk
          by_cases hki : k = i
          · exact Or.inl hki
          · exact Or.inr ⟨hk.1, hki, hk.2⟩
        constructor
        · intro k hk
          have hk' := hset (Finset.mem_coe.1 hk)
          rw [Finset.mem_insert] at hk'
          rcases hk' with hki | hk'
          · rw [hki]; exact hiA
          · exact hsub (Finset.mem_coe.2 hk')
        · calc (S ∩ U).card ≤ (insert i (S ∩ U.erase i)).card := Finset.card_le_card hset
            _ ≤ (S ∩ U.erase i).card + 1 := Finset.card_insert_le _ _
            _ ≤ b + 1 := by omega
      · have h' := hi (v i)
        rw [cell_live_of_not_mem hiU] at h'
        obtain ⟨hsub, hcard⟩ := ih _ _ h'
        exact ⟨hsub, by omega⟩

theorem inter_erase_eq (S U : Finset κ) (j : κ) : S ∩ U.erase j = (S ∩ U).erase j := by
  ext k; simp only [Finset.mem_inter, Finset.mem_erase]; tauto

/-- Strategy direction of the criterion: read the relevant unread switches one by one. -/
theorem settleable_backward (S : Finset κ) (A : Set κ) (b : ℕ) :
    ∀ (U : Finset κ) (v : κ → Bool), (↑(S ∩ U) : Set κ) ⊆ A → (S ∩ U).card ≤ b →
      Settleable (R S) sw A b (live U v) := by
  induction b with
  | zero =>
    intro U v _ hb
    have he : S ∩ U = ∅ := Finset.card_eq_zero.1 (by omega)
    exact (settleable_zero_iff _ _ _ _).2 (warranted_of_empty S U v he)
  | succ b ih =>
    intro U v hA hb
    rcases (S ∩ U).eq_empty_or_nonempty with he | ⟨j, hj⟩
    · exact settleable_mono _ _ subset_rfl (Nat.zero_le _) subset_rfl
        ((settleable_zero_iff _ _ _ _).2 (warranted_of_empty S U v he))
    · rw [settleable_succ_iff]
      right
      refine ⟨j, hA (Finset.mem_coe.2 hj), fun o => ?_⟩
      have hjU := (Finset.mem_inter.1 hj).2
      rw [cell_live_of_mem hjU]
      apply ih
      · rw [inter_erase_eq]
        intro k hk
        exact hA (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hk)))
      · rw [inter_erase_eq, Finset.card_erase_of_mem hj]; omega

/-- **Parity criterion.** Parity on `S` is settleable on the live family `live U v` with accessible
switches `A` within `b` readings iff every unread relevant switch is accessible and there are at
most `b` of them. -/
theorem settleable_iff (S U : Finset κ) (v : κ → Bool) (A : Set κ) (b : ℕ) :
    Settleable (R S) sw A b (live U v) ↔ ((↑(S ∩ U) : Set κ) ⊆ A ∧ (S ∩ U).card ≤ b) :=
  ⟨settleable_forward S A b U v, fun h => settleable_backward S A b U v h.1 h.2⟩

/-- **Slack conservation.** Reading an accessible relevant unread switch, on either outcome,
uses up exactly one unit of allowance: settleability of the cell with `b` readings is equivalent
to settleability of the family with `b + 1`. -/
theorem slack_conservation {S U : Finset κ} {v : κ → Bool} {A : Set κ} {j : κ}
    (hjS : j ∈ S) (hjU : j ∈ U) (hjA : j ∈ A) (b : ℕ) (o : Bool) :
    Settleable (R S) sw A b (cell sw (live U v) j o) ↔
      Settleable (R S) sw A (b + 1) (live U v) := by
  have hj : j ∈ S ∩ U := Finset.mem_inter.2 ⟨hjS, hjU⟩
  rw [cell_live_of_mem hjU, settleable_iff, settleable_iff, inter_erase_eq,
    Finset.card_erase_of_mem hj]
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  constructor
  · rintro ⟨hA, hb⟩
    refine ⟨fun k hk => ?_, by omega⟩
    by_cases hkj : k = j
    · rw [hkj]; exact hjA
    · exact hA (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hkj, Finset.mem_coe.1 hk⟩))
  · rintro ⟨hA, hb⟩
    exact ⟨fun k hk => hA (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hk))),
      by omega⟩

/-- **No luck.** Reading an unread switch `j` from a live family gives a live family; if a relevant
switch other than `j` stays unread, no response is warranted on the cell, whatever the outcome. -/
theorem no_early_warrant {S U : Finset κ} {v : κ → Bool} {j : κ} (hjU : j ∈ U)
    (h : (S ∩ U.erase j).Nonempty) (o : Bool) :
    cell sw (live U v) j o ∉ mentionSome (R S) := by
  rw [cell_live_of_mem hjU]; exact not_warranted S _ _ h

theorem psum_two (x : Fin 2 → Bool) :
    psum Finset.univ x = (if x 0 then 1 else 0) + (if x 1 then 1 else 0) :=
  Fin.sum_univ_two _

theorem par_eq_xor (x : Fin 2 → Bool) : par Finset.univ x = xor (x 0) (x 1) := by
  rw [par, psum_two]
  cases x 0 <;> cases x 1 <;> rfl

/-! ## Contrast: OR has lucky branches -/

namespace OrQ

/-- The OR question on two switches. -/
def ROr (x : Fin 2 → Bool) (y : Bool) : Prop := y = (x 0 || x 1)

/-- OR on two switches is not settleable with one reading. -/
theorem not_settleable_one :
    ¬ Settleable ROr sw (Set.univ : Set (Fin 2)) 1 (Set.univ : Set (Fin 2 → Bool)) := by
  intro h
  rcases (settleable_succ_iff _ _ _ 0 _).1 h with h0 | ⟨i, -, hi⟩
  · obtain ⟨y, hy⟩ := (mem_mentionSome_iff _ _).1 h0
    have h1 := hy ![false, false] trivial
    have h2 := hy ![true, false] trivial
    cases y <;> simp [ROr] at h1 h2
  · obtain ⟨y, hy⟩ := (mem_mentionSome_iff _ _).1 ((settleable_zero_iff _ _ _ _).1 (hi false))
    fin_cases i
    · have h1 := hy ![false, false] ⟨trivial, rfl⟩
      have h2 := hy ![false, true] ⟨trivial, rfl⟩
      cases y <;> simp [ROr] at h1 h2
    · have h1 := hy ![false, false] ⟨trivial, rfl⟩
      have h2 := hy ![true, false] ⟨trivial, rfl⟩
      cases y <;> simp [ROr] at h1 h2

/-- Reading switch 0 and seeing `true` warrants the response `true` at once (a lucky branch). -/
theorem lucky_branch :
    cell sw (Set.univ : Set (Fin 2 → Bool)) 0 true ∈ mentionSome ROr := by
  rw [mem_mentionSome_iff]
  refine ⟨true, fun x hx => ?_⟩
  have : x 0 = true := hx.2
  simp [ROr, this]

/-- OR on two switches is settleable with two readings. -/
theorem settleable_two :
    Settleable ROr sw (Set.univ : Set (Fin 2)) 2 (Set.univ : Set (Fin 2 → Bool)) := by
  refine (settleable_succ_iff _ _ _ 1 _).2 (Or.inr ⟨0, trivial, fun o => ?_⟩)
  cases o
  · refine (settleable_succ_iff _ _ _ 0 _).2 (Or.inr ⟨1, trivial, fun o' => ?_⟩)
    refine (settleable_zero_iff _ _ _ _).2 ((mem_mentionSome_iff _ _).2 ⟨o', fun x hx => ?_⟩)
    have h0 : x 0 = false := hx.1.2
    have h1 : x 1 = o' := hx.2
    simp [ROr, h0, h1]
  · exact settleable_mono _ _ subset_rfl (Nat.zero_le _) subset_rfl
      ((settleable_zero_iff _ _ _ _).2 lucky_branch)

theorem univ_eq_live : (Set.univ : Set (Fin 2 → Bool)) = live Finset.univ (fun _ => false) := by
  ext x; simp [live]

/-- Parity on the same two switches has no lucky branch: after one read of either switch, with
either outcome, nothing is warranted. -/
theorem parity_no_lucky_branch (j : Fin 2) (o : Bool) :
    cell sw (Set.univ : Set (Fin 2 → Bool)) j o ∉ mentionSome (R Finset.univ) := by
  rw [univ_eq_live]
  apply no_early_warrant (Finset.mem_univ j)
  fin_cases j
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

end OrQ

/-! ## Without independence the criterion fails -/

namespace Dependent

/-- Two switches constrained to agree. -/
def Γdep : Set (Fin 2 → Bool) := {x | x 0 = x 1}

/-- Parity on both switches is warranted outright on the dependent family, with no access. -/
theorem settleable_zero :
    Settleable (R Finset.univ) sw (∅ : Set (Fin 2)) 0 Γdep := by
  rw [settleable_zero_iff, mem_mentionSome_iff]
  refine ⟨false, fun x hx => ?_⟩
  have hx : x 0 = x 1 := hx
  show false = par Finset.univ x
  rw [par, psum_two, hx]
  cases x 1 <;> rfl

/-- ... although the criterion's right-hand side (both switches unread, none accessible) fails. -/
theorem criterion_rhs_fails :
    ¬ ((↑((Finset.univ : Finset (Fin 2)) ∩ Finset.univ) : Set (Fin 2)) ⊆ ∅ ∧
      ((Finset.univ : Finset (Fin 2)) ∩ Finset.univ).card ≤ 0) := by
  rintro ⟨-, h⟩
  simp at h

end Dependent

/-! ## Presentation: the same question, a different test, a different allowance -/

namespace Presentation

/-- Tests: `none` reads `x 0 xor x 1`; `some j` reads switch `j`. -/
def tP : Option (Fin 2) → (Fin 2 → Bool) → Bool
  | none, x => xor (x 0) (x 1)
  | some j, x => x j

/-- With the xor test (and only it) accessible, one reading settles the parity. -/
theorem settleable_one_xor :
    Settleable (R Finset.univ) tP ({none} : Set (Option (Fin 2))) 1
      (Set.univ : Set (Fin 2 → Bool)) := by
  refine ⟨.ask none (fun o => .stop o), ⟨Set.mem_singleton _, fun _ => trivial⟩, ?_⟩
  intro o x hx
  have : tP none x = o := hx.2
  show o = par Finset.univ x
  rw [par_eq_xor]
  exact this.symm

/-- With switch tests alone (all accessible), one reading does not suffice ... -/
theorem not_settleable_one_switches :
    ¬ Settleable (R Finset.univ) sw (Set.univ : Set (Fin 2)) 1
      (Set.univ : Set (Fin 2 → Bool)) := by
  rw [OrQ.univ_eq_live, settleable_iff]
  rintro ⟨-, h⟩
  simp at h

/-- ... and two do. -/
theorem settleable_two_switches :
    Settleable (R Finset.univ) sw (Set.univ : Set (Fin 2)) 2
      (Set.univ : Set (Fin 2 → Bool)) := by
  rw [OrQ.univ_eq_live, settleable_iff]
  exact ⟨Set.subset_univ _, by simp⟩

/-- The same through `tP`: accessing only the switch tests `some 0, some 1`, one reading does not
suffice. -/
theorem not_settleable_one_tP_switches :
    ¬ Settleable (R Finset.univ) tP (Set.range some : Set (Option (Fin 2))) 1
      (Set.univ : Set (Fin 2 → Bool)) := by
  intro h
  rcases (settleable_succ_iff _ _ _ 0 _).1 h with h0 | ⟨i, ⟨j, rfl⟩, hi⟩
  · obtain ⟨y, hy⟩ := (mem_mentionSome_iff _ _).1 h0
    have h1 := hy ![false, false] trivial
    have h2 := hy ![true, false] trivial
    rw [R, par_eq_xor] at h1 h2
    cases y <;> simp at h1 h2
  · obtain ⟨y, hy⟩ := (mem_mentionSome_iff _ _).1 ((settleable_zero_iff _ _ _ _).1 (hi false))
    fin_cases j
    · have h1 := hy ![false, false] ⟨trivial, rfl⟩
      have h2 := hy ![false, true] ⟨trivial, rfl⟩
      rw [R, par_eq_xor] at h1 h2
      cases y <;> simp at h1 h2
    · have h1 := hy ![false, false] ⟨trivial, rfl⟩
      have h2 := hy ![true, false] ⟨trivial, rfl⟩
      rw [R, par_eq_xor] at h1 h2
      cases y <;> simp at h1 h2

end Presentation

end A009.Parity
