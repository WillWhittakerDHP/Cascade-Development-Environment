import CascadeMemory.Reports.FaultLedger.Examples.WallWetnessLedger

/-!
# Agreement under a restricted class of continuations

Two files give the costs `u y` and `u' y` to the histories after the continuation `y`.  The penalties that `y` adds may
depend on the file, as when a later report from a source already charged adds nothing.  If the two files compare every
two histories with different answers alike after `y`, they give the same answers after it (`ans_eq_of_comparisons`).
The converse depends on how far the class can raise the other histories while it leaves two as they are
(`ans_capped_iff`, `ans_class_iff`).

* Further reports from finitely many sources, each charged once, raise costs up to a cap: a history can never cost more
  than with all of them charged.  Files agree after all such reports iff every two histories pass a finite test
  (`ans_reports_iff`).  Here a report may be violated by any set of histories.  If the reports are limited further, the
  test stays sufficient but need not be necessary: under reports that no history violates, the files need only agree
  now.  It is not necessary for reports of the state on one day either: in the wall example two files give the same
  answers about the middle day after all such reports, and different ones after a report that two histories satisfy
  (`one_day_reports_insufficient`).
* The laws `v + d * c`, for a price `d` in a set `D`, move all histories at once and in general isolate no two of three.
  The comparisons are then sufficient and not necessary (`laws_agree_comparisons_differ`).  If `v` and `v'` are at most
  `M`, all prices above `M` give the same answers, so agreement on `D` is agreement at its prices up to `M` and at any
  one above (`ans_laws_iff`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Persistence

variable {H α Y : Type*} (π : H → α)

section Reports

open Reports.FaultLedger

variable {σ : Type*} [DecidableEq σ] (b : H → ℕ) (cost : σ → ℕ)

/-- The cost of `h` once the sources in `F` are charged besides those the file already charges. -/
def charged (xs : List (LReport H σ)) (h : H) (F : Finset σ) : ℕ := b h + ∑ s ∈ violSrc xs h ∪ F, cost s

theorem ans_reports_iff (S : Finset σ) (xs xs' : List (LReport H σ)) :
    (∀ ys : List (LReport H σ), (∀ r ∈ ys, r.src ∈ S) →
        ans π (pcost b cost (xs ++ ys)) = ans π (pcost b cost (xs' ++ ys))) ↔
      ∀ h k, π h ≠ π k → ∀ F ⊆ S, ∀ G ⊆ S,
        Carries π (fun j => charged b cost xs j S) (fun j => charged b cost xs' j S) h
          (charged b cost xs h F) (charged b cost xs k G) (charged b cost xs' h F) (charged b cost xs' k G) ∧
        Carries π (fun j => charged b cost xs' j S) (fun j => charged b cost xs j S) h
          (charged b cost xs' h F) (charged b cost xs' k G) (charged b cost xs h F) (charged b cost xs k G) := by
  classical
  have app : ∀ (xs ys : List (LReport H σ)) h, pcost b cost (xs ++ ys) h = charged b cost xs h (violSrc ys h) :=
    fun xs ys h => by simp [pcost, charged, violSrc]
  have sub : ∀ {ys : List (LReport H σ)}, (∀ r ∈ ys, r.src ∈ S) → ∀ h, violSrc ys h ⊆ S := fun hy h s hs => by
    simp only [violSrc, List.mem_toFinset, List.mem_map, List.mem_filter] at hs
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hs
    exact hy r hr
  have mono : ∀ (xs : List (LReport H σ)) h {F : Finset σ}, F ⊆ S → charged b cost xs h F ≤ charged b cost xs h S :=
    fun xs h F hF => Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.union_subset_union_right hF)) _
  -- the sources charged later can be chosen for each history separately
  have real : ∀ F : H → Finset σ, (∀ h, F h ⊆ S) →
      ∃ ys : List (LReport H σ), (∀ r ∈ ys, r.src ∈ S) ∧ ∀ h, violSrc ys h = F h := fun F hF =>
    ⟨S.toList.map fun s => ⟨s, fun h => decide (s ∈ F h)⟩, by simp, fun h => by
      ext s
      simp only [violSrc, List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_toList]
      constructor
      · rintro ⟨_, ⟨⟨s, -, rfl⟩, h⟩, rfl⟩
        simpa using h
      · exact fun h' => ⟨_, ⟨⟨s, hF h h', rfl⟩, by simpa using h'⟩, rfl⟩⟩
  have key := ans_capped_iff π (Y := {F : H → Finset σ // ∀ h, F h ⊆ S}) (fun F h => charged b cost xs h (F.1 h))
    (fun F h => charged b cost xs' h (F.1 h)) (fun j => charged b cost xs j S) (fun j => charged b cost xs' j S)
    (fun F j => Nat.cast_le.2 (mono xs j (F.2 j))) (fun F j => Nat.cast_le.2 (mono xs' j (F.2 j)))
    fun F h k n => ⟨⟨fun j => if j = h ∨ j = k then F.1 j else S, fun j => by
      dsimp only; split_ifs; exacts [F.2 j, subset_rfl]⟩, by simp +contextual⟩
  constructor
  · intro e h k hne F hF G hG
    have hkh : k ≠ h := fun a => hne (a ▸ rfl)
    have := key.1 (fun F => by
      obtain ⟨ys, hy, hv⟩ := real F.1 F.2
      have := e ys hy
      simpa only [funext (app _ ys), hv] using this)
      ⟨fun j => if j = h then F else G, fun j => by dsimp only; split_ifs <;> assumption⟩ h k hne
    simpa [hkh] using this
  · intro e ys hy
    rw [funext (app xs ys), funext (app xs' ys)]
    exact key.2 (fun F h k hne => e h k hne _ (F.2 h) _ (F.2 k)) ⟨_, sub hy⟩

open Examples.WallWetness Examples.WallWetnessLedger in
theorem one_day_reports_insufficient : ∃ (d : ℕ) (i : Fin 3) (xs xs' : List Examples.WallWetness.Report),
    (∀ ys, ans (· i) (perSource d (xs ++ ys)) = ans (· i) (perSource d (xs' ++ ys))) ∧
    ∃ ys : List (LReport Examples.WallWetness.H Src),
      ans (· i) (pcost (fun h => d * changes h) Src.cost (xs.map toL ++ ys)) ≠
        ans (· i) (pcost (fun h => d * changes h) Src.cost (xs'.map toL ++ ys)) := by
  let zs : List Examples.WallWetness.Report :=
    [⟨.L2, some (0, false)⟩, ⟨.L2, some (0, true)⟩, ⟨.I, some (0, true)⟩, ⟨.I2, some (0, false)⟩, ⟨.I2, some (0, true)⟩]
  let xs : List Examples.WallWetness.Report :=
    [⟨.L1, some (0, true)⟩, ⟨.L1, some (1, false)⟩, ⟨.L1, some (2, true)⟩] ++ zs
  let xs' : List Examples.WallWetness.Report := [⟨.L1, some (0, false)⟩, ⟨.L1, some (0, true)⟩] ++ zs
  -- the sources charged, when `L1` is charged at `![true, false, true]` iff `a`, and `I` where `V` holds
  let c : Bool → (Examples.WallWetness.H → Bool) → Examples.WallWetness.H → Finset Src := fun a V h =>
    {.L2, .I2} ∪ (if a || h != ![true, false, true] then {.L1} else ∅) ∪ if V h then {.I} else ∅
  -- the sets where further reports of the state on a day can make `I` charged
  let T : List (Examples.WallWetness.H → Bool) := [fun h => !h 0, fun h => !h 0 || !h 1, fun h => !h 0 || h 1,
    fun h => !h 0 || !h 2, fun h => !h 0 || h 2, fun h => !h 0 || !h 1 || !h 2, fun h => !h 0 || !h 1 || h 2,
    fun h => !h 0 || h 1 || !h 2, fun h => !h 0 || h 1 || h 2, fun _ => true]
  have app : ∀ (us vs : List Examples.WallWetness.Report) h,
      violSrc ((us ++ vs).map toL) h = violSrc (us.map toL) h ∪ violSrc (vs.map toL) h := fun us vs h => by
    simp [violSrc]
  have step : ∀ V ∈ T, ∀ a, ∀ s ∈ [Src.L1, .L2, .I, .I2], ∀ o : Option (Fin 3 × Bool), ∃ V' ∈ T, ∃ a', ∀ h,
      c a V h ∪ violSrc ([⟨s, o⟩].map toL) h = c a' V' h ∧
        c true V h ∪ violSrc ([⟨s, o⟩].map toL) h = c true V' h := by decide +kernel
  have reach : ∀ ys : List Examples.WallWetness.Report, ∃ V ∈ T, ∃ a, ∀ h,
      violSrc ((xs ++ ys).map toL) h = c a V h ∧ violSrc ((xs' ++ ys).map toL) h = c true V h := fun ys => by
    induction ys using List.reverseRecOn with
    | nil => exact ⟨fun h => !h 0, by simp [T], false, by decide +kernel⟩
    | append_singleton ys r ih =>
      obtain ⟨V, hV, a, h⟩ := ih
      obtain ⟨V', hV', a', h'⟩ := step V hV a r.src (by cases r.src <;> simp) r.content
      exact ⟨V', hV', a', fun j => by
        rw [← List.append_assoc, ← List.append_assoc, app, app _ [r], (h j).1, (h j).2]; exact h' j⟩
  have same : ∀ V ∈ T, ∀ a, (bestF fun h => 2 * changes h + ∑ s ∈ c a V h, s.cost).image (· 1) =
      (bestF fun h => 2 * changes h + ∑ s ∈ c true V h, s.cost).image (· 1) := by decide +kernel
  refine ⟨2, 1, xs, xs', fun ys => ?_, [⟨.I, fun h => h != ![true, false, true] && h != ![true, true, false]⟩], ?_⟩
  · obtain ⟨V, hV, a, h⟩ := reach ys
    have e := same V hV a
    simp only [← fun j => (h j).1, ← fun j => (h j).2] at e
    rw [perSource_eq_pcost, perSource_eq_pcost, ans, ans, best_eq_bestF, best_eq_bestF, ← Finset.coe_image,
      ← Finset.coe_image]
    exact congrArg _ e
  · simp only [ans, best_eq_bestF, ← Finset.coe_image, ne_eq, Finset.coe_inj]
    decide +kernel

end Reports

section Laws

theorem laws_agree_comparisons_differ :
    (∀ d, ans id (fun h => (![0, 1, 2] : Fin 3 → ℕ) h + d * (![0, 1, 1] : Fin 3 → ℕ) h) =
      ans id fun h => (![0, 2, 1] : Fin 3 → ℕ) h + d * (![0, 1, 1] : Fin 3 → ℕ) h) ∧
    ∀ d, ¬ ((![0, 1, 2] : Fin 3 → ℕ) 1 + d * (![0, 1, 1] : Fin 3 → ℕ) 1 ≤
          ![0, 1, 2] 2 + d * (![0, 1, 1] : Fin 3 → ℕ) 2 ↔
      (![0, 2, 1] : Fin 3 → ℕ) 1 + d * (![0, 1, 1] : Fin 3 → ℕ) 1 ≤ ![0, 2, 1] 2 + d * (![0, 1, 1] : Fin 3 → ℕ) 2) := by
  refine ⟨fun d => ?_, fun d => by simp⟩
  simp only [ans, Set.image_id]
  ext h
  fin_cases h <;> simp [best, Fin.forall_fin_succ]

theorem ans_laws_iff {v v' c : H → ℕ} {M : ℕ} (hv : ∀ h, v h ≤ M) (hv' : ∀ h, v' h ≤ M) (D : Set ℕ) {e : ℕ}
    (he : e ∈ D) (hM : M < e) :
    (∀ d ∈ D, ans π (fun h => v h + d * c h) = ans π fun h => v' h + d * c h) ↔
      ∀ d ∈ D, d ≤ M ∨ d = e → ans π (fun h => v h + d * c h) = ans π fun h => v' h + d * c h := by
  have lex : ∀ {v : H → ℕ}, (∀ h, v h ≤ M) → ∀ {d}, M < d → ∀ h k,
      (v h + d * c h ≤ v k + d * c k ↔ c h < c k ∨ c h = c k ∧ v h ≤ v k) := by
    intro v hv d hd h k
    have := hv h; have := hv k
    rcases lt_trichotomy (c h) (c k) with a | a | a
    · have := Nat.mul_le_mul_left d a
      rw [Nat.mul_succ] at this
      exact ⟨fun _ => .inl a, fun _ => by omega⟩
    · simp [a]
    · have := Nat.mul_le_mul_left d a
      rw [Nat.mul_succ] at this
      exact ⟨fun _ => by omega, fun _ => by omega⟩
  refine ⟨fun h d hd _ => h d hd, fun h d hd => ?_⟩
  by_cases a : d ≤ M
  · exact h d hd (.inl a)
  have same : ∀ {v : H → ℕ}, (∀ h, v h ≤ M) → ans π (fun h => v h + d * c h) = ans π fun h => v h + e * c h :=
    fun hv => ans_eq_of_comparisons π fun h k _ => (lex hv (not_le.1 a) h k).trans (lex hv hM h k).symm
  rw [same hv, same hv', h e he (.inr rfl)]

end Laws

end Cascade.Answer.Field.Persistence
