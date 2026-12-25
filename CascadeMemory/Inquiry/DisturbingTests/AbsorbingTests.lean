import CascadeMemory.Inquiry.DisturbingTests.HarmlessTests
import CascadeMemory.Inquiry.DisturbingTests.ListReplacement
import CascadeMemory.Inquiry.DisturbingTests.PointwiseCourses

/-!
# Tests of which one makes the other immaterial

A test `e` absorbs `e'` on a family if, once `e` is done, no later reading depends on whether `e'` was done before it or
is done after it (`Model.Absorbs`).  Tests that alter no reading absorb each other, and a test that imposes a lower
level absorbs one that imposes a higher level, when what is lost at a level stays lost.

* If there are finitely many tests, each repeats its reading when repeated at once, and of any two one absorbs the
  other, then one list tells apart all that any strategy does (`Model.exists_greatest_of_absorbs`).  It serves the
  other tests first, then performs the one that absorbs them all, and then every test again.
* For finitely many commuting effects that repetition does not change this is exact.  One list serves for every choice
  of readings that repetition does not change iff of any two effects one absorbs the other
  (`Model.greatest_of_commuting_iff`).

Each repeating its reading is needed: in `Reset` every two tests absorb each other and each state has its strategy, yet
no list tells the states apart (`Reset.absorbs_not_fixed`).  So is finiteness, even when every single reading leaves at
most two states (`NumberAndBit.adaptive_not_fixed`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

namespace Model
variable {X E Y : Type*} (M : Model X E Y)

/-- No later list of tests tells the two states apart. -/
def Alike (x y : X) : Prop := ∀ v : List E, M.run (preset v) x = M.run (preset v) y

/-- Once `e` is done, whether `e'` was done before it or is done after it makes no difference to any later reading. -/
def Absorbs (F : Set X) (e e' : E) : Prop := ∀ x ∈ F,
  M.Alike (M.effect e (M.effect e' x)) (M.effect e x) ∧ M.Alike (M.effect e' (M.effect e x)) (M.effect e x)

variable {M} {F : Set X}

private theorem run_append_iff {w v : List E} {x x' : X} :
    M.run (preset (w ++ v)) x = M.run (preset (w ++ v)) x' ↔ M.run (preset w) x = M.run (preset w) x' ∧
      M.run (preset v) (M.final w x) = M.run (preset v) (M.final w x') := by
  induction w generalizing x x' with
  | nil => simp [preset, run, final_nil]
  | cons e w ih => simp [preset, run, final_cons, ih, and_assoc]

theorem Alike.effect {x y : X} (h : M.Alike x y) (e : E) : M.Alike (M.effect e x) (M.effect e y) := fun v => by
  simpa [preset, run] using (List.cons.inj (h (e :: v))).2

theorem Alike.read {x y : X} (h : M.Alike x y) (e : E) : M.read e x = M.read e y := (List.cons.inj (h [e])).1

theorem Absorbs.trans (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F) {e f g : E} (h : M.Absorbs F e f) (k : M.Absorbs F f g) :
    M.Absorbs F e g := fun x hx => by
  have a := (h _ (hcl g x hx)).1
  have b := ((k x hx).1.effect e)
  have c := (h x hx).1
  have d := ((h x hx).2.effect g)
  have e' := (k _ (hcl e x hx)).2
  have f' := (h x hx).2
  exact ⟨fun v => (a v).symm.trans ((b v).trans (c v)), fun v => (d v).symm.trans ((e' v).trans (f' v))⟩

theorem exists_greatest_of_absorbs [Finite E] (hcl : ∀ e, ∀ x ∈ F, M.effect e x ∈ F)
    (hr : ∀ e, ∀ x ∈ F, M.read e (M.effect e x) = M.read e x) (hc : ∀ e e', M.Absorbs F e e' ∨ M.Absorbs F e' e) :
    ∃ w : List E, ∀ t, M.Refines (· ∈ F) (preset w) t := by
  classical
  cases nonempty_fintype E
  have mem (w : List E) : ∀ x ∈ F, M.final w x ∈ F := by
    induction w with
    | nil => exact fun _ h => h
    | cons e w ih => exact fun x hx => ih _ (hcl e x hx)
  suffices ∀ (n : ℕ) (A : Finset E), A.card = n → ∃ w : List E, (∀ e ∈ w, e ∈ A) ∧ ∀ x ∈ F, ∀ y ∈ F,
      M.run (preset w) x = M.run (preset w) y →
        ∀ v : List E, (∀ e ∈ v, e ∈ A) → M.run (preset v) x = M.run (preset v) y by
    obtain ⟨w, -, hw⟩ := this _ Finset.univ rfl
    exact ⟨w, fun t x y hx hy h => M.run_eq_of_run_preset_eq t fun v => hw x hx y hy h v (by simp)⟩
  intro n
  induction n with
  | zero =>
    rintro A hA
    obtain rfl := Finset.card_eq_zero.1 hA
    refine ⟨[], by simp, fun x _ y _ _ v hv => ?_⟩
    obtain rfl := List.eq_nil_iff_forall_not_mem.2 fun e he => by simpa using hv e he
    rfl
  | succ n ih =>
    intro A hA
    -- a test that makes all the others immaterial
    obtain ⟨m, hm, low⟩ : ∃ m ∈ A, ∀ e ∈ A, M.Absorbs F m e := by
      have hne : A.Nonempty := Finset.card_pos.1 (by omega)
      clear hA ih
      induction hne using Finset.Nonempty.cons_induction with
      | singleton a => exact ⟨a, by simp, by simpa using hc a a⟩
      | cons a s _ _ ih =>
        obtain ⟨m, hm, h⟩ := ih
        rcases hc a m with k | k
        · exact ⟨a, by simp, fun e he => (Finset.mem_cons.1 he).elim
            (fun h => by subst h; exact (hc _ _).elim id id) fun he => k.trans hcl (h e he)⟩
        · exact ⟨m, by simp [hm], fun e he => (Finset.mem_cons.1 he).elim (fun h => h ▸ k) (h e)⟩
    obtain ⟨w, hwA, hw⟩ := ih (A.erase m) (by rw [Finset.card_erase_of_mem hm]; omega)
    have before (p : List E) : (∀ e ∈ p, e ∈ A) → ∀ x ∈ F, M.Alike (M.effect m (M.final p x)) (M.effect m x) := by
      induction p with
      | nil => exact fun _ _ _ _ => rfl
      | cons e p ih =>
        intro h x hx v
        have h1 := ih (fun e he => h e (by simp [he])) _ (hcl e x hx) v
        exact h1.trans ((low e (h e (by simp)) x hx).1 v)
    have again (p : List E) (hp : ∀ e ∈ p, e ∈ A) (x) (hx : x ∈ F) : M.read m (M.final p x) = M.read m (M.effect m x) :=
      (hr m _ (mem p x hx)).symm.trans ((before p hp x hx).read m)
    have later {x y} (hx : x ∈ F) (hy : y ∈ F) (v : List E) : (∀ e ∈ v, e ∈ A) →
        (∀ e ∈ v, M.read e (M.effect m x) = M.read e (M.effect m y)) →
          M.run (preset v) (M.effect m x) = M.run (preset v) (M.effect m y) := by
      induction v with
      | nil => exact fun _ _ => rfl
      | cons e v ih =>
        intro h k
        have he := low e (h e (by simp))
        simp only [preset, run, k e (by simp)]
        rw [(he x hx).2 v, (he y hy).2 v, ih (fun e he => h e (by simp [he])) fun e he => k e (by simp [he])]
    have table (v : List E) : (∀ e ∈ v, e ∈ A) → ∀ x ∈ F, ∀ y ∈ F,
        M.run (preset v) (M.effect m x) = M.run (preset v) (M.effect m y) →
          ∀ e ∈ v, M.read e (M.effect m x) = M.read e (M.effect m y) := by
      induction v with
      | nil => simp
      | cons e v ih =>
        intro h x hx y hy k
        have he := low e (h e (by simp))
        obtain ⟨k1, k2⟩ := List.cons.inj k
        exact List.forall_mem_cons.2 ⟨k1, ih (fun e he => h e (by simp [he])) x hx y hy
          (((he x hx).2 v).symm.trans (k2.trans ((he y hy).2 v)))⟩
    have hwA' (e) (he : e ∈ w) : e ∈ A := Finset.mem_of_mem_erase (hwA e he)
    refine ⟨w ++ m :: A.toList, fun e he => ?_, fun x hx y hy h v hv => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact hwA' e he
      · rcases List.mem_cons.1 he with rfl | he
        exacts [hm, Finset.mem_toList.1 he]
    obtain ⟨h1, h2⟩ := run_append_iff.1 h
    simp only [preset, run, List.cons.injEq] at h2
    have T := table A.toList (by simp) x hx y hy
      ((before w hwA' x hx _).symm.trans (h2.2.trans (before w hwA' y hy _)))
    have T (e) (he : e ∈ A) := T e (Finset.mem_toList.2 he)
    by_cases hmv : m ∈ v
    · obtain ⟨p, q, rfl, hp⟩ := List.eq_append_cons_of_mem hmv
      have hpA (e) (he : e ∈ p) : e ∈ A := hv e (by simp [he])
      refine run_append_iff.2 ⟨hw x hx y hy h1 p fun e he => Finset.mem_erase.2 ⟨fun k => hp (k ▸ he), hpA e he⟩, ?_⟩
      simp only [preset, run]
      rw [again p hpA x hx, again p hpA y hy, T m hm, before p hpA x hx q, before p hpA y hy q,
        later hx hy q (fun e he => hv e (by simp [he])) fun e he => T e (hv e (by simp [he]))]
    · exact hw x hx y hy h1 v fun e he => Finset.mem_erase.2 ⟨fun k => hmv (k ▸ he), hv e he⟩

theorem greatest_of_commuting_iff {X E : Type*} [Finite E] (eff : E → X → X) (idem : ∀ e x, eff e (eff e x) = eff e x)
    (comm : ∀ e e' x, eff e (eff e' x) = eff e' (eff e x)) :
    (∀ (Y : Type) (read : E → X → Y), (∀ e x, read e (eff e x) = read e x) →
      ∃ w : List E, ∀ t, (Model.mk read eff).Refines (fun _ => True) (preset w) t) ↔
        ∀ e e', (∀ x, eff e (eff e' x) = eff e x) ∨ ∀ x, eff e' (eff e x) = eff e' x := by
  classical
  constructor
  · intro H e e'
    by_contra! hn
    obtain ⟨⟨x, hx⟩, y, hy⟩ := hn
    have hne : e' ≠ e := fun h => hx (h ▸ idem e x)
    let read (a : E) (z : X) : Bool := if a = e then decide (eff e z = eff e x)
      else if a = e' then decide (eff e' z = eff e' y) else true
    have hr : ∀ a z, read a (eff a z) = read a z := fun a z => by simp only [read]; split_ifs with h h' <;> simp_all
    obtain ⟨w, hw⟩ := H Bool read hr
    have key (w : List E) :
        (∀ z, (Model.mk read eff).run (preset w) z = (Model.mk read eff).run (preset w) (eff e' z)) ∨
        ∀ z, (Model.mk read eff).run (preset w) z = (Model.mk read eff).run (preset w) (eff e z) := by
      induction w with
      | nil => exact .inl fun _ => rfl
      | cons a w ih =>
        by_cases h : a = e
        · subst h; exact .inr fun z => by simp only [preset, run, hr, idem]
        by_cases h' : a = e'
        · subst h'; exact .inl fun z => by simp only [preset, run, hr, idem]
        have hc (z) : read a z = true := by simp [read, h, h']
        exact ih.imp (fun k z => by simp only [preset, run, hc, comm a e' z, ← k]) fun k z => by
          simp only [preset, run, hc, comm a e z, ← k]
    rcases key w with k | k
    · have := hw (preset [e]) _ _ trivial trivial (k x)
      simp [preset, run, read] at this
      exact hx this
    · have := hw (preset [e']) _ _ trivial trivial (k y)
      simp [preset, run, read, hne] at this
      exact hy this
  · intro h Y read hr
    have abs {e e'} (h : ∀ x, eff e (eff e' x) = eff e x) : (Model.mk read eff).Absorbs Set.univ e e' := fun x _ =>
      ⟨fun v => congrArg _ (h x), fun v => congrArg _ ((comm e' e x).trans (h x))⟩
    exact exists_greatest_of_absorbs (F := Set.univ) (fun _ _ _ => trivial) (fun e x _ => hr e x)
      fun e e' => (h e e').imp abs abs

end Model

namespace Reset

theorem absorbs_not_fixed : (∀ e e', model.Absorbs Set.univ e e') ∧ model.Pointwise (disagreements (fun _ => True) id) ∧
    ¬ model.fixed (disagreements (fun _ => True) id) :=
  ⟨fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, pointwise, fun ⟨_, hw⟩ => not_adaptive ⟨_, hw⟩⟩

end Reset

namespace NumberAndBit

/-- States are a number and a bit.  Test `k` reads the number, and the bit if the number is `k`.  Nothing is changed. -/
def model : Model (ℕ × Bool) ℕ (ℕ × Bool) := ⟨fun k x => (x.1, decide (x.1 = k) && x.2), fun _ x => x⟩

theorem adaptive_not_fixed :
    (∀ k x, {x' | model.read k x' = model.read k x}.encard ≤ 2) ∧
      model.adaptive (disagreements (fun _ => True) Prod.snd) ∧
      ¬ model.fixed (disagreements (fun _ => True) Prod.snd) := by
  refine ⟨fun k x => ?_, ⟨.ask 0 fun y => .ask y.1 fun _ => .done (), ?_⟩, ?_⟩
  · refine (Set.encard_le_encard (t := {(x.1, true), (x.1, false)}) ?_).trans
      ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))
    rintro ⟨n, b⟩ h
    obtain rfl : n = x.1 := (Prod.ext_iff.1 h).1
    cases b <;> simp
  · rintro ⟨n, b⟩ ⟨m, c⟩ ⟨-, -, hq⟩ h
    simp only [Model.run, model, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, ⟨-, h⟩, -⟩ := h
    exact hq (by simpa using h)
  · rintro ⟨w, hw⟩
    obtain ⟨n, hn⟩ := w.toFinset.exists_notMem
    refine hw (n, true) (n, false) ⟨trivial, trivial, by simp⟩
      ((Model.run_preset_eq_iff_of_read_effect fun _ _ _ => rfl).2 fun k hk => ?_)
    have : n ≠ k := by rintro rfl; exact hn (by simpa using hk)
    simp [model, this]

end NumberAndBit

end Cascade.Inquiry.DisturbingTests.AdaptivePlans
