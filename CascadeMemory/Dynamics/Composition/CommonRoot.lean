import CascadeMemory.Dynamics.Composition.JointReturn

/-!
# Common roots of commuting words, and the least joint loop

Commuting words are powers of one word (Lyndon and Schützenberger; `exists_common_root`).  So when the
nonempty shared projections of two local loops commute they are `t ^ a` and `t ^ b` with `t` nonempty, and `m`
and `n` turns close into one loop of the whole iff `(m, n)` is a multiple of `(b / g, a / g)`,
`g = gcd a b` (`joint_loop_iff_multiple`).  With a single event, shared by both parts, commuting is
automatic and the joint loops of whole turns have the common multiples of the two lengths as their lengths
(`tick_joint_loop_iff`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Composition
open Cascade.Dynamics.Runs Cascade.Histories.JointReturns
open Bisimulation (LTS)

variable {X Y L : Type}

theorem exists_common_root {x y : List L} (h : x ++ y = y ++ x) :
    ∃ t a b, x = lpow t a ∧ y = lpow t b := by
  induction hn : x.length + y.length using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    wlog hle : x.length ≤ y.length generalizing x y
    · obtain ⟨t, a, b, hy, hx⟩ := this h.symm (by omega) (by omega)
      exact ⟨t, b, a, hx, hy⟩
    rcases eq_or_ne x [] with rfl | hx
    · exact ⟨y, 0, 1, rfl, by simp [lpow_succ]⟩
    obtain ⟨z, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append x y)
      (h ▸ List.prefix_append y x) hle
    have hpos := List.length_pos_iff.2 hx
    obtain ⟨t, a, b, ha, hb⟩ := ih (x.length + z.length) (by simp at hn; omega)
      (List.append_cancel_left (h.trans (List.append_assoc x z x))) rfl
    exact ⟨t, a, a + b, ha, by rw [lpow_add, ← ha, ← hb]⟩

theorem joint_loop_iff_multiple (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A]
    [DecidablePred B] {x : X} {y : Y} {p q t : List L} (hp : ∀ c ∈ p, A c) (hq : ∀ c ∈ q, B c)
    (rp : Run S x p x) (rq : Run T y q y) {a b : ℕ} (ht : t ≠ []) (hb0 : 0 < b)
    (ha : proj B p = lpow t a) (hb : proj A q = lpow t b) (m n : ℕ) :
    (∃ w, Run (sync S T A B) (x, y) w (x, y) ∧ proj A w = lpow p m ∧ proj B w = lpow q n) ↔
      ∃ k, m = b / a.gcd b * k ∧ n = a / a.gcd b * k := by
  have hg := Nat.gcd_pos_of_pos_right a hb0
  have hpow : lpow (proj B p) m = lpow (proj A q) n ↔ a * m = b * n := by
    rw [ha, hb, ← lpow_mul, ← lpow_mul]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg List.length h
    rw [length_lpow, length_lpow] at this
    exact Nat.eq_of_mul_eq_mul_right (List.length_pos_iff.2 ht) this
  rw [joint_loop_iff S T A B hp hq rp rq, hpow]
  obtain ⟨g, a', b', hg', hco, rfl, rfl⟩ := Nat.exists_coprime' hg
  have hgcd : (a' * g).gcd (b' * g) = g := by rw [Nat.gcd_mul_right, hco, one_mul]
  rw [hgcd, Nat.mul_div_cancel _ hg', Nat.mul_div_cancel _ hg']
  constructor
  · intro h
    have h' : a' * m = b' * n := Nat.eq_of_mul_eq_mul_right hg' (by linarith)
    obtain ⟨k, rfl⟩ := hco.symm.dvd_of_dvd_mul_left (Dvd.intro n h'.symm)
    exact ⟨k, rfl, (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right hb0) (by linarith)).symm⟩
  · rintro ⟨k, rfl, rfl⟩; ring

theorem tick_joint_loop_iff [Subsingleton L] (S : LTS X L) (T : LTS Y L) {A B : L → Prop} [DecidablePred A]
    [DecidablePred B] (hA : ∀ c, A c) (hB : ∀ c, B c) {x : X} {y : Y} {p q : List L}
    (rp : Run S x p x) (rq : Run T y q y) (l : ℕ) :
    (∃ w m n, Run (sync S T A B) (x, y) w (x, y) ∧ proj A w = lpow p m ∧ proj B w = lpow q n ∧
        w.length = l) ↔ p.length.lcm q.length ∣ l := by
  constructor
  · rintro ⟨w, m, n, -, h1, h2, rfl⟩
    rw [proj_of_all A fun c _ => hA c] at h1
    rw [proj_of_all B fun c _ => hB c] at h2
    exact Nat.lcm_dvd (by rw [h1, length_lpow]; exact Dvd.intro_left _ rfl)
      (by rw [h2, length_lpow]; exact Dvd.intro_left _ rfl)
  · intro h
    obtain ⟨m, hm⟩ := (Nat.dvd_lcm_left _ _).trans h
    obtain ⟨n, hn⟩ := (Nat.dvd_lcm_right _ _).trans h
    have e : lpow p m = lpow q n := List.ext_getElem
      (by rw [length_lpow, length_lpow, mul_comm, ← hm, hn, mul_comm]) fun _ _ _ => Subsingleton.elim _ _
    have eA := proj_of_all A (w := lpow p m) fun c _ => hA c
    have eB := (proj_of_all B (w := lpow p m) fun c _ => hB c).trans e
    exact ⟨lpow p m, m, n, (run_sync_iff S T A B).2 ⟨eA.symm ▸ rp.lpow m, eB.symm ▸ rq.lpow n⟩, eA, eB,
      by rw [length_lpow, mul_comm, ← hm]⟩

end Cascade.Dynamics.Composition
