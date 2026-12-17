import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Basic

/-!
# Family reports and future tests (B032 brief source, checked as supplied)
-/

namespace FutureTests

variable {X O : Type*}

def Hit (D T : Set X) : Prop := ∃ x ∈ D, x ∈ T

def Same (S : Set (Set X)) (D E : Set X) : Prop :=
  ∀ T ∈ S, Hit D T ↔ Hit E T

def Covered (S : Set (Set X)) (B : Set X) : Prop :=
  ∀ x ∈ B, ∃ T ∈ S, x ∈ T ∧ T ⊆ B

theorem hit_iff_covered (S : Set (Set X)) (B : Set X) :
    (∀ D E, Same S D E → (Hit D B ↔ Hit E B)) ↔ Covered S B := by
  classical
  constructor
  · intro h x hx
    by_contra bad
    have he : Same S (insert x Bᶜ) Bᶜ := by
      intro T hT
      constructor
      · rintro ⟨z, hz, hzT⟩
        rcases hz with rfl | hz
        · by_contra hmiss
          apply bad
          refine ⟨T, hT, hzT, ?_⟩
          intro y hy
          by_contra hyn
          exact hmiss ⟨y, hyn, hy⟩
        · exact ⟨z, hz, hzT⟩
      · rintro ⟨z, hz, hzT⟩
        exact ⟨z, Or.inr hz, hzT⟩
    obtain ⟨z, hz, hzB⟩ := (h _ _ he).mp ⟨x, Or.inl rfl, hx⟩
    exact hz hzB
  · intro cov D E h
    constructor
    · rintro ⟨x, hx, hxB⟩
      obtain ⟨T, ht, hxt, sub⟩ := cov x hxB
      obtain ⟨y, hy, hyt⟩ := (h T ht).mp ⟨x, hx, hxt⟩
      exact ⟨y, hy, sub hyt⟩
    · rintro ⟨x, hx, hxB⟩
      obtain ⟨T, ht, hxt, sub⟩ := cov x hxB
      obtain ⟨y, hy, hyt⟩ := (h T ht).mpr ⟨x, hx, hxt⟩
      exact ⟨y, hy, sub hyt⟩

variable (R : O → X → X → Prop)

def post (o : O) (D : Set X) : Set X := {y | ∃ x ∈ D, R o x y}
def pre (o : O) (T : Set X) : Set X := {x | ∃ y ∈ T, R o x y}

def run (D : Set X) : List O → Set X
  | [] => D
  | o :: w => run (post R o D) w

def pull (T : Set X) : List O → Set X
  | [] => T
  | o :: w => pre R o (pull T w)

theorem hit_post (D T : Set X) (o : O) :
    Hit (post R o D) T ↔ Hit D (pre R o T) := by
  constructor
  · rintro ⟨y, ⟨x, hx, hxy⟩, hy⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨y, ⟨x, hx, hxy⟩, hy⟩

theorem hit_run (D T : Set X) (w : List O) :
    Hit (run R D w) T ↔ Hit D (pull R T w) := by
  induction w generalizing D with
  | nil => rfl
  | cons o w ih => rw [run, ih, pull, hit_post]

theorem future_iff_covered (S Q : Set (Set X)) :
    (∀ D E, Same S D E → ∀ w, Same Q (run R D w) (run R E w)) ↔
    ∀ w, ∀ T ∈ Q, Covered S (pull R T w) := by
  constructor
  · intro h w T ht
    apply (hit_iff_covered _ _).mp
    intro D E he
    rw [← hit_run, ← hit_run]
    exact h D E he w T ht
  · intro h D E he w T ht
    rw [hit_run, hit_run]
    exact (hit_iff_covered _ _).mpr (h w T ht) D E he

theorem update_iff_covered (S : Set (Set X)) :
    (∀ D E, Same S D E → ∀ o, Same S (post R o D) (post R o E)) ↔
    ∀ o, ∀ T ∈ S, Covered S (pre R o T) := by
  constructor
  · intro h o T ht
    apply (hit_iff_covered _ _).mp
    intro D E he
    rw [← hit_post, ← hit_post]
    exact h D E he o T ht
  · intro h D E he o T ht
    rw [hit_post, hit_post]
    exact (hit_iff_covered _ _).mpr (h o T ht) D E he

def Tests (Q : Set (Set X)) (L : Set (List O)) : Set (Set X) :=
  {B | ∃ w ∈ L, ∃ T ∈ Q, B = pull R T w}

theorem same_tests (Q : Set (Set X)) (L : Set (List O)) (D E : Set X) :
    Same (Tests R Q L) D E ↔ ∀ w ∈ L, Same Q (run R D w) (run R E w) := by
  constructor
  · intro h w hw T ht
    rw [hit_run, hit_run]
    exact h _ ⟨w, hw, T, ht, rfl⟩
  · intro h B hb
    obtain ⟨w, hw, T, ht, rfl⟩ := hb
    rw [← hit_run, ← hit_run]
    exact h w hw T ht

theorem mixed_iff_covered (Q : Set (Set X)) (L : Set (List O)) (empty : [] ∈ L) :
    (∀ D E, (∀ w ∈ L, Same Q (run R D w) (run R E w)) →
      ∀ w, Same Q (run R D w) (run R E w)) ↔
    ∀ o, ∀ B ∈ Tests R Q L, Covered (Tests R Q L) (pre R o B) := by
  rw [← update_iff_covered]
  constructor
  · intro h D E he o
    apply (same_tests R Q L _ _).mpr
    intro w _
    exact h D E ((same_tests R Q L D E).mp he) (o :: w)
  · intro step D E he w
    have hs := (same_tests R Q L D E).mpr he
    clear he
    induction w generalizing D E with
    | nil => exact (same_tests R Q L D E).mp hs [] empty
    | cons o w ih => exact ih _ _ (step D E hs o)

def hull (S : Set (Set X)) (D : Set X) : Set X :=
  {x | ∀ T ∈ S, x ∈ T → Hit D T}

theorem hull_same (S : Set (Set X)) (D : Set X) : Same S D (hull S D) := by
  intro T ht
  constructor
  · rintro ⟨x, hx, hxt⟩
    exact ⟨x, fun U _ hxu => ⟨x, hx, hxu⟩, hxt⟩
  · rintro ⟨x, hx, hxt⟩
    exact hx T ht hxt

theorem hull_greatest (S : Set (Set X)) (D E : Set X) (he : Same S D E) :
    E ⊆ hull S D := by
  intro x hx T ht hxt
  exact (he T ht).mpr ⟨x, hx, hxt⟩

theorem same_hull_eq (S : Set (Set X)) (D E : Set X) (he : Same S D E) :
    hull S D = hull S E := by
  ext x
  constructor
  · exact fun h T ht hxt => (he T ht).mp (h T ht hxt)
  · exact fun h T ht hxt => (he T ht).mpr (h T ht hxt)

theorem hull_hit_iff (S : Set (Set X)) (B : Set X) :
    (∀ D, Hit D B ↔ Hit (hull S D) B) ↔ Covered S B := by
  constructor
  · intro h
    apply (hit_iff_covered _ _).mp
    intro D E he
    rw [h D, h E, same_hull_eq S D E he]
  · intro hc D
    exact (hit_iff_covered S B).mpr hc _ _ (hull_same S D)

theorem reconstruction_iff_covered (S Q : Set (Set X)) :
    (∀ D w, Same Q (run R D w) (run R (hull S D) w)) ↔
    ∀ w, ∀ T ∈ Q, Covered S (pull R T w) := by
  constructor
  · intro h w T ht
    apply (hull_hit_iff _ _).mp
    intro D
    rw [← hit_run, ← hit_run]
    exact h D w T ht
  · intro h D w
    exact (future_iff_covered R S Q).mpr h _ _ (hull_same S D) w

theorem all_recovered_iff (S : Set (Set X)) :
    (∀ D, hull S D = D) ↔ ∀ x : X, {x} ∈ S := by
  constructor
  · intro h x
    have c : Covered S {x} := (hull_hit_iff S {x}).mp (fun D => by rw [h])
    obtain ⟨T, ht, hxt, sub⟩ := c x rfl
    have eq : T = {x} := Set.Subset.antisymm sub (by
      intro z hz
      have ez : z = x := hz
      exact ez.symm ▸ hxt)
    exact eq ▸ ht
  · intro h D
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hx {x} (h x) rfl
      have eq : y = x := hxy
      exact eq ▸ hy
    · exact fun x hx T _ hxt => ⟨x, hx, hxt⟩

end FutureTests

namespace HistoricalTests

variable {Hist Z Z' Y Y' : Type*}

def typeOf (Ψ : Set (Set Hist)) (h : Hist) : Set (Set Hist) := {ψ ∈ Ψ | h ∈ ψ}

def StepCover (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) : Prop :=
  ∀ h y', (∃ z', σ (fin h) z' ∧ v' z' = y') → ∀ S : Set Hist,
    (∀ s ∈ S, w (fin s) = w (fin h)) →
    (∀ F : Finset (Set Hist), ↑F ⊆ typeOf Ψ h → ∃ s ∈ S, ↑F ⊆ typeOf Ψ s) →
    ∀ F : Finset (Set Hist), ↑F ⊆ typeOf Ψ h →
      ∃ s ∈ S, (∃ z', σ (fin s) z' ∧ v' z' = y') ∧ ↑F ⊆ typeOf Ψ s

variable (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y) (Ψ : Set (Set Hist))

def Next (h : Hist) (y' : Y') : Prop := ∃ z', σ (fin h) z' ∧ v' z' = y'

def FiniteCertificate : Prop :=
  ∀ h y', Next fin σ v' h y' →
    ∃ G : Finset (Set Hist), ↑G ⊆ typeOf Ψ h ∧
      ∀ s, w (fin s) = w (fin h) → ↑G ⊆ typeOf Ψ s → Next fin σ v' s y'

theorem stepCover_iff_finiteCertificate :
    StepCover fin σ v' w Ψ ↔ FiniteCertificate fin σ v' w Ψ := by
  classical
  constructor
  · intro cover h y' hy
    by_contra noCert
    let S := {s | w (fin s) = w (fin h) ∧ ¬Next fin σ v' s y'}
    have matchAll : ∀ F : Finset (Set Hist), ↑F ⊆ typeOf Ψ h →
        ∃ s ∈ S, ↑F ⊆ typeOf Ψ s := by
      intro F hF
      by_contra miss
      apply noCert
      refine ⟨F, hF, ?_⟩
      intro s hsame hs
      by_contra hn
      exact miss ⟨s, ⟨hsame, hn⟩, hs⟩
    have h0 : ↑(∅ : Finset (Set Hist)) ⊆ typeOf Ψ h := by simp
    obtain ⟨s, hs, hnext, _⟩ :=
      cover h y' hy S (fun _ a => a.1) matchAll ∅ h0
    exact hs.2 hnext
  · intro cert h y' hy S same matchAll F hF
    obtain ⟨G, hG, force⟩ := cert h y' hy
    have hFG : ↑(F ∪ G) ⊆ typeOf Ψ h := by
      intro ψ hψ
      exact (Finset.mem_union.mp hψ).elim (fun h1 => hF h1) (fun h2 => hG h2)
    obtain ⟨s, hs, hsub⟩ := matchAll (F ∪ G) hFG
    exact ⟨s, hs, force s (same s hs) (fun _ h1 => hsub (Finset.mem_union_right F h1)),
      fun _ h1 => hsub (Finset.mem_union_left G h1)⟩

def Cells : Set (Set Hist) :=
  {C | ∃ y G, C = {s | w (fin s) = y ∧ ↑(G : Finset (Set Hist)) ⊆ typeOf Ψ s}}

theorem certificate_iff_covered :
    FiniteCertificate fin σ v' w Ψ ↔
    ∀ y', FutureTests.Covered (Cells fin w Ψ) {h | Next fin σ v' h y'} := by
  constructor
  · intro cert y' h hn
    obtain ⟨G, hG, force⟩ := cert h y' hn
    exact ⟨_, ⟨w (fin h), G, rfl⟩, ⟨rfl, hG⟩, fun s hs => force s hs.1 hs.2⟩
  · intro cov h y' hy
    obtain ⟨C, ⟨y, G, rfl⟩, hh, sub⟩ := cov y' h hy
    exact ⟨G, hh.2, fun s e hs => sub ⟨e.trans hh.1, hs⟩⟩

theorem stepCover_iff_covered :
    StepCover fin σ v' w Ψ ↔
    ∀ y', FutureTests.Covered (Cells fin w Ψ) {h | Next fin σ v' h y'} :=
  (stepCover_iff_finiteCertificate _ _ _ _ _).trans (certificate_iff_covered _ _ _ _ _)

end HistoricalTests

namespace OverwriteExample

abbrev State := Bool × Bool × Bool

def q (x : State) : Bool := x.1 && x.2.1 && x.2.2

def act (target : Bool) (x : State) (letter : Bool) : State :=
  if letter then (true, x.2.1, x.2.2) else (x.1, target, x.2.2)

theorem commute (t : Bool) (x : State) :
    act t (act t x true) false = act t (act t x false) true := rfl

def run (t : Bool) (x : State) : List Bool → State
  | [] => x
  | l :: w => run t (act t x l) w

theorem normal (t : Bool) (x : State) (w : List Bool) :
    run t x w = (if true ∈ w then true else x.1,
                 if false ∈ w then t else x.2.1, x.2.2) := by
  induction w generalizing x with
  | nil => simp [run]
  | cons l w ih =>
    cases l <;> simp [run, ih, act, List.mem_cons]

def Pure (w : List Bool) : Prop := true ∉ w ∨ false ∉ w

def Separate (t : Bool) (x y : State) : Prop :=
  ∀ w, Pure w → q (run t x w) = q (run t y w)

theorem pure_agree : Separate true (false,false,false) (false,false,true) := by
  intro w hw
  rw [normal, normal]
  rcases hw with h | h <;> simp [q, h]

theorem mixed_separates :
    q (run true (false,false,false) [true,false]) ≠
    q (run true (false,false,true) [true,false]) := by decide

theorem control_composes (x y : State) (h : Separate false x y) (w : List Bool) :
    q (run false x w) = q (run false y w) := by
  by_cases hb : false ∈ w
  · simp [normal, hb, q]
  · exact h w (Or.inr hb)

end OverwriteExample
