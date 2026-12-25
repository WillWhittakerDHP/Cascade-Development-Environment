import CascadeMemory.Support.Relevance.QuestionRelevance

/-!
# Measuring by difference

Situations `(b₁, b₂, m)` in an abelian group: the control shows `b₁`, the sample shows `b₂ + m`, and the
question is `m`.  With `m` free, the control completes the sample iff the sample's background
is a function of the control's (`completes_iff`); a shared background is one case, a known offset another.  With a
shared background every pair of readings occurs and the answer is their difference (`shared_readings`), and
neither narrows the answer alone (`difference_silent`; for the control on the situations, `control_silent`).  For a
nontrivial group both readings are essential (`difference_flip`), and with independent backgrounds not even the two
together determine the answer (`independent_fails`).  So the need for the control depends on the family: restricting to
a shared background makes it needed, and fixing that background at a known value makes it unneeded (`need_changes`).

The records of the shared family are those of all situations (`image_readings`), so no test on them alone tells the
two families apart.  Added to them, a reading of `b₂` refutes a shared background wherever it fails, though by itself
that reading too has the same image on both families (`background_refutes`).  So does a sample known to have the value
`k` (`known_sample_refutes`), for that sample.
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Examples.DifferenceMeasurement

open Cascade.Observation Cascade.Support.Relevance

variable {G : Type} [AddCommGroup G]

/-- The situations whose two backgrounds are the same. -/
def shared (G : Type) : Set (G × G × G) := {p | p.1 = p.2.1}

/-- The readings of the control and of the sample. -/
def readings (p : G × G × G) : G × G := (p.1, p.2.1 + p.2.2)

theorem completes_iff (B : Set (G × G)) :
    Resolves {p : G × G × G | (p.1, p.2.1) ∈ B} readings (·.2.2) ↔
      ∀ b c c', (b, c) ∈ B → (b, c') ∈ B → c = c' := by
  constructor
  · intro h b c c' hc hc'
    exact (sub_eq_zero.1 (h (b, c, c' - c) hc (b, c', 0) hc' (by simp [readings]))).symm
  · rintro h ⟨b, c, m⟩ hx ⟨b', c', m'⟩ hy he
    obtain ⟨rfl, he⟩ := Prod.ext_iff.1 he
    obtain rfl := h _ _ _ hx hy
    exact add_left_cancel he

theorem independent_fails [Nontrivial G] : ¬ Resolves Set.univ (readings (G := G)) (·.2.2) := fun h =>
  let ⟨a, b, hab⟩ := exists_pair_ne G
  hab ((completes_iff Set.univ).1 h 0 a b trivial trivial)

theorem shared_readings (r : G × G) (m : G) : (∃ p ∈ shared G, readings p = r ∧ p.2.2 = m) ↔ m = r.2 - r.1 := by
  constructor
  · rintro ⟨⟨b, c, m⟩, h, rfl, rfl⟩
    obtain rfl : b = c := h
    simp [readings]
  · rintro rfl
    exact ⟨(r.1, r.1, r.2 - r.1), rfl, by simp [readings], rfl⟩

theorem image_readings : readings '' shared G = readings '' Set.univ :=
  (Set.image_mono (Set.subset_univ _)).antisymm fun r _ =>
    let ⟨p, hp, h, _⟩ := (shared_readings r _).2 rfl
    ⟨p, hp, h⟩

omit [AddCommGroup G] in
theorem control_silent (c : G) :
    Cascade.Answer.Field (Cascade.Family.restrict (shared G) (·.1 = c)) (·.2.2) = Set.univ :=
  Set.eq_univ_of_forall fun m => ⟨(c, c, m), ⟨rfl, rfl⟩, rfl⟩

theorem need_changes [Nontrivial G] (k : G) :
    ¬ Resolves Set.univ (readings (G := G)) (·.2.2) ∧
      (Resolves (shared G) readings (·.2.2) ∧ ¬ Resolves (shared G) (fun p => p.2.1 + p.2.2) (·.2.2)) ∧
      Resolves {p ∈ shared G | p.2.1 = k} (fun p => p.2.1 + p.2.2) (·.2.2) := by
  refine ⟨independent_fails, ⟨(completes_iff {b | b.1 = b.2}).2 fun _ _ _ h h' => h.symm.trans h', fun h => ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := exists_ne (0 : G)
    exact ha (h (0, 0, a) rfl (a, a, 0) rfl (by simp))
  · rintro ⟨a, b, m⟩ ⟨-, rfl⟩ ⟨a', b', m'⟩ ⟨-, hb⟩ hs
    obtain rfl : b' = b := hb
    exact add_left_cancel hs

theorem difference_flip [Nontrivial G] (i : Fin 2) : Flip Set.univ (fun x : Fin 2 → G => x 1 - x 0) i := by
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  refine ⟨0, trivial, Pi.single i a, trivial, fun j hj => by simp [hj], ?_⟩
  fin_cases i <;> simp [ha, ha.symm]

theorem difference_silent (i : Fin 2) (v : G) :
    Cascade.Answer.Field {x : Fin 2 → G | x i = v} (fun x => x 1 - x 0) = Set.univ :=
  Set.eq_univ_of_forall fun m => by
    fin_cases i
    exacts [⟨![v, v + m], rfl, by simp⟩, ⟨![v - m, v], rfl, by simp⟩]

theorem background_refutes :
    (·.2.1) '' shared G = (·.2.1) '' (Set.univ : Set (G × G × G)) ∧
      ∀ p : G × G × G, (readings p, p.2.1) ∈ (fun p => (readings p, p.2.1)) '' shared G ↔ p ∈ shared G := by
  refine ⟨Set.ext fun b => ⟨fun ⟨p, _, h⟩ => ⟨p, trivial, h⟩, fun ⟨p, _, h⟩ => ⟨(p.2.1, p.2.1, 0), rfl, h⟩⟩,
    fun p => ⟨?_, fun h => ⟨p, h, rfl⟩⟩⟩
  rintro ⟨p', hp', h⟩
  simp only [readings, Prod.mk.injEq] at h
  exact h.1.1.symm.trans (hp'.trans h.2)

theorem known_sample_refutes {k : G} {p : G × G × G} (hp : p.2.2 = k) :
    readings p ∈ readings '' {p ∈ shared G | p.2.2 = k} ↔ p ∈ shared G := by
  refine ⟨?_, fun h => ⟨p, ⟨h, hp⟩, rfl⟩⟩
  rintro ⟨p', ⟨hs, hk⟩, h⟩
  simp only [readings, Prod.mk.injEq, hk, hp, add_left_inj] at h
  exact h.1.symm.trans (hs.trans h.2)

end Cascade.Family.Expansion.Examples.DifferenceMeasurement
