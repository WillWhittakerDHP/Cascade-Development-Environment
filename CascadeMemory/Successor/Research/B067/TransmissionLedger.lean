import Mathlib
import Research.B067.WallLedger

/-!
# B067 — the transmission rule is the per-source cost of run-labelled reports (all logs)

`Wall.transmission` is unchanged (runs are `List.splitBy sameRun`, run cost is the cost of the
run's first report's source). Each report is labelled by `(run index, source)` (`WallLedger.labelled`).

* `runs_homogeneous`: every report of a run has the source of the run's first report.
* `transmission_eq_pcost_labelled`: for every `d`, every log and every history,
  `transmission d xs h = pcost (d * changes) (fun p => p.2.cost) (labelled xs) h`.
* `transmission_eq_of_labelled_perm`: two logs whose labelled lists are permutations of each other
  have the same transmission cost; `transmission_eq_pcost_of_perm`: reading the labelled reports in
  any order gives the transmission cost (from `ledger_perm`).
* `transmission_CAB_eq_CBA`: example: swapping `A, B` inside their run.
-/

namespace B067.TransmissionLedger

open B067.Wall B067.Ledger B067.WallLedger

/-- The transmission penalty of a list of runs. -/
def penRuns (Rs : List (List Report)) (h : H) : ℕ :=
  ((Rs.filter (fun run => run.any (·.viol h))).map runCost).sum

lemma transPen_eq_penRuns (xs : List Report) (h : H) : transPen xs h = penRuns (runs xs) h := rfl

lemma sameRun_src {a b : Report} (hab : sameRun a b = true) : a.src = b.src := by
  simp only [sameRun, Bool.and_eq_true, beq_iff_eq] at hab
  exact hab.1

lemma chain_src : ∀ (t : List Report) (a : Report),
    List.IsChain (fun x y => sameRun x y = true) (a :: t) → ∀ r ∈ a :: t, r.src = a.src
  | [], a, _, r, hr => by simp at hr; rw [hr]
  | b :: t, a, hc, r, hr => by
    rw [List.isChain_cons_cons] at hc
    have hab := sameRun_src hc.1
    rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · rw [chain_src t b hc.2 r hr, hab]

/-- Runs are homogeneous in source. -/
theorem runs_homogeneous (xs : List Report) :
    ∀ L ∈ runs xs, ∀ r ∈ L, ∀ a ∈ L.head?, r.src = a.src := by
  intro L hL r hr a ha
  cases L with
  | nil => simp at ha
  | cons b t =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
    subst ha
    exact chain_src t b (List.isChain_of_mem_splitBy hL) r hr

/-- The label of a report in run `n`. -/
def lab (n : ℕ) (r : Report) : LReport H (ℕ × Src) := ⟨(n, r.src), r.viol⟩

lemma labelRuns_cons (L : List Report) (Rs : List (List Report)) (n : ℕ) :
    labelRuns (L :: Rs) n = L.map (lab n) ++ labelRuns Rs (n + 1) := rfl

lemma violSrc_append {σ : Type*} [DecidableEq σ] (xs ys : List (LReport H σ)) (h : H) :
    violSrc (xs ++ ys) h = violSrc xs h ∪ violSrc ys h := by
  simp [violSrc, List.filter_append, List.map_append, List.toFinset_append]

lemma mem_violSrc {σ : Type*} [DecidableEq σ] {xs : List (LReport H σ)} {h : H} {p : σ} :
    p ∈ violSrc xs h ↔ ∃ r ∈ xs, r.viol h = true ∧ r.src = p := by
  simp [violSrc, List.mem_toFinset, List.mem_map, List.mem_filter, and_assoc]

lemma labelRuns_fst : ∀ (Rs : List (List Report)) (m : ℕ), ∀ x ∈ labelRuns Rs m, m ≤ x.src.1
  | [], _, x, hx => by simp [labelRuns] at hx
  | L :: Rs, m, x, hx => by
    rw [labelRuns_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx; simp [lab]
    · have := labelRuns_fst Rs (m + 1) x hx; omega

lemma violSrc_run (n : ℕ) (a : Report) (t : List Report)
    (hom : ∀ r ∈ a :: t, r.src = a.src) (h : H) :
    violSrc ((a :: t).map (lab n)) h =
      if (a :: t).any (·.viol h) then {(n, a.src)} else ∅ := by
  ext p
  rw [mem_violSrc]
  constructor
  · rintro ⟨x, hx, hv, rfl⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have hany : (a :: t).any (·.viol h) = true := List.any_eq_true.2 ⟨r, hr, hv⟩
    rw [ite_eq_left hany, Finset.mem_singleton]
    simp [lab, hom r hr]
  · intro hp
    split_ifs at hp with hany
    · rw [Finset.mem_singleton] at hp
      subst hp
      obtain ⟨r, hr, hv⟩ := List.any_eq_true.1 hany
      exact ⟨lab n r, List.mem_map_of_mem hr, hv, by simp [lab, hom r hr]⟩
    · simp at hp

theorem penRuns_eq_sum : ∀ (Rs : List (List Report)) (n : ℕ),
    (∀ L ∈ Rs, ∀ r ∈ L, ∀ a ∈ L.head?, r.src = a.src) → ∀ h,
    penRuns Rs h = ∑ s ∈ violSrc (labelRuns Rs n) h, s.2.cost
  | [], _, _, h => by simp [penRuns, labelRuns, violSrc]
  | L :: Rs, n, hom, h => by
    rw [labelRuns_cons, violSrc_append, Finset.sum_union]
    · rw [← penRuns_eq_sum Rs (n + 1) (fun L' hL' => hom L' (List.mem_cons_of_mem _ hL')) h]
      have hpen : penRuns (L :: Rs) h =
          (if L.any (·.viol h) then runCost L else 0) + penRuns Rs h := by
        simp only [penRuns, List.filter_cons]
        split_ifs <;> simp
      rw [hpen]
      congr 1
      cases L with
      | nil => simp [violSrc]
      | cons a t =>
        have hom' : ∀ r ∈ a :: t, r.src = a.src :=
          fun r hr => hom (a :: t) (List.mem_cons_self) r hr a (by simp)
        rw [violSrc_run n a t hom' h]
        split_ifs <;> simp [runCost]
    · rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨x, hx, -, rfl⟩ := mem_violSrc.1 hp
      obtain ⟨y, hy, -, hyx⟩ := mem_violSrc.1 hp'
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      have := labelRuns_fst Rs (n + 1) y hy
      rw [hyx] at this
      simp [lab] at this

/-- **The transmission rule is the per-source cost of the run-labelled log**, for every `d`,
every log and every history. -/
theorem transmission_eq_pcost_labelled (d : ℕ) (xs : List Report) :
    transmission d xs = pcost (fun h => d * changes h) (fun p => p.2.cost) (labelled xs) := by
  funext h
  simp only [transmission, pcost, transPen_eq_penRuns, labelled]
  rw [penRuns_eq_sum (runs xs) 0 (runs_homogeneous xs) h]

/-- **Rearrangements preserving the labelled multiset** leave the transmission cost unchanged. -/
theorem transmission_eq_of_labelled_perm (d : ℕ) {xs ys : List Report}
    (hp : (labelled xs).Perm (labelled ys)) : transmission d xs = transmission d ys := by
  rw [transmission_eq_pcost_labelled, transmission_eq_pcost_labelled]
  exact pcost_eq_of_ledger_eq _ _ (ledger_perm _ _ hp)

/-- **Reading order of the labelled reports is invisible**: any order of the labelled log gives
the transmission cost. -/
theorem transmission_eq_pcost_of_perm (d : ℕ) (xs : List Report)
    (l : List (LReport H (ℕ × Src))) (hp : l.Perm (labelled xs)) :
    pcost (fun h => d * changes h) (fun p => p.2.cost) l = transmission d xs := by
  rw [transmission_eq_pcost_labelled]
  exact pcost_eq_of_ledger_eq _ _ (ledger_perm _ _ hp)

lemma runs_CBA : runs [C, B, A] = [[C], [B, A]] := by decide

/-- Example: swapping `A` and `B` inside their run does not change the transmission cost. -/
theorem transmission_CAB_eq_CBA (d : ℕ) : transmission d [C, A, B] = transmission d [C, B, A] := by
  apply transmission_eq_of_labelled_perm
  unfold labelled
  rw [runs_CAB, runs_CBA]
  simp only [labelRuns, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    List.append_nil]
  exact List.Perm.cons _ (List.Perm.swap _ _ _)

end B067.TransmissionLedger
