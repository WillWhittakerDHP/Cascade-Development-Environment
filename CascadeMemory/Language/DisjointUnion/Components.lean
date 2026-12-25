import CascadeMemory.Language.DisjointUnion.PositiveExistential

/-!
# Components of the disjoint union

A tuple of positive length holds in the disjoint union iff it lies in one component and holds in that member
(`union_holds_cons_iff`).  So a visible interpretation without empty tuples, whose reachable elements are all linked
through its tuples, maps into the union only through one member (`exists_hom_of_connected`).

For any set of members, the union of the members that remain is, on tuples of positive length, the part of the old union
on their components (`union_inter_holds_cons_iff`).

In a directed family there can be two members whose own union does not decide "somewhere" for the two
(`spread_witnesses`).

For one member, reading each name in its only copy gives a union with the positive existential sentences of that member
(`sat_union_singleton_iff`).  If the members of a nonempty directed family name an element, there may be no reading of
the names in the disjoint union that decides (`no_reading_of_names`).
-/

set_option autoImplicit false

namespace Cascade.Language.DisjointUnion

variable {σ : Signature} {E E' : Type} {Γ : Set (Interp σ E)}

theorem union_holds_cons_iff {r : σ.rel} {p : Γ × E} {ps : List (Γ × E)} :
    (union Γ).holds r (p :: ps) ↔ (∀ q ∈ ps, q.1 = p.1) ∧ p.1.1.holds r (p.2 :: ps.map Prod.snd) := by
  constructor
  · rintro ⟨k, _ | ⟨e, es⟩, h, hk⟩
    · cases h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨by simp, by simpa [Function.comp_def] using hk⟩
  · rintro ⟨h, hk⟩
    refine ⟨p.1, _, ?_, hk⟩
    rw [List.map_cons, List.map_map]
    exact congrArg _ ((List.map_id ps).symm.trans (List.map_congr_left fun q hq => Prod.ext (h q hq) rfl))

theorem union_inter_holds_cons_iff (e : Set (Interp σ E)) {r : σ.rel} {p : ↥(Γ ∩ e) × E} {ps : List (↥(Γ ∩ e) × E)} :
    (union (Γ ∩ e)).holds r (p :: ps) ↔
      (union Γ).holds r ((p :: ps).map fun q => (⟨q.1.1, q.1.2.1⟩, q.2)) := by
  simp only [List.map_cons, union_holds_cons_iff, List.map_map, List.forall_mem_map, Subtype.ext_iff,
    Function.comp_def]

theorem exists_hom_of_connected {K : Interp σ E'} (f : Hom K (union Γ)) (h0 : ∀ r, ¬ K.holds r []) (hv : K.Visible)
    (a : E') (ha : ∀ b, K.Reachable b → Relation.EqvGen (fun b c => ∃ r es, K.holds r es ∧ b ∈ es ∧ c ∈ es) a b) :
    ∃ g : Hom K (f.toFun a).1.1, ∀ b, K.Reachable b → f.toFun b = ((f.toFun a).1, g.toFun b) := by
  have hr {b c} (h : ∃ r es, K.holds r es ∧ b ∈ es ∧ c ∈ es) : (f.toFun b).1 = (f.toFun c).1 := by
    obtain ⟨r, es, h, hb, hc⟩ := h
    obtain ⟨k, es', he, -⟩ := f.holds r es h
    have key {b} (hb : b ∈ es) : (f.toFun b).1 = k := by
      obtain ⟨e, -, h⟩ := List.mem_map.1 (he ▸ List.mem_map_of_mem (f := f.toFun) hb)
      exact h ▸ rfl
    exact (key hb).trans (key hc).symm
  have hk b (hb : K.Reachable b) : (f.toFun b).1 = (f.toFun a).1 := by
    have h := ha b hb
    clear hb ha
    induction h with
    | rel _ _ h => exact (hr h).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih2.trans ih1
  refine ⟨⟨fun b => (f.toFun b).2, fun s b hb => ?_, fun c b hb => ?_, fun r es h => ?_⟩,
    fun b hb => Prod.ext (hk b hb) rfl⟩
  · rw [← hk b (.inl ⟨s, hb⟩)]; exact f.dom s b hb
  · cases f.const c b hb
  · cases es with
    | nil => exact (h0 r h).elim
    | cons b es =>
      have h' := (union_holds_cons_iff.1 (f.holds r _ h)).2
      rw [hk b (hv r _ h b (by simp))] at h'
      simpa [Function.comp_def] using h'

/-- Three unnamed elements; `true` holds of the elements of `P`, `false` of those of `R`. -/
def twoSets (P R : Set (Fin 3)) : Interp sig2 (Fin 3) :=
  ⟨fun _ => Set.univ, fun _ => none, fun (r : Bool) es => ∃ e ∈ cond r P R, es = [e]⟩

theorem spread_witnesses :
    let I := twoSets {0} ∅
    let J := twoSets ∅ {0}
    let Γ : Set (Interp sig2 (Fin 3)) := {I, J, twoSets {1} {2}}
    DisjointUnion.Directed Γ ∧
      (∃ i j : Γ, i.1 = I ∧ (union Γ).holds true [(i, 0)] ∧ (union Γ).holds false [(j, 0)] ∧
        sat (union Γ) (Function.update Assign.empty 1 (some (i, 0))) (.and (.rel true [.var 1]) (someR false))) ∧
      (∀ M ∈ Γ, ¬ (M.holds true [0] ∧ M.holds false [0])) ∧
      ¬ sat I (Function.update Assign.empty 1 (some 0)) (.and (.rel true [.var 1]) (someR false)) ∧
      ¬ UnionDecides ({I, J} : Set (Interp sig2 (Fin 3))) := by
  intro I J Γ
  have hK : ∀ M ∈ Γ, Nonempty (Hom M (twoSets {1} {2})) := by
    rintro _ (rfl | rfl | rfl)
    · exact ⟨fun _ => 1, fun _ _ _ => trivial, nofun, by rintro (_ | _) _ ⟨e, he, rfl⟩ <;> simp_all [twoSets]⟩
    · exact ⟨fun _ => 2, fun _ _ _ => trivial, nofun, by rintro (_ | _) _ ⟨e, he, rfl⟩ <;> simp_all [twoSets]⟩
    · exact ⟨Hom.id _⟩
  let i : Γ := ⟨I, .inl rfl⟩
  let j : Γ := ⟨J, .inr (.inl rfl)⟩
  have hi : (union Γ).holds true [(i, 0)] := union_holds_cons_iff.2 ⟨by simp, 0, by simp, rfl⟩
  have hj : (union Γ).holds false [(j, 0)] := union_holds_cons_iff.2 ⟨by simp, 0, by simp, rfl⟩
  refine ⟨fun φ ψ hφ hψ ⟨M, hM, h⟩ ⟨N, hN, h'⟩ => ⟨_, .inr (.inr rfl), (hK M hM).some.sentence_of_posEx hφ h,
      (hK N hN).some.sentence_of_posEx hψ h'⟩,
    ⟨i, j, rfl, hi, hj, ⟨_, rfl, hi⟩, (j, 0), trivial, _, rfl, hj⟩, ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl) <;> simp [I, J, twoSets]
  · simp [I, someR, sat, Term.evalList, Term.eval, twoSets]
  · intro h
    obtain ⟨M, hM, h1, h2⟩ := directed_of_decides h (someR true) (someR false) trivial trivial
      ⟨I, .inl rfl, 0, trivial, [0], rfl, 0, by simp, rfl⟩ ⟨J, .inr rfl, 0, trivial, [0], rfl, 0, by simp, rfl⟩
    rcases hM with rfl | rfl <;> simp [I, J, someR, sat, Term.evalList, Term.eval, twoSets] at h1 h2

theorem sat_union_singleton_iff (I : Interp σ E) {φ : Formula σ} (hφ : φ.PosEx) :
    sat { union {I} with const := fun c => (I.const c).map fun e => (⟨I, rfl⟩, e) } Assign.empty φ ↔
      sat I Assign.empty φ := by
  refine posEx_sat_iff_of_homEquiv ⟨⟨Prod.snd, ?_, ?_, ?_⟩, ⟨fun e => (⟨I, rfl⟩, e), ?_, ?_, ?_⟩⟩ hφ
  · rintro s ⟨⟨_, rfl⟩, e⟩ h; exact h
  · intro c p h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    exact he
  · rintro r _ ⟨⟨_, rfl⟩, es, rfl, h⟩
    simpa [Function.comp_def] using h
  · exact fun s e h => h
  · intro c e h; simp [h]
  · exact fun r es h => ⟨⟨I, rfl⟩, es, rfl, h⟩

/-- One element, named `0`, with the first `n + 1` of infinitely many properties. -/
def upTo (n : ℕ) : Interp ⟨Unit, ℕ, fun _ => [()]⟩ Unit :=
  ⟨fun _ => Set.univ, fun c => if c = 0 then some () else none, fun j es => j ≤ n ∧ es = [()]⟩

theorem no_reading_of_names :
    let Γ := Set.range upTo
    Γ.Nonempty ∧ DisjointUnion.Directed Γ ∧ ∀ const : ℕ → Option (Γ × Unit),
      ¬ ∀ φ : Formula ⟨Unit, ℕ, fun _ => [()]⟩, φ.PosEx →
        ((∃ I ∈ Γ, sat I Assign.empty φ) ↔ sat { union Γ with const := const } Assign.empty φ) := by
  intro Γ
  have mono {m n} (h : m ≤ n) : Hom (upTo m) (upTo n) :=
    ⟨id, fun _ _ h => h, fun _ _ h => h, fun _ _ hr => by simpa [upTo] using ⟨hr.1.trans h, hr.2⟩⟩
  refine ⟨⟨_, 0, rfl⟩, ?_, fun const h => ?_⟩
  · rintro φ ψ hφ hψ ⟨_, ⟨m, rfl⟩, h1⟩ ⟨_, ⟨n, rfl⟩, h2⟩
    exact ⟨_, ⟨max m n, rfl⟩, (mono (le_max_left ..)).sentence_of_posEx hφ h1,
      (mono (le_max_right ..)).sentence_of_posEx hψ h2⟩
  · have h j : sat { union Γ with const := const } Assign.empty (.rel j [.const 0]) :=
      (h (.rel j [.const 0]) trivial).1 ⟨_, ⟨j, rfl⟩, [()], rfl, le_rfl, rfl⟩
    cases hc : const 0 with
    | none => obtain ⟨_, h, -⟩ := h 0; simp [Term.evalList, Term.eval, hc] at h
    | some p =>
      obtain ⟨⟨_, n, rfl⟩, u⟩ := p
      obtain ⟨_, h, h'⟩ := h (n + 1)
      simp only [Term.evalList, Term.eval, hc, Option.some.injEq] at h
      subst h
      exact absurd (union_holds_cons_iff.1 h').2.1 (by simp)

theorem union_holds_nil_iff {r : σ.rel} : (union Γ).holds r [] ↔ ∃ I ∈ Γ, I.holds r [] := by
  constructor
  · rintro ⟨k, es, h, hk⟩
    obtain rfl : es = [] := List.map_eq_nil_iff.1 h.symm
    exact ⟨k.1, k.2, hk⟩
  · rintro ⟨I, hI, h⟩
    exact ⟨⟨I, hI⟩, [], rfl, h⟩

theorem union_inter_holds_nil_iff {r : σ.rel} :
    (∀ e : Set (Interp σ E), (Γ ∩ e).Nonempty → ((union (Γ ∩ e)).holds r [] ↔ (union Γ).holds r [])) ↔
      ∀ I ∈ Γ, ∀ J ∈ Γ, I.holds r [] → J.holds r [] := by
  simp only [union_holds_nil_iff]
  constructor
  · intro h I hI J hJ hr
    obtain ⟨_, ⟨-, rfl⟩, h'⟩ := (h {J} ⟨J, hJ, rfl⟩).2 ⟨I, hI, hr⟩
    exact h'
  · rintro h e ⟨J, hJ⟩
    exact ⟨fun ⟨I, hI, hr⟩ => ⟨I, hI.1, hr⟩, fun ⟨I, hI, hr⟩ => ⟨J, hJ, h I hI J hJ.1 hr⟩⟩

end Cascade.Language.DisjointUnion
