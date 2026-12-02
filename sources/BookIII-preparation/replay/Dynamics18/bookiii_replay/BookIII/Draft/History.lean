import ASIDyn.Dynamics14.Math.Instants

/-!
# BookIII.History — composition, cuts and same-clock order on actual histories (core Lean only)

Book III first draft.  Elaborated with Lean 4.35.0, no Mathlib, against `BookIII.HistExcerpt` (verbatim excerpt of
the source data type `ASIMath.Inquiry.Hist` with `ops`, `Visits`, `Steps`, `append`, `start_formed`, `le`, and
`Hist.stepList`).

Marks.  **[re-proof]**: the statement is a source theorem; it is proved again here only because its source module
is not importable without Mathlib.  **[N]**: not a declaration of the source.  **[N-gen]**: the source states it
for real time only; here it is stated for any linear order.

| item | mark | source counterpart |
|---|---|---|
| `visits_start` | re-proof | `Hist.visits_start` (Dynamics13 `History`) |
| `step_time_ge` | re-proof (half) | `Hist.stepList_time` (Dynamics14 `Sides`) |
| `pre_of_first_step_at_start` | re-proof | same name (Dynamics14 `Instants`) |
| `append_stepList` | re-proof | same name (Dynamics15 `Schedule`) |
| `visits_append_iff` | N-gen | `Hist.visits_append_iff` (Dynamics16 `HistDuration`, `ℝ` only) |
| `append_done_right`, `append_assoc` | N | — |
| `stepList_chain` | N | — |
| `exists_cut` | N | Prop-level `Run.cut`; `Hist.refine` (one segment, `ℝ`) |
| `exists_cut_before`, `exists_cut_after` | N | — |
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BookIII.History

open ASIMath ASIMath.Dynamics ASIMath.Inquiry

universe u v z

variable {T : Type u} {V : Type v} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

/-! ## Facts of the source, re-proved on the excerpt -/

/-- [re-proof] The start present is visited at the start time. -/
theorem visits_start : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.Visits a x
  | _, _, _, _, .done _ _ _ => ⟨rfl, rfl⟩
  | _, _, _, _, .seg _ hab _ hx _ => Or.inl ⟨tle_refl _, hab, hx.symm⟩
  | _, _, _, _, .evt _ _ _ => Or.inl ⟨rfl, rfl⟩

/-- [re-proof, lower half] The stamp of an occurrence is not before the start. -/
theorem step_time_ge : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V},
    s ∈ h.stepList → a ≤ s.time
  | _, _, _, _, .done _ _ _, _, hs => absurd hs List.not_mem_nil
  | _, _, _, _, .seg _ hab _ _ rest, _, hs => tle_trans hab (step_time_ge rest hs)
  | _, _, _, _, .evt _ _ rest, _, hs => by
    rcases List.mem_cons.1 hs with e | hs'
    · rw [e]
      exact tle_refl _
    · exact step_time_ge rest hs'

/-- [re-proof] If the FIRST occurrence is stamped at the start time, the present before it is the start. -/
theorem pre_of_first_step_at_start : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {st : Step T O V},
    h.stepList[0]? = some st → st.time = a → st.pre = x
  | _, _, _, _, .done _ _ _, _, hst, _ => by cases hst
  | a, _, _, _, .seg (b := b) p hab _ hx rest, st, hst, ht => by
    have hst' : rest.stepList[0]? = some st := hst
    have hbs : b ≤ st.time := step_time_ge rest (List.mem_of_getElem? hst')
    rw [ht] at hbs
    have e : b = a := tle_antisymm hbs hab
    exact (pre_of_first_step_at_start rest hst' (ht.trans e.symm)).trans ((congrArg p e).trans hx)
  | _, _, _, _, .evt _ _ _, st, hst, _ => by
    have e : some _ = some st := hst
    rw [← Option.some.inj e]

/-- [re-proof] Occurrences of a concatenation. -/
theorem append_stepList : ∀ {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z),
    (h₁.append h₂).stepList = h₁.stepList ++ h₂.stepList
  | _, _, _, _, _, _, .done _ _ _, _ => rfl
  | _, _, _, _, _, _, .seg _ _ _ _ rest, h₂ => append_stepList rest h₂
  | _, _, _, _, _, _, .evt _ _ rest, h₂ => congrArg _ (append_stepList rest h₂)

/-! ## Composition: histories between timed formed presents form a category -/

/-- [N-gen] **What a concatenation visits**, over any linear order of instants.  The proof is the source's; it
uses the order only through `visits_start`. -/
theorem visits_append_iff : ∀ {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z) (t : T)
    (v : V), (h₁.append h₂).Visits t v ↔ h₁.Visits t v ∨ h₂.Visits t v
  | _, _, _, _, _, _, .done _ _ _, h₂, t, v => by
    constructor
    · intro hv; exact Or.inr hv
    · rintro (⟨rfl, rfl⟩ | hv)
      · exact visits_start h₂
      · exact hv
  | _, _, _, _, _, _, .seg p hab hp hx rest, h₂, t, v => by
    show (_ ∨ (rest.append h₂).Visits t v) ↔ (_ ∨ rest.Visits t v) ∨ _
    rw [visits_append_iff rest h₂ t v]
    exact or_assoc.symm
  | _, _, _, _, _, _, .evt o hE rest, h₂, t, v => by
    show (_ ∨ (rest.append h₂).Visits t v) ↔ (_ ∨ rest.Visits t v) ∨ _
    rw [visits_append_iff rest h₂ t v]
    exact or_assoc.symm

/-- [N] Left unit: by definition of `append`. -/
theorem append_done_left {a c : T} {x y : V} (hx : D.Φ x) (h : Hist D Ev a c x y) :
    (Hist.done a x hx).append h = h := rfl

/-- [N] Right unit. -/
theorem append_done_right : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (hy : D.Φ y),
    h.append (Hist.done c y hy) = h
  | _, _, _, _, .done _ _ _, _ => rfl
  | _, _, _, _, .seg p hab hp hx rest, hy => congrArg (Hist.seg p hab hp hx) (append_done_right rest hy)
  | _, _, _, _, .evt o hE rest, hy => congrArg (Hist.evt o hE) (append_done_right rest hy)

/-- [N] Associativity, as literal equality of history data. -/
theorem append_assoc : ∀ {a b c d : T} {x y z w : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z)
    (h₃ : Hist D Ev c d z w), (h₁.append h₂).append h₃ = h₁.append (h₂.append h₃)
  | _, _, _, _, _, _, _, _, .done _ _ _, _, _ => rfl
  | _, _, _, _, _, _, _, _, .seg p hab hp hx rest, h₂, h₃ =>
    congrArg (Hist.seg p hab hp hx) (append_assoc rest h₂ h₃)
  | _, _, _, _, _, _, _, _, .evt o hE rest, h₂, h₃ => congrArg (Hist.evt o hE) (append_assoc rest h₂ h₃)

/-! ## Order of occurrences sharing a clock reading -/

/-- [N] **Consecutive occurrences with one stamp share their middle present**: the present after the earlier is
the present before the later.  So at a stamp carrying `m` occurrences the history visits a chain
`v₀ →o₁ v₁ → … →oₘ vₘ` of `m + 1` presents, and the order of the list is the order of that chain. -/
theorem stepList_chain : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) {s s' : Step T O V},
    h.stepList[n]? = some s → h.stepList[n + 1]? = some s' → s.time = s'.time → s.post = s'.pre
  | _, _, _, _, .done _ _ _, _, _, _, hs, _, _ => by cases hs
  | _, _, _, _, .seg _ _ _ _ rest, n, _, _, hs, hs', ht => stepList_chain rest n hs hs' ht
  | a, _, x, _, .evt (z := z) o _ rest, 0, s, s', hs, hs', ht => by
    have e : some (⟨a, o, x, z⟩ : Step T O V) = some s := hs
    have e' := Option.some.inj e
    subst e'
    have hs0 : ((⟨a, o, x, z⟩ : Step T O V) :: rest.stepList)[0 + 1]? = some s' := hs'
    rw [List.getElem?_cons_succ] at hs0
    exact (pre_of_first_step_at_start rest hs0 ht.symm).symm
  | a, _, x, _, .evt (z := z) o _ rest, n + 1, s, s', hs, hs', ht => by
    have hs0 : ((⟨a, o, x, z⟩ : Step T O V) :: rest.stepList)[n + 1]? = some s := hs
    have hs1 : ((⟨a, o, x, z⟩ : Step T O V) :: rest.stepList)[n + 1 + 1]? = some s' := hs'
    rw [List.getElem?_cons_succ] at hs0 hs1
    exact stepList_chain rest n hs0 hs1 ht

/-! ## Cuts -/

/-- [N] **A history can be cut at any instant of its span, as data.**  The two parts share one present `w` at the
cut instant; their concatenation visits exactly what the history visits and has exactly its occurrences.  The
concatenation need not be the same piece list (a segment containing `t` is cut in two).  At an instant that
carries occurrences this construction returns ONE of the admissible cuts; see `exists_cut_before`,
`exists_cut_after` for a named side.  Uses `ILaw.mono` and `Dyn.formed`; no `glue`. -/
theorem exists_cut : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T), a ≤ t → t ≤ c →
    ∃ (w : V) (h₁ : Hist D Ev a t x w) (h₂ : Hist D Ev t c w y),
      (∀ τ v, (h₁.append h₂).Visits τ v ↔ h.Visits τ v) ∧ (h₁.append h₂).stepList = h.stepList
  | _, _, _, _, .done a x hx, t, h1, h2 => by
    have e : t = a := tle_antisymm h2 h1
    subst e
    exact ⟨x, .done t x hx, .done t x hx, fun _ _ => Iff.rfl, rfl⟩
  | a, _, _, _, .seg (b := b) p hab hp hx rest, t, h1, h2 => by
    rcases tle_total t b with htb | hbt
    · refine ⟨p t, .seg p h1 (D.L.mono (tle_refl a) h1 htb hp) hx (.done t (p t) (D.formed hp t h1 htb)),
        .seg p htb (D.L.mono h1 htb (tle_refl b) hp) rfl rest, ?_, rfl⟩
      intro τ v
      show ((a ≤ τ ∧ τ ≤ t ∧ v = p τ) ∨ ((t ≤ τ ∧ τ ≤ b ∧ v = p τ) ∨ rest.Visits τ v)) ↔
        ((a ≤ τ ∧ τ ≤ b ∧ v = p τ) ∨ rest.Visits τ v)
      constructor
      · rintro (⟨g1, g2, e⟩ | ⟨g1, g2, e⟩ | hv)
        · exact Or.inl ⟨g1, tle_trans g2 htb, e⟩
        · exact Or.inl ⟨tle_trans h1 g1, g2, e⟩
        · exact Or.inr hv
      · rintro (⟨g1, g2, e⟩ | hv)
        · rcases tle_total τ t with hτ | hτ
          · exact Or.inl ⟨g1, hτ, e⟩
          · exact Or.inr (Or.inl ⟨hτ, g2, e⟩)
        · exact Or.inr (Or.inr hv)
    · obtain ⟨w, r₁, r₂, hv, hs⟩ := exists_cut rest t hbt h2
      refine ⟨w, .seg p hab hp hx r₁, r₂, ?_, hs⟩
      intro τ v
      show (_ ∨ (r₁.append r₂).Visits τ v) ↔ (_ ∨ rest.Visits τ v)
      rw [hv τ v]
  | _, _, _, _, .evt o hE rest, t, h1, h2 => by
    obtain ⟨w, r₁, r₂, hv, hs⟩ := exists_cut rest t h1 h2
    refine ⟨w, .evt o hE r₁, r₂, ?_, ?_⟩
    · intro τ v
      show (_ ∨ (r₁.append r₂).Visits τ v) ↔ (_ ∨ rest.Visits τ v)
      rw [hv τ v]
    · show (_ :: (r₁.append r₂).stepList) = (_ :: rest.stepList)
      rw [hs]

/-- [N] **Cut at a named joint: immediately before the `n`-th occurrence.**  The decomposition is exact (the
concatenation IS the history), the first part ends at the present before that occurrence and carries the first
`n` occurrences.  Premise `hΦ`: the present before a typed step is formed (needed only to end the first part with
`done` when the cut falls directly on an event piece). -/
theorem exists_cut_before (hΦ : ∀ o x z, Ev o x z → D.Φ x) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) {s : Step T O V}, h.stepList[n]? = some s →
      ∃ (h₁ : Hist D Ev a s.time x s.pre) (h₂ : Hist D Ev s.time c s.pre y),
        h₁.append h₂ = h ∧ h₁.stepList = h.stepList.take n ∧ h₂.stepList = h.stepList.drop n
  | _, _, _, _, .done _ _ _, _, _, hs => by cases hs
  | _, _, _, _, .seg p hab hp hx rest, n, s, hs => by
    obtain ⟨r₁, r₂, e, e1, e2⟩ := exists_cut_before hΦ rest n (s := s) hs
    exact ⟨.seg p hab hp hx r₁, r₂, congrArg (Hist.seg p hab hp hx) e, e1, e2⟩
  | a, _, x, _, .evt (z := z) o hE rest, 0, s, hs => by
    have e : some (⟨a, o, x, z⟩ : Step T O V) = some s := hs
    have e' := Option.some.inj e
    subst e'
    exact ⟨.done a x (hΦ o x z hE), .evt o hE rest, rfl, rfl, rfl⟩
  | a, _, x, _, .evt (z := z) o hE rest, n + 1, s, hs => by
    have hs0 : ((⟨a, o, x, z⟩ : Step T O V) :: rest.stepList)[n + 1]? = some s := hs
    rw [List.getElem?_cons_succ] at hs0
    obtain ⟨r₁, r₂, e, e1, e2⟩ := exists_cut_before hΦ rest n hs0
    refine ⟨.evt o hE r₁, r₂, congrArg (Hist.evt o hE) e, ?_, e2⟩
    show (⟨a, o, x, z⟩ : Step T O V) :: r₁.stepList = ((⟨a, o, x, z⟩ : Step T O V) :: rest.stepList).take (n + 1)
    rw [e1]
    rfl

/-- [N] **Cut at a named joint: immediately after the `n`-th occurrence.**  Premise: the present after a typed
step is formed. -/
theorem exists_cut_after (hΦ : ∀ o x z, Ev o x z → D.Φ z) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) {s : Step T O V}, h.stepList[n]? = some s →
      ∃ (h₁ : Hist D Ev a s.time x s.post) (h₂ : Hist D Ev s.time c s.post y),
        h₁.append h₂ = h ∧ h₁.stepList = h.stepList.take (n + 1) ∧ h₂.stepList = h.stepList.drop (n + 1)
  | _, _, _, _, .done _ _ _, _, _, hs => by cases hs
  | _, _, _, _, .seg p hab hp hx rest, n, s, hs => by
    obtain ⟨r₁, r₂, e, e1, e2⟩ := exists_cut_after hΦ rest n (s := s) hs
    exact ⟨.seg p hab hp hx r₁, r₂, congrArg (Hist.seg p hab hp hx) e, e1, e2⟩
  | a, _, x, _, .evt (z := z) o hE rest, 0, s, hs => by
    have e : some (⟨a, o, x, z⟩ : Step T O V) = some s := hs
    have e' := Option.some.inj e
    subst e'
    exact ⟨.evt o hE (.done a z (hΦ o x z hE)), rest, rfl, rfl, rfl⟩
  | a, _, x, _, .evt (z := z) o hE rest, n + 1, s, hs => by
    have hs0 : ((⟨a, o, x, z⟩ : Step T O V) :: rest.stepList)[n + 1]? = some s := hs
    rw [List.getElem?_cons_succ] at hs0
    obtain ⟨r₁, r₂, e, e1, e2⟩ := exists_cut_after hΦ rest n hs0
    refine ⟨.evt o hE r₁, r₂, congrArg (Hist.evt o hE) e, ?_, e2⟩
    show (⟨a, o, x, z⟩ : Step T O V) :: r₁.stepList =
      ((⟨a, o, x, z⟩ : Step T O V) :: rest.stepList).take (n + 1 + 1)
    rw [e1]
    rfl

/-- [N] The two named cuts at one occurrence differ by exactly that occurrence: the present before and the present
after are joined by the typed step itself, at one instant. -/
theorem sides_joined : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) {s : Step T O V},
    h.stepList[n]? = some s → Ev s.op s.pre s.post
  | _, _, _, _, .done _ _ _, _, _, hs => by cases hs
  | _, _, _, _, .seg _ _ _ _ rest, n, _, hs => sides_joined rest n hs
  | a, _, x, _, .evt (z := z) o hE rest, 0, s, hs => by
    have e : some (⟨a, o, x, z⟩ : Step T O V) = some s := hs
    have e' := Option.some.inj e
    subst e'
    exact hE
  | a, _, x, _, .evt (z := z) o _ rest, n + 1, s, hs => by
    have hs0 : ((⟨a, o, x, z⟩ : Step T O V) :: rest.stepList)[n + 1]? = some s := hs
    rw [List.getElem?_cons_succ] at hs0
    exact sides_joined rest n hs0

end BookIII.History
