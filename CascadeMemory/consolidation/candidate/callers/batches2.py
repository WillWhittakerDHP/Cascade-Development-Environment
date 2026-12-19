# Second round: the caller moves made on 0f04f9f1 (the first round's head 2d4cc5b3 merged with PR #463 at
# f53ecb8b) for the candidate foundation at Cascade ac904a06 (cdcd895d + shared walks + common syntax).
# Run by move_callers.py after batches.py's tree has been merged:  move_callers.py CHECKOUT batches2.py
# The recipes are the foundation ledger's (ledger/s2-f-walks.json, outside_consumers).  The syntax change
# (ledger/s2-f-syntax.json) has no research caller: the whole-tree build against ac904a06 failed in these four
# files only.

# ---- batch 1: shared walks ----
# Reduce.UWalk n -> Prep.GEdge.Walk (fun _ => True) n ; constructors gain the gate premise (`trivial`), and a
# `cons` alternative gains one binder before the tail walk.
H = 'Research/HiddenRouteCap.lean'
R = 'Research/RepresentativesAfterRestriction.lean'
X = 'Research/HiddenRouteCapExamples.lean'
C = 'Research/HiddenRouteCapCritique.lean'
rep(H, '    UWalk n es k a z ↔', '    GEdge.Walk (fun _ => True) n es k a z ↔', 1)
rep(H, '    | @cons k a m z e he hs hd _ ih =>', '    | @cons k a m z e he hs hd _ _ ih =>', 1)
rep(H, '    | nil a => exact UWalk.nil a', '    | nil a => exact GEdge.Walk.nil a', 1)
rep(H, '    | cons e he hs hd _ ih => exact UWalk.cons e he hs hd ih',
       '    | cons e he hs hd _ ih => exact GEdge.Walk.cons e he hs hd trivial ih', 1)
rep(R, '(w : UWalk n p.hiN k a z)', '(w : GEdge.Walk (fun _ => True) n p.hiN k a z)', 1)
rep(R, 'a ∈ P ∧ UWalk n (p.hiN.filter (onSlots P)) k a z', 'a ∈ P ∧ GEdge.Walk (fun _ => True) n (p.hiN.filter (onSlots P)) k a z', 1)
rep(R, '⟨ha, UWalk.nil a⟩', '⟨ha, GEdge.Walk.nil a⟩', 1)
rep(R, '  | @cons k a m z e he hs hd tail ih =>', '  | @cons k a m z e he hs hd _ tail ih =>', 1)
rep(R, 'exact ⟨ha, UWalk.cons e (List.mem_filter.mpr ⟨he, edge_on ha hm hs hd⟩) hs hd htail⟩',
       'exact ⟨ha, GEdge.Walk.cons e (List.mem_filter.mpr ⟨he, edge_on ha hm hs hd⟩) hs hd trivial htail⟩', 1)
rep(R, '  | @cons j a m z e he hs hd tail =>', '  | @cons j a m z e he hs hd _ tail =>', 1)
rep(R, 'have w\' : UWalk n es (j + 1) a z :=\n      UWalk.cons e (List.mem_filter.mpr ⟨he, edge_on (inB _ (hS _ ha)) hm hs hd⟩) hs hd wt',
       'have w\' : GEdge.Walk (fun _ => True) n es (j + 1) a z :=\n      GEdge.Walk.cons e (List.mem_filter.mpr ⟨he, edge_on (inB _ (hS _ ha)) hm hs hd⟩) hs hd trivial wt', 1)
# Cascade.Standin.ULinkQ -> Ops.LinkQ (fun _ => True) ; ulinkQ_mono -> Ops.LinkQ.mono
rx(H, r'\bULinkQ ', 'Ops.LinkQ (fun _ => True) ', 17)
rx(R, r'\bULinkQ ', 'Ops.LinkQ (fun _ => True) ', 6)
rx(X, r'\bULinkQ ', 'Ops.LinkQ (fun _ => True) ', 12)
rx(C, r'\bULinkQ ', 'Ops.LinkQ (fun _ => True) ', 6)
rep(H, 'ulinkQ_mono', 'Ops.LinkQ.mono', 2)
# the two research statements named after the deleted spellings take the survivors' names
rep(H, 'uwalk_iff_vwalk', 'walk_iff_vwalk', 3)
rep(H, 'ulinkQ_iff_routeSlots', 'linkQ_iff_routeSlots', 6)

# ---- batch 2: rewrap the lines the longer names pushed past 100 characters ----
rep(H, '    GEdge.Walk (fun _ => True) n es k a z ↔ ∃ vs : List (Fin n), vs.length = k ∧ VWalk n es a vs z := by',
       '    GEdge.Walk (fun _ => True) n es k a z ↔\n      ∃ vs : List (Fin n), vs.length = k ∧ VWalk n es a vs z := by', 1)
rep(H, '    (∃ c ∈ capped p hidden cap, Ops.LinkQ (fun _ => True) n ℓ S T c.2) ↔ leastCap p hidden ℓ S T h ≤ cap := by',
       '    (∃ c ∈ capped p hidden cap, Ops.LinkQ (fun _ => True) n ℓ S T c.2) ↔\n      leastCap p hidden ℓ S T h ≤ cap := by', 1)
rep(H, '      p.loOK = true ∧ ¬ Ops.LinkQ (fun _ => True) n ℓ S T p.known ∧ hiddenCount hidden (forced p) ≤ cap := by',
       '      p.loOK = true ∧ ¬ Ops.LinkQ (fun _ => True) n ℓ S T p.known ∧\n        hiddenCount hidden (forced p) ≤ cap := by', 1)
rep(H, '    (hq : Ops.LinkQ (fun _ => True) n ℓ S T c.2) : Ops.LinkQ (fun _ => True) n ℓ S T (p.hiN.filter (onSlots P)) := by',
       '    (hq : Ops.LinkQ (fun _ => True) n ℓ S T c.2) :\n    Ops.LinkQ (fun _ => True) n ℓ S T (p.hiN.filter (onSlots P)) := by', 1)
rep(X, 'theorem leastCap_eq (h : Ops.LinkQ (fun _ => True) 4 3 [0] [3] p.hiN) : leastCap p hidden 3 [0] [3] h = 2 := by',
       'theorem leastCap_eq (h : Ops.LinkQ (fun _ => True) 4 3 [0] [3] p.hiN) :\n    leastCap p hidden 3 [0] [3] h = 2 := by', 1)
rep(X, 'theorem internal_count_insufficient : ¬ ∃ c ∈ capped p hidden 2, Ops.LinkQ (fun _ => True) 5 3 [0] [3] c.2 :=',
       'theorem internal_count_insufficient :\n    ¬ ∃ c ∈ capped p hidden 2, Ops.LinkQ (fun _ => True) 5 3 [0] [3] c.2 :=', 1)
rep(X, '    ¬ ∃ c ∈ capped p hidden 1, Ops.LinkQ (fun _ => True) 5 2 [0] [3] c.2 ∧ Ops.LinkQ (fun _ => True) 5 2 [0] [4] c.2 := by',
       '    ¬ ∃ c ∈ capped p hidden 1,\n      Ops.LinkQ (fun _ => True) 5 2 [0] [3] c.2 ∧ Ops.LinkQ (fun _ => True) 5 2 [0] [4] c.2 := by', 1)
rep(X, '    ∃ c ∈ capped p hidden 2, Ops.LinkQ (fun _ => True) 5 2 [0] [3] c.2 ∧ Ops.LinkQ (fun _ => True) 5 2 [0] [4] c.2 := by',
       '    ∃ c ∈ capped p hidden 2,\n      Ops.LinkQ (fun _ => True) 5 2 [0] [3] c.2 ∧ Ops.LinkQ (fun _ => True) 5 2 [0] [4] c.2 := by', 1)
rep(X, 'theorem leastCap_eq {ℓ : Nat} (hℓ : 1 ≤ ℓ) (h : Ops.LinkQ (fun _ => True) (ℓ + 1) ℓ [0] [Fin.last ℓ] (p ℓ).hiN) :',
       'theorem leastCap_eq {ℓ : Nat} (hℓ : 1 ≤ ℓ)\n    (h : Ops.LinkQ (fun _ => True) (ℓ + 1) ℓ [0] [Fin.last ℓ] (p ℓ).hiN) :', 1)
rep(C, '    (h : Ops.LinkQ (fun _ => True) n ℓ S T p.hiN) {V : List (Fin n)} (hV : RouteSlots n ℓ S T p.hiN V) :',
       '    (h : Ops.LinkQ (fun _ => True) n ℓ S T p.hiN) {V : List (Fin n)}\n    (hV : RouteSlots n ℓ S T p.hiN V) :', 1)
rep(R, '      exact ⟨ha, GEdge.Walk.cons e (List.mem_filter.mpr ⟨he, edge_on ha hm hs hd⟩) hs hd trivial htail⟩',
       '      exact ⟨ha,\n        GEdge.Walk.cons e (List.mem_filter.mpr ⟨he, edge_on ha hm hs hd⟩) hs hd trivial htail⟩', 1)
rep(R, '      GEdge.Walk.cons e (List.mem_filter.mpr ⟨he, edge_on (inB _ (hS _ ha)) hm hs hd⟩) hs hd trivial wt',
       '      GEdge.Walk.cons e (List.mem_filter.mpr ⟨he, edge_on (inB _ (hS _ ha)) hm hs hd⟩) hs hd\n        trivial wt', 1)
rep(R, '    (∃ c ∈ capped p hidden cap, Ops.LinkQ (fun _ => True) n ℓ S T c.2) ↔ ∃ c ∈ p.Γ, Ops.LinkQ (fun _ => True) n ℓ S T c.2 := by',
       '    (∃ c ∈ capped p hidden cap, Ops.LinkQ (fun _ => True) n ℓ S T c.2) ↔\n      ∃ c ∈ p.Γ, Ops.LinkQ (fun _ => True) n ℓ S T c.2 := by', 1)
rep(R, '    (∃ c ∈ capped p hidden cap, ¬ Ops.LinkQ (fun _ => True) n ℓ S T c.2) ↔ ∃ c ∈ p.Γ, ¬ Ops.LinkQ (fun _ => True) n ℓ S T c.2 := by',
       '    (∃ c ∈ capped p hidden cap, ¬ Ops.LinkQ (fun _ => True) n ℓ S T c.2) ↔\n      ∃ c ∈ p.Γ, ¬ Ops.LinkQ (fun _ => True) n ℓ S T c.2 := by', 1)

# ---- batch 3: CriticB001.Loc is the adopted LocalAmalg (family E-40c420988871a1ac) ----
# `Loc S q 𝓘` was `∀ i ∈ 𝓘, ∀ o, FieldEqQ S q i o`, which `B001.Local.fieldEqQ_class_iff_localAmalg` proves
# equivalent to `LocalAmalg S q 𝓘` at the same arguments, with no condition.  `Loc` is deleted, `Forces` is
# stated on `LocalAmalg`, and the two halves of `forces_iff` read the pointwise form directly.
F = 'CriticB001/Forcing.lean'
rep(F, '''* `Forces ι κ q 𝓘`: for every family (any `M`, any `Γ`, any `PreSurgery` with these readouts),
  field locality for `q`, every inside evidence in `𝓘` and every outside evidence implies `Amalg`.
''', '''* `Forces ι κ q 𝓘`: for every family (any `M`, any `Γ`, any `PreSurgery` with these readouts),
  field locality for `q`, every inside evidence in `𝓘` and every outside evidence implies `Amalg`.
  That hypothesis is stated as the adopted `Cascade.Assembly.LocalAmalg S q 𝓘`, its pointwise form:
  `B001.Local.fieldEqQ_class_iff_localAmalg` proves
  `(∀ i ∈ 𝓘, ∀ o, FieldEqQ S q i o) ↔ LocalAmalg S q 𝓘`.
''', 1)
rep(F, '''def Loc {M : Type} {Γ : Set M} (S : PreSurgery Γ X Y I) (q : X → A)
    (𝓘 : Set (X → Prop)) : Prop :=
  ∀ i ∈ 𝓘, ∀ o : Y → Prop, FieldEqQ S q i o

def Forces (ι : X → I) (κ : Y → I) (q : X → A) (𝓘 : Set (X → Prop)) : Prop :=
  ∀ (M : Type) (Γ : Set M) (S : PreSurgery Γ X Y I), S.ι = ι → S.κ = κ → Loc S q 𝓘 → Amalg S
''', '''/-- Forcing: in every family with these readouts, field locality for `q` over the inside class `𝓘`
and every outside evidence (`LocalAmalg S q 𝓘`) implies amalgamation. -/
def Forces (ι : X → I) (κ : Y → I) (q : X → A) (𝓘 : Set (X → Prop)) : Prop :=
  ∀ (M : Type) (Γ : Set M) (S : PreSurgery Γ X Y I), S.ι = ι → S.κ = κ → LocalAmalg S q 𝓘 → Amalg S
''', 1)
rep(F, '''    · intro i hi o
      rw [fieldEqQ_iff]
      rintro ⟨a₁, b₁⟩ ⟨h1a, h1b⟩ ho ⟨a₂, b₂⟩ ⟨h2a, h2b⟩ hi₂ he
      change o b₁ at ho
      change i a₂ at hi₂
      change ι a₂ = κ b₁ at he
      change ∃ m₃ ∈ necFam ι x y y₂, i m₃.1 ∧ o m₃.2 ∧ q m₃.1 = q a₂
      rcases h1b with ⟨rfl, -⟩ | rfl
      · by_cases hax : a₂ = x
        · subst hax
          obtain ⟨x'', h1, h2, h3, h4⟩ := hni i hi hi₂
          exact ⟨(x'', b₁), ⟨h1, Or.inl ⟨rfl, h4⟩⟩, h3, ho, h2⟩
        · exact ⟨(a₂, b₁), ⟨h2a, Or.inl ⟨rfl, hax⟩⟩, hi₂, ho, rfl⟩
      · exact ⟨(a₂, b₁), ⟨h2a, Or.inr rfl⟩, hi₂, ho, rfl⟩
''', '''    · rintro ⟨a₂, b₂⟩ ⟨h2a, -⟩ ⟨a₁, b₁⟩ ⟨-, h1b⟩ - i hi hi₂
      change i a₂ at hi₂
      change ∃ m₃ ∈ necFam ι x y y₂, m₃.2 = b₁ ∧ i m₃.1 ∧ q m₃.1 = q a₂
      rcases h1b with ⟨rfl, -⟩ | rfl
      · by_cases hax : a₂ = x
        · subst hax
          obtain ⟨x'', h1, h2, h3, h4⟩ := hni i hi hi₂
          exact ⟨(x'', b₁), ⟨h1, Or.inl ⟨rfl, h4⟩⟩, rfl, h3, h2⟩
        · exact ⟨(a₂, b₁), ⟨h2a, Or.inl ⟨rfl, hax⟩⟩, rfl, hi₂, rfl⟩
      · exact ⟨(a₂, b₁), ⟨h2a, Or.inr rfl⟩, rfl, hi₂, rfl⟩
''', 1)
rep(F, '''    obtain ⟨m₃, hm₃, hi₃, ho₃, hq₃⟩ :=
      (fieldEqQ_iff S q i (fun y => y = S.out m')).1 (hL i hi _) m' hm' rfl m hm hix he
''', '''    obtain ⟨m₃, hm₃, ho₃, hi₃, hq₃⟩ := hL m hm m' hm' he i hi hix
''', 1)
