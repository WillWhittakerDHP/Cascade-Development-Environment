import Form.OpenGlue.Extremal

/-!
# Form.OpenGlue.Local — answering inside route questions from local extremal pieces

The extremal theorem (`Form.OpenGlue.Extremal`) reads the verdict of an inside route question off
two completions, the top and the bottom.  Here that reading is made **executable and local**: each
extremal completion is split at the interface into an inside piece, kept as it is, and an outside
piece, kept only through its bounded **interface summary** (`Form.summ`), and the two are combined
by one summary search (`Form.sRouteB`).

## Splits and their sealing

A `Split` lists inside holders and interface holders; every other holder is outside.  Nothing is
assumed of it.  Its **sealed side** (`Split.sside`) moves to the interface every inside holder that
is licensed outward — to or from the exterior or an outside holder (`Split.outward`).  The sealed
side is always sealed (`Split.sealed_ext`, `Split.sealed_out`): this is the presentation form of
the enlargement of `Cascade.Excursion.Seal`, decided on the declarations (licensing), not on a
completion.  A sealed cut's side needs no enlargement (`Split.sside_of_cut`).

## The decomposition for every completion

For **every** completion, the connections touching a sealed-inside leaf and the others are
separated pieces along the interface leaves (`Split.separated`), and a route between endpoints with
no outside leaf is a summary route through the inside connections and the interface summary of the
outside connections (`Split.route_local`, from the general `Form.route_iff_half_summary`).  No
condition on containment is used: the referent-level conditions of a cut
(`Form.Pres.Open.Cut`) are needed for recombination, not for this decomposition (`Straddle`).

## The procedure

`Split.askLocal` checks the declarations (well declared, endpoints declared and of settled
existence, no endpoint above an outside holder), runs the **global guard** (`presOK`, `knownOK`), and
then answers from

* the top's inside piece `topIn` (built from the inner holders only) and the interface summary of
  the top's outside piece `topOut` (built from the interface and outside holders and the exterior
  hub only), and
* for resolved presentations, the bottom's inside piece and the interface summary of its outside
  piece.

* `askLocal_eq_ask` — **equal to the global procedure** `Form.Pres.ask` when the endpoints are
  declared, of settled existence and have no outside holder below them (`innerB`);
* `askLocal_eq_ask_of_verdict` — it answers only where `ask` answers, with the same outcome: it
  answers no question that `ask` declines;
* `askLocal_sound` — every verdict it returns is the declarative verdict `Form.Pres.qVerdict` of
  the route question;
* `askLocal_answers` — on its class, for resolved presentations, it never declines.

It declines (never answers) a malformed presentation, an undeclared endpoint, an endpoint of
unsettled existence (`askLocal_unsettled`: the route question presupposes its endpoints, and in a
completion without the endpoint the answer is *inapplicable*, not *no*), an endpoint with an outside
holder below it, and — at run time — a presentation that is not resolved when yes is possible (*no*
then needs alternatives: `Form.Pres.Open.Unresolved`).  *No admissible situation* is an answer,
decided by the global guard, never by the local pieces.

## Reuse of stored outside summaries

`askWith` runs the same procedure with stored outside summaries.  Stored summaries equal as sets
to the current ones give the current answer, with the guard re-run (`askWith_stored`).  The top's
outside summary depends only on the outside scope: two presentations with the same sealed outside
holders and the same licensing among them and the exterior have the same top summary
(`topSumm_agree`, checked by `outsideAgreeB`), whatever their inside declarations and whatever the
exterior hub's name.  The bottom's summary depends on the outside *evidence*, and the guard on
everything: unsafe reuse is exhibited in `Form.OpenGlue.LocalCases`.

## Cost, counted in licence evaluations

The pieces are read off a **sealing table** (`Split.sealT`): every holder once, with its sealed
side.  Building it evaluates, for each holder declared inside, at most `2 + 2·o` licences (to and from
the exterior and each of the `o` holders declared outside, stopping at the first found), and no
licence for the other holders (`Split.sealTC_snd_le`).  With `d` holders declared inside, `i + f`
inner holders (sealed inside or on the interface after sealing) and bound `ℓ`, the counted twins
carry the licences they evaluate:

* the top's inside piece (`Split.topInC`, equal to `topIn`): at most `d·(2 + 2o) + (i + f)²`
  (`Split.topInC_snd_le`), and never more than the global top's `(n + 1)²` for `n` holders, less
  `(o + 1)²` (`Split.topInC_snd_le_top`);
* the top's outside piece (`Split.topOutC`, equal to `topOut`): at most `d·(2 + 2o) + (f + o + 1)²`
  (`Split.topOutC_snd_le`).

The sealing term is linear in `o` for each inside holder: deciding which inside holders are sealed
reads the licences between the inside and the outside, so the inside piece is not independent of
the outside's size.  The outside summary has at most `f² · ℓ` entries (`Form.summ_length_le`) and is
all the inside search reads of the outside.  Not counted: the bottom's pieces (filtered from the
bottom's connections, evaluating the sealed side of each end), the summary searches, and the guard
(`presOK`, `knownOK`) and `resolved`, which are evaluated on the whole presentation as checks per
referent and per known connection, not route searches.  The route's top summary generates the top's
excursion summary of `Form.OpenGlue.Extremal` (`Split.topSumm_exc`).
-/

namespace Form

/-! ## Gluing with one piece summarized -/

/-- Connections as summary entries of length one. -/
def unitE (E : List Edge) : List (Nat × Nat × Nat) := E.map (fun e => (e.1, e.2, 1))

theorem mem_unitE {E : List Edge} {p q w : Nat} : (p, q, w) ∈ unitE E ↔ (p, q) ∈ E ∧ w = 1 := by
  simp only [unitE, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, he, rfl, rfl, rfl⟩; exact ⟨he, rfl⟩
  · rintro ⟨he, rfl⟩; exact ⟨(p, q), he, rfl, rfl, rfl⟩

theorem mem_occs {E : List Edge} {v : Nat} : v ∈ occs E ↔ Occ E v := by
  simp only [occs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Occ]
  constructor
  · rintro ⟨e, he, h | h⟩ <;> exact ⟨e, he, by omega⟩
  · rintro ⟨e, he, h | h⟩ <;> exact ⟨e, he, by omega⟩

theorem HWalk.last {E : List Edge} {I : List Nat} {k a b : Nat} (h : HWalk E I k a b) :
    ∃ m, (m, b) ∈ E := by
  induction h with
  | edge he => exact ⟨_, he⟩
  | step _ _ _ ih => exact ih

/-- A hidden walk keeps its passage when the port set changes only away from its leaves. -/
theorem HWalk.ports {E : List Edge} {I J : List Nat} (hIJ : ∀ m, Occ E m → m ∉ I → m ∉ J)
    {k a b : Nat} (w : HWalk E I k a b) : HWalk E J k a b := by
  induction w with
  | edge he => exact .edge he
  | step he hm _ ih => exact .step he (hIJ _ ⟨_, he, Or.inr rfl⟩ hm) ih

/-- A hidden walk all of whose leaves are ports is one connection. -/
theorem HWalk.single {E : List Edge} {I : List Nat} (hI : ∀ m, Occ E m → m ∈ I) {k a b : Nat}
    (w : HWalk E I k a b) : k = 1 ∧ (a, b) ∈ E := by
  cases w with
  | edge he => exact ⟨rfl, he⟩
  | step he hm _ => exact absurd (hI _ ⟨_, he, Or.inr rfl⟩) hm

/-- Hidden walks are carried along a map of connections that keeps non-ports off the ports. -/
theorem HWalk.map {E E' : List Edge} {I I' : List Nat} (f : Nat → Nat)
    (hE : ∀ a c, (a, c) ∈ E → (f a, f c) ∈ E') (hI : ∀ m, Occ E m → m ∉ I → f m ∉ I')
    {k a b : Nat} (w : HWalk E I k a b) : HWalk E' I' k (f a) (f b) := by
  induction w with
  | edge he => exact .edge (hE _ _ he)
  | step he hm _ ih => exact .step (hE _ _ he) (hI _ ⟨_, he, Or.inr rfl⟩ hm) ih

/-- Summary entries are carried along a map fixing the ports. -/
theorem summ_map {E E' : List Edge} {I I' : List Nat} (f : Nat → Nat)
    (hE : ∀ a c, (a, c) ∈ E → (f a, f c) ∈ E') (hI : ∀ m, Occ E m → m ∉ I → f m ∉ I')
    (hfix : ∀ p ∈ I, f p = p ∧ p ∈ I') {ℓ : Nat} {x : Nat × Nat × Nat} (hx : x ∈ summ E I ℓ) :
    x ∈ summ E' I' ℓ := by
  obtain ⟨p, q, w⟩ := x
  obtain ⟨hp, hq, h1, h2, hw⟩ := mem_summ.1 hx
  have := hw.map f hE hI
  rw [(hfix p hp).1, (hfix q hq).1] at this
  exact mem_summ.2 ⟨(hfix p hp).2, (hfix q hq).2, h1, h2, this⟩

/-- Summaries depend on their connections and ports only through membership. -/
theorem mem_summ_congr {E E' : List Edge} {I I' : List Nat} (hE : ∀ e, e ∈ E ↔ e ∈ E')
    (hI : ∀ v, v ∈ I ↔ v ∈ I') (ℓ : Nat) (x : Nat × Nat × Nat) :
    x ∈ summ E I ℓ ↔ x ∈ summ E' I' ℓ :=
  ⟨fun h => summ_map id (fun _ _ h => (hE _).1 h) (fun m _ hm h => hm ((hI m).2 h))
      (fun p hp => ⟨rfl, (hI p).1 hp⟩) h,
   fun h => summ_map id (fun _ _ h => (hE _).2 h) (fun m _ hm h => hm ((hI m).1 h))
      (fun p hp => ⟨rfl, (hI p).2 hp⟩) h⟩

theorem SRoute.congr {L L' : List (Nat × Nat × Nat)} (h : ∀ x, x ∈ L ↔ x ∈ L') {S T : List Nat}
    {ℓ : Nat} : SRoute L S T ℓ ↔ SRoute L' S T ℓ :=
  ⟨SRoute.mono (fun x hx => (h x).1 hx), SRoute.mono (fun x hx => (h x).2 hx)⟩

theorem SRoute.bound_zero {L : List (Nat × Nat × Nat)} {S T : List Nat} : ¬ SRoute L S T 0 := by
  rintro ⟨_, _, _, _, k, h1, h2, _⟩; omega

/-- **Exact gluing with one piece summarized.**  For pieces separated along `J`, and endpoints that
meet the second piece only on `J`, a bounded route over the union is a summary route through the
first piece's connections (as entries of length one) and the second piece's interface summary over
`J`.  The endpoints need not be ports. -/
theorem route_iff_half_summary {E₁ E₂ : List Edge} {J S T : List Nat} {ℓ : Nat}
    (hsep : Separated E₁ E₂ J) (hS : ∀ s ∈ S, Occ E₂ s → s ∈ J)
    (hT : ∀ t ∈ T, Occ E₂ t → t ∈ J) :
    RouteP (E₁ ++ E₂) (· ∈ S) (· ∈ T) ℓ ↔ SRoute (unitE E₁ ++ summ E₂ J ℓ) S T ℓ := by
  have hmem : ∀ v, v ∈ J ++ occs E₁ ++ S ++ T ↔ v ∈ J ∨ Occ E₁ v ∨ v ∈ S ∨ v ∈ T := by
    intro v; simp only [List.mem_append, mem_occs]; tauto
  have hJI : ∀ v ∈ J, v ∈ J ++ occs E₁ ++ S ++ T := fun v h => (hmem v).2 (Or.inl h)
  have hsepI : Separated E₁ E₂ (J ++ occs E₁ ++ S ++ T) := fun v h1 h2 => hJI v (hsep v h1 h2)
  rw [glue_exact hsepI (fun s hs => (hmem s).2 (Or.inr (Or.inr (Or.inl hs))))
    (fun t ht => (hmem t).2 (Or.inr (Or.inr (Or.inr ht))))]
  have hocc : ∀ v, Occ E₂ v → v ∈ J ++ occs E₁ ++ S ++ T → v ∈ J := by
    intro v h2 hv
    rcases (hmem v).1 hv with hv | hv | hv | hv
    · exact hv
    · exact hsep v hv h2
    · exact hS v hv h2
    · exact hT v hv h2
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ⟨fun h => absurd h SRoute.bound_zero, fun h => absurd h SRoute.bound_zero⟩
  constructor
  · apply SRoute.mono
    rintro ⟨p, q, w⟩ hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨-, -, -, -, hw⟩ := mem_summ.1 h
      obtain ⟨rfl, he⟩ := hw.single (fun m hm => (hmem m).2 (Or.inr (Or.inl hm)))
      exact List.mem_append_left _ (mem_unitE.2 ⟨he, rfl⟩)
    · obtain ⟨hp, hq, h1, h2, hw⟩ := mem_summ.1 h
      obtain ⟨m, hm⟩ := hw.first
      obtain ⟨m', hm'⟩ := hw.last
      refine List.mem_append_right _ (mem_summ.2 ⟨hocc p ⟨_, hm, Or.inl rfl⟩ hp,
        hocc q ⟨_, hm', Or.inr rfl⟩ hq, h1, h2, hw.ports (fun v _ hv hvJ => hv (hJI v hvJ))⟩)
  · apply SRoute.mono
    rintro ⟨p, q, w⟩ hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨he, rfl⟩ := mem_unitE.1 h
      exact List.mem_append_left _ (mem_summ.2 ⟨(hmem p).2 (Or.inr (Or.inl ⟨_, he, Or.inl rfl⟩)),
        (hmem q).2 (Or.inr (Or.inl ⟨_, he, Or.inr rfl⟩)), le_refl 1, hℓ, .edge he⟩)
    · obtain ⟨hp, hq, h1, h2, hw⟩ := mem_summ.1 h
      exact List.mem_append_right _ (mem_summ.2 ⟨hJI p hp, hJI q hq, h1, h2,
        hw.ports (fun v h2v hv hvI => hv (hocc v h2v hvI))⟩)

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.succ_mul]; omega

/-- `l.map`, for a function returning a value with a count, adding up the counts. -/
def mapCount {α β : Type} (f : α → β × Nat) : List α → List β × Nat
  | [] => ([], 0)
  | x :: xs => let r := f x; let r' := mapCount f xs; (r.1 :: r'.1, r.2 + r'.2)

theorem mapCount_fst {α β : Type} (f : α → β × Nat) :
    ∀ l : List α, (mapCount f l).1 = l.map (fun x => (f x).1)
  | [] => rfl
  | x :: xs => by simp only [mapCount, List.map_cons, mapCount_fst f xs]

/-- The counts add up over the elements passing `p`, when the others count nothing. -/
theorem mapCount_snd_le {α β : Type} (f : α → β × Nat) (p : α → Bool) (B : Nat) :
    ∀ l : List α, (∀ x ∈ l, p x = true → (f x).2 ≤ B) → (∀ x ∈ l, p x = false → (f x).2 = 0) →
      (mapCount f l).2 ≤ (l.filter p).length * B
  | [], _, _ => by simp [mapCount]
  | x :: xs, h1, h0 => by
    have ih := mapCount_snd_le f p B xs (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (fun y hy => h0 y (List.mem_cons_of_mem _ hy))
    simp only [mapCount, List.filter_cons]
    cases hp : p x
    · have := h0 x (List.mem_cons_self ..) hp; simp only [Bool.false_eq_true, ite_false]; omega
    · have := h1 x (List.mem_cons_self ..) hp
      simp only [ite_true, List.length_cons, Nat.succ_mul]; omega

/-- **The size of a summary**: at most `|I|² · ℓ` entries. -/
theorem summ_length_le (E : List Edge) (I : List Nat) (ℓ : Nat) :
    (summ E I ℓ).length ≤ I.length * (ℓ * I.length) := by
  unfold summ
  refine length_flatMap_le _ _ _ (fun p _ => ?_)
  refine (length_flatMap_le _ _ I.length (fun k hk => ?_)).trans (by simp)
  rw [List.length_map]
  have hnd : ((hlTab E I p ℓ).getD k []).Nodup := by
    rw [hlTab_getD E I p ℓ k (by simp at hk; omega)]
    cases k with
    | zero => exact List.nodup_dedup _
    | succ k => exact List.nodup_dedup _
  exact (List.subperm_of_subset (hnd.filter _) (fun x hx => by
    simpa using (List.mem_filter.1 hx).2)).length_le

end Form

namespace Form.Pres.Open

/-- **A split of the holders**: listed inside holders and interface holders; every other holder is
outside.  Nothing is assumed of a split. -/
structure Split where
  ins : List Nat
  face : List Nat
  deriving Repr, DecidableEq, Inhabited

namespace Split
variable (σ : Split) (R : Pres)

/-- The declared side of a holder. -/
def side (h : Nat) : Side := if h ∈ σ.ins then .ins else if h ∈ σ.face then .face else .out

/-- A holder is **licensed outward**: to or from the exterior, or to or from an outside holder. -/
def outward (h : Nat) : Bool :=
  R.lic (some h) none || R.lic none (some h) ||
    R.holders.any (fun h' => decide (σ.side h' = .out) && (R.lic (some h) (some h') || R.lic (some h') (some h)))

/-- **The sealed side**: inside holders licensed outward move to the interface. -/
def sside (h : Nat) : Side := if σ.side h = .ins ∧ σ.outward R h = true then .face else σ.side h

theorem sside_out_iff (h : Nat) : σ.sside R h = .out ↔ σ.side h = .out := by
  unfold sside
  by_cases hc : σ.side h = .ins ∧ σ.outward R h = true
  · rw [(ite_eq_left hc), hc.1]; decide
  · rw [(ite_eq_right hc)]

theorem sside_ins (h : Nat) (hs : σ.sside R h = .ins) : σ.side h = .ins ∧ σ.outward R h = false := by
  unfold sside at hs
  by_cases hc : σ.side h = .ins ∧ σ.outward R h = true
  · rw [(ite_eq_left hc)] at hs; cases hs
  · rw [(ite_eq_right hc)] at hs
    exact ⟨hs, by cases ho : σ.outward R h; rfl; exact absurd ⟨hs, ho⟩ hc⟩

theorem sside_ne_out {h : Nat} (hs : σ.side h ≠ .out) : σ.sside R h ≠ .out :=
  fun h' => hs ((σ.sside_out_iff R h).1 h')

/-- **The sealed side is sealed** (exterior). -/
theorem sealed_ext {h : Nat} (hs : σ.sside R h = .ins) :
    R.lic (some h) none = false ∧ R.lic none (some h) = false := by
  have := (σ.sside_ins R h hs).2
  simp only [outward, Bool.or_eq_false_iff] at this
  exact ⟨this.1.1, this.1.2⟩

/-- **The sealed side is sealed** (outside holders). -/
theorem sealed_out {h h' : Nat} (hs : σ.sside R h = .ins) (hh' : h' ∈ R.holders)
    (hs' : σ.sside R h' = .out) : R.lic (some h) (some h') = false ∧ R.lic (some h') (some h) = false := by
  have := (σ.sside_ins R h hs).2
  simp only [outward, Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, not_and, not_or] at this
  have h2 := this.2 h' hh' ((σ.sside_out_iff R h').1 hs')
  exact ⟨by simpa using h2.1, by simpa using h2.2⟩

/-- The sealed side of a sealed cut's own side is that side: nothing moves. -/
theorem sside_of_cut (C : Cut R) (hσ : ∀ h ∈ R.holders, σ.side h = C.side h) {h : Nat}
    (hh : h ∈ R.holders) : σ.sside R h = σ.side h := by
  unfold sside
  rw [ite_eq_right]
  rintro ⟨hs, ho⟩
  rw [hσ h hh] at hs
  obtain ⟨e1, e2⟩ := C.sealed_ext h hh hs
  simp only [outward, e1, e2, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at ho
  obtain ⟨h', hh', hs', hl⟩ := ho
  rw [hσ h' hh'] at hs'
  obtain ⟨e3, e4⟩ := C.sealed_out h hh hs h' hh' hs'
  rcases hl with hl | hl
  · rw [e3] at hl; cases hl
  · rw [e4] at hl; cases hl

/-! ## The decomposition, for every completion -/

/-- The sealed side of a leaf of a complete structure; exterior leaves are outside. -/
def lside (G : Comp) (a : Nat) : Side :=
  match G.owner a with
  | some o => σ.sside R o
  | none => .out

theorem lside_some {G : Comp} {a o : Nat} (h : G.owner a = some o) : σ.lside R G a = σ.sside R o := by
  simp [lside, h]

theorem lside_none {G : Comp} {a : Nat} (h : G.owner a = none) : σ.lside R G a = .out := by
  simp [lside, h]

theorem owner_of_lside_ins {G : Comp} {a : Nat} (h : σ.lside R G a = .ins) :
    ∃ o, G.owner a = some o ∧ σ.sside R o = .ins := by
  cases ho : G.owner a with
  | none => rw [σ.lside_none R ho] at h; cases h
  | some o => exact ⟨o, rfl, by rw [← σ.lside_some R ho]; exact h⟩

/-- **The sealing lemma for splits**: in a completion, a connection touching a sealed-inside leaf
never touches an outside or exterior leaf. -/
theorem sealed_edge {G : Comp} (hG : R.Completes G) {e : Edge} (he : e ∈ G.E) :
    (σ.lside R G e.1 = .ins → σ.lside R G e.2 ≠ .out) ∧
      (σ.lside R G e.2 = .ins → σ.lside R G e.1 ≠ .out) := by
  have hl := hG.lic e he
  have hle := hG.edges e he
  constructor
  · intro h1 h2
    obtain ⟨o, ho, hs⟩ := σ.owner_of_lside_ins R h1
    rw [ho] at hl
    cases ho' : G.owner e.2 with
    | none => rw [ho', (σ.sealed_ext R hs).1] at hl; cases hl
    | some o' =>
      rw [σ.lside_some R ho'] at h2
      rw [ho', (σ.sealed_out R hs (R.mem_holders.2 (hG.own _ hle.2 o' ho').1) h2).1] at hl; cases hl
  · intro h1 h2
    obtain ⟨o, ho, hs⟩ := σ.owner_of_lside_ins R h1
    rw [ho] at hl
    cases ho' : G.owner e.1 with
    | none => rw [ho', (σ.sealed_ext R hs).2] at hl; cases hl
    | some o' =>
      rw [σ.lside_some R ho'] at h2
      rw [ho', (σ.sealed_out R hs (R.mem_holders.2 (hG.own _ hle.1 o' ho').1) h2).2] at hl; cases hl

/-- A connection touches a sealed-inside leaf. -/
def touches (G : Comp) (e : Edge) : Bool :=
  decide (σ.lside R G e.1 = .ins) || decide (σ.lside R G e.2 = .ins)

/-- The inside piece of a complete structure. -/
def inE (G : Comp) : List Edge := G.E.filter (σ.touches R G)
/-- The outside piece of a complete structure. -/
def outE (G : Comp) : List Edge := G.E.filter (fun e => !σ.touches R G e)
/-- The interface leaves of a complete structure. -/
def faceL (G : Comp) : List Nat := (G.leaves.filter (fun a => decide (σ.lside R G a = .face))).dedup

theorem mem_inE {G : Comp} {e : Edge} :
    e ∈ σ.inE R G ↔ e ∈ G.E ∧ (σ.lside R G e.1 = .ins ∨ σ.lside R G e.2 = .ins) := by
  simp [inE, touches]

theorem mem_outE {G : Comp} {e : Edge} :
    e ∈ σ.outE R G ↔ e ∈ G.E ∧ σ.lside R G e.1 ≠ .ins ∧ σ.lside R G e.2 ≠ .ins := by
  simp [outE, touches]

theorem mem_faceL {G : Comp} {a : Nat} : a ∈ σ.faceL R G ↔ a ∈ G.leaves ∧ σ.lside R G a = .face := by
  simp [faceL, List.mem_dedup]

/-- **The pieces of a completion are separated along its interface leaves.** -/
theorem separated {G : Comp} (hG : R.Completes G) :
    Separated (σ.inE R G) (σ.outE R G) (σ.faceL R G) := by
  rintro v ⟨e, he, hv⟩ ⟨f, hf, hv'⟩
  obtain ⟨heG, hin⟩ := (σ.mem_inE R).1 he
  obtain ⟨hfG, hn1, hn2⟩ := (σ.mem_outE R).1 hf
  have hvn : σ.lside R G v ≠ .ins := by rcases hv' with rfl | rfl; exact hn1; exact hn2
  have hs := σ.sealed_edge R hG heG
  have hvo : σ.lside R G v ≠ .out := by
    rcases hv with rfl | rfl
    · rcases hin with h | h
      · exact absurd h hvn
      · exact hs.2 h
    · rcases hin with h | h
      · exact hs.1 h
      · exact absurd h hvn
  have hvl : v ∈ G.leaves := by
    rcases hv with rfl | rfl
    · exact (hG.edges _ heG).1
    · exact (hG.edges _ heG).2
  refine (σ.mem_faceL R).2 ⟨hvl, ?_⟩
  cases h : σ.lside R G v with
  | ins => exact absurd h hvn
  | out => exact absurd h hvo
  | face => rfl

/-- **The decomposition for every completion**: a route between endpoints with no outside leaf is a
summary route through the inside piece and the interface summary of the outside piece. -/
theorem route_local {G : Comp} (hG : R.Completes G) {S' T' : List Nat}
    (hS : ∀ a ∈ S', a ∈ G.leaves → σ.lside R G a ≠ .out)
    (hT : ∀ a ∈ T', a ∈ G.leaves → σ.lside R G a ≠ .out) (ℓ : Nat) :
    RouteP G.E (· ∈ S') (· ∈ T') ℓ ↔
      SRoute (unitE (σ.inE R G) ++ summ (σ.outE R G) (σ.faceL R G) ℓ) S' T' ℓ := by
  have hsplit : ∀ e, e ∈ G.E ↔ e ∈ σ.inE R G ++ σ.outE R G := by
    intro e
    rw [List.mem_append, σ.mem_inE R, σ.mem_outE R]
    constructor
    · intro he
      by_cases h : σ.lside R G e.1 = .ins ∨ σ.lside R G e.2 = .ins
      · exact Or.inl ⟨he, h⟩
      · rw [not_or] at h; exact Or.inr ⟨he, h.1, h.2⟩
    · rintro (⟨he, -⟩ | ⟨he, -⟩) <;> exact he
  have hr : RouteP G.E (· ∈ S') (· ∈ T') ℓ ↔ RouteP (σ.inE R G ++ σ.outE R G) (· ∈ S') (· ∈ T') ℓ :=
    ⟨RouteP.map id (fun e he => (hsplit e).1 he) (fun _ h => h) (fun _ h => h),
     RouteP.map id (fun e he => (hsplit e).2 he) (fun _ h => h) (fun _ h => h)⟩
  rw [hr]
  have face_of : ∀ a, (a ∈ G.leaves → σ.lside R G a ≠ .out) → Occ (σ.outE R G) a →
      a ∈ σ.faceL R G := by
    rintro a ha ⟨f, hf, hv⟩
    obtain ⟨hfG, hn1, hn2⟩ := (σ.mem_outE R).1 hf
    have hl : a ∈ G.leaves := by
      rcases hv with rfl | rfl
      · exact (hG.edges _ hfG).1
      · exact (hG.edges _ hfG).2
    have hn : σ.lside R G a ≠ .ins := by rcases hv with rfl | rfl; exact hn1; exact hn2
    refine (σ.mem_faceL R).2 ⟨hl, ?_⟩
    cases h : σ.lside R G a with
    | ins => exact absurd h hn
    | out => exact absurd h (ha hl)
    | face => rfl
  exact route_iff_half_summary (σ.separated R hG) (fun s hs => face_of s (hS s hs))
    (fun t ht => face_of t (hT t ht))

/-! ## The sealing table and the local extremal pieces

The sealed side of a holder declared inside is decided by licences: it moves to the interface iff
it is licensed to or from the exterior or a holder declared outside.  The **sealing table** lists
every holder once with its sealed side, evaluating these licences once per declared-inside holder;
the pieces are read off the table.  The counted twins carry the number of licences they evaluate;
the searches stop at the first licence found (`Cascade.TreeFamily.anyCount`) and a pair without a
sealed-inside end evaluates none (`Cascade.TreeFamily.filterCount`). -/

open Cascade.TreeFamily (anyCount filterCount anyCount_fst anyCount_snd_le filterCount_fst
  filterCount_snd_le)

/-- The holders declared inside, each once. -/
def insH : List Nat := R.holders.dedup.filter (fun h => decide (σ.side h = .ins))

/-- The holders declared outside, each once. -/
def outH : List Nat := R.holders.dedup.filter (fun h => decide (σ.side h = .out))

/-- The licences that decide whether `h` is licensed outward, given the holders `outs` declared
outside: to and from the exterior, then to and from each of `outs`. -/
def sealQ (outs : List Nat) (h : Nat) : List (Option Nat × Option Nat) :=
  (some h, none) :: (none, some h) :: outs.flatMap (fun h' => [(some h, some h'), (some h', some h)])

theorem sealQ_length (outs : List Nat) (h : Nat) : (sealQ outs h).length = 2 + 2 * outs.length := by
  simp only [sealQ, List.length_cons, List.length_flatMap, List.length_nil]
  induction outs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- **Licensed outward is a search through `sealQ`.** -/
theorem outward_eq (h : Nat) :
    σ.outward R h = (sealQ (σ.outH R) h).any (fun q => R.lic q.1 q.2) := by
  rw [Bool.eq_iff_iff]
  simp only [outward, sealQ, outH, List.any_cons, Bool.or_eq_true, List.any_eq_true, List.mem_flatMap,
    List.mem_filter, List.mem_dedup, decide_eq_true_eq, Bool.and_eq_true, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ((h1 | h2) | ⟨h', hh', hs', hl⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases hl with hl | hl
      · exact Or.inr (Or.inr ⟨_, ⟨h', ⟨hh', hs'⟩, Or.inl rfl⟩, hl⟩)
      · exact Or.inr (Or.inr ⟨_, ⟨h', ⟨hh', hs'⟩, Or.inr rfl⟩, hl⟩)
  · rintro (h1 | h2 | ⟨q, ⟨h', ⟨hh', hs'⟩, rfl | rfl⟩, hl⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨h', hh', hs', Or.inl hl⟩
    · exact Or.inr ⟨h', hh', hs', Or.inr hl⟩

/-- **The sealed side of one holder, counted**: no licence for a holder declared on the interface or
outside; for a holder declared inside, the outward search through `sealQ outs`. -/
def ssideC (outs : List Nat) (h : Nat) : Side × Nat :=
  match σ.side h with
  | .ins =>
    let r := anyCount (fun q : Option Nat × Option Nat => R.lic q.1 q.2) (sealQ outs h)
    (if r.1 then .face else .ins, r.2)
  | .face => (.face, 0)
  | .out => (.out, 0)

theorem ssideC_fst (h : Nat) : (σ.ssideC R (σ.outH R) h).1 = σ.sside R h := by
  unfold ssideC sside
  rw [σ.outward_eq R h]
  cases hs : σ.side h with
  | ins =>
    simp only [anyCount_fst]
    cases (sealQ (σ.outH R) h).any (fun q => R.lic q.1 q.2) <;> simp
  | face => simp
  | out => simp

theorem ssideC_snd_le (outs : List Nat) (h : Nat) :
    (σ.ssideC R outs h).2 ≤ if σ.side h = .ins then 2 + 2 * outs.length else 0 := by
  unfold ssideC
  cases hs : σ.side h with
  | ins => simp only [ite_true]; rw [← sealQ_length outs h]; exact anyCount_snd_le _ _
  | face => simp
  | out => simp

/-- **The sealing table, counted**: every holder once with its sealed side, and the number of
licences evaluated. -/
def sealTC : List (Nat × Side) × Nat :=
  let outs := σ.outH R
  mapCount (fun h => let r := σ.ssideC R outs h; ((h, r.1), r.2)) R.holders.dedup

/-- **The sealing table.** -/
def sealT : List (Nat × Side) := (σ.sealTC R).1

theorem sealT_eq : σ.sealT R = R.holders.dedup.map (fun h => (h, σ.sside R h)) := by
  simp only [sealT, sealTC, mapCount_fst, σ.ssideC_fst R]

/-- **The cost of the sealing table**: at most `2 + 2·o` licences per holder declared inside, with
`o` holders declared outside; none for the other holders. -/
theorem sealTC_snd_le :
    (σ.sealTC R).2 ≤ (σ.insH R).length * (2 + 2 * (σ.outH R).length) := by
  unfold sealTC insH
  refine mapCount_snd_le _ _ _ _ (fun x _ hx => ?_) (fun x _ hx => ?_)
  · have := σ.ssideC_snd_le R (σ.outH R) x
    simp only [decide_eq_true_eq] at hx
    simpa [hx] using this
  · have := σ.ssideC_snd_le R (σ.outH R) x
    simp only [decide_eq_false_iff_not] at hx
    simpa [hx] using this

theorem mem_sealT {h : Nat} {s : Side} : (h, s) ∈ σ.sealT R ↔ h ∈ R.holders ∧ s = σ.sside R h := by
  rw [σ.sealT_eq R]
  simp only [List.mem_map, List.mem_dedup, Prod.mk.injEq]
  constructor
  · rintro ⟨h', hh', rfl, rfl⟩; exact ⟨hh', rfl⟩
  · rintro ⟨hh, rfl⟩; exact ⟨h, hh, rfl, rfl⟩

/-- The inner entries of a sealing table: sealed inside or on the interface. -/
def innerOf (t : List (Nat × Side)) : List (Nat × Side) := t.filter (fun p => decide (p.2 ≠ .out))
/-- The outer leaves of a sealing table: interface or outside holders, and the exterior hub. -/
def outerOf (t : List (Nat × Side)) : List Nat :=
  (t.filter (fun p => decide (p.2 ≠ .ins))).map Prod.fst ++ [R.hub]
/-- The interface holders of a sealing table. -/
def faceOf (t : List (Nat × Side)) : List Nat := (t.filter (fun p => decide (p.2 = .face))).map Prod.fst

/-- Holders on the inner side (sealed inside or interface). -/
def innerH : List Nat := (innerOf (σ.sealT R)).map Prod.fst
/-- Holders on the outer side (interface or outside), and the exterior hub. -/
def outerL : List Nat := outerOf R (σ.sealT R)
/-- Interface holders (after sealing). -/
def faceH : List Nat := faceOf (σ.sealT R)

theorem innerH_eq : σ.innerH R = R.holders.dedup.filter (fun h => decide (σ.sside R h ≠ .out)) := by
  simp only [innerH, innerOf, σ.sealT_eq R, List.filter_map, List.map_map]
  rw [show (Prod.fst ∘ fun h => (h, σ.sside R h)) = id from rfl, List.map_id]
  rfl

theorem innerH_iff {a : Nat} : a ∈ σ.innerH R ↔ a ∈ R.holders ∧ σ.sside R a ≠ .out := by
  simp [innerH_eq, List.mem_filter, List.mem_dedup]

theorem outerL_iff {a : Nat} : a ∈ σ.outerL R ↔ (a ∈ R.holders ∧ σ.sside R a ≠ .ins) ∨ a = R.hub := by
  simp only [outerL, outerOf, List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton,
    decide_eq_true_eq]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨⟨h, s⟩, ⟨hm, hs⟩, rfl⟩
    obtain ⟨hh, rfl⟩ := (σ.mem_sealT R).1 hm
    exact ⟨hh, hs⟩
  · rintro ⟨hh, hs⟩
    exact ⟨(a, σ.sside R a), ⟨(σ.mem_sealT R).2 ⟨hh, rfl⟩, hs⟩, rfl⟩

theorem faceH_iff {a : Nat} : a ∈ σ.faceH R ↔ a ∈ R.holders ∧ σ.sside R a = .face := by
  simp only [faceH, faceOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, s⟩, ⟨hm, hs⟩, rfl⟩
    obtain ⟨hh, rfl⟩ := (σ.mem_sealT R).1 hm
    exact ⟨hh, hs⟩
  · rintro ⟨hh, hs⟩
    exact ⟨(a, σ.sside R a), ⟨(σ.mem_sealT R).2 ⟨hh, rfl⟩, hs⟩, rfl⟩

/-- **The top's inside piece from a sealing table, counted**: the ordered pairs of inner holders
with a sealed-inside end that are licensed; one licence evaluated per such pair. -/
def topInOf (t : List (Nat × Side)) : List Edge × Nat :=
  let inner := innerOf t
  let r := filterCount (fun e : (Nat × Side) × (Nat × Side) =>
      if e.1.2 = .ins ∨ e.2.2 = .ins then (R.lic (some e.1.1) (some e.2.1), 1) else (false, 0))
    (inner.flatMap (fun a => inner.map (fun c => (a, c))))
  (r.1.map (fun e => (e.1.1, e.2.1)), r.2)

/-- **The top's inside piece, counted**: the sealing table and the pairs, with the licences both
evaluate. -/
def topInC : List Edge × Nat :=
  let t := σ.sealTC R
  let p := topInOf R t.1
  (p.1, t.2 + p.2)

/-- **The top's inside piece, from the inner holders only.** -/
def topIn : List Edge := (σ.topInC R).1

/-- **The top's outside piece from a sealing table**: every licensed ordered pair of outer leaves. -/
def topOutOf (t : List (Nat × Side)) : List Edge :=
  let L := outerOf R t
  (L.flatMap (fun a => L.map (fun c => (a, c)))).filter (fun e => R.lic (R.topOwner e.1) (R.topOwner e.2))

/-- **The top's outside piece, from the outer holders and the exterior hub only.** -/
def topOut : List Edge := topOutOf R (σ.sealT R)

/-- **The top's outside piece, counted**: the sealing table, then one licence per ordered pair of
outer leaves. -/
def topOutC : List Edge × Nat :=
  let t := σ.sealTC R
  let L := outerOf R t.1
  let ps := L.flatMap (fun a => L.map (fun c => (a, c)))
  (ps.filter (fun e => R.lic (R.topOwner e.1) (R.topOwner e.2)), t.2 + ps.length)

theorem topOutC_fst : (σ.topOutC R).1 = σ.topOut R := rfl

theorem topOut_eq : σ.topOut R = ((σ.outerL R).flatMap (fun a => (σ.outerL R).map (fun c => (a, c)))).filter
    (fun e => R.lic (R.topOwner e.1) (R.topOwner e.2)) := rfl

/-- **The top's outside summary**, the sealing table computed once for its piece and its ports. -/
def topSumm (ℓ : Nat) : List (Nat × Nat × Nat) :=
  let t := σ.sealT R
  summ (topOutOf R t) (faceOf t) ℓ

theorem topSumm_eq (ℓ : Nat) : σ.topSumm R ℓ = summ (σ.topOut R) (σ.faceH R) ℓ := rfl

/-- **The bottom's outside summary.** -/
def botSumm (ℓ : Nat) : List (Nat × Nat × Nat) := summ (σ.outE R R.bot) (σ.faceL R R.bot) ℓ

theorem mem_pairs {L : List Nat} {e : Edge} :
    e ∈ L.flatMap (fun a => L.map (fun c => (a, c))) ↔ e.1 ∈ L ∧ e.2 ∈ L := by
  obtain ⟨a, c⟩ := e
  simp [List.mem_flatMap, List.mem_map]

/-- **The inside piece, spelled out.** -/
theorem topIn_iff {e : Edge} : e ∈ σ.topIn R ↔
    ((e.1 ∈ R.holders ∧ σ.sside R e.1 ≠ .out) ∧ (e.2 ∈ R.holders ∧ σ.sside R e.2 ≠ .out)) ∧
      (σ.sside R e.1 = .ins ∨ σ.sside R e.2 = .ins) ∧ R.lic (some e.1) (some e.2) = true := by
  obtain ⟨a, c⟩ := e
  show (a, c) ∈ (topInOf R (σ.sealT R)).1 ↔ _
  simp only [topInOf, innerOf, filterCount_fst, List.mem_map, List.mem_filter, List.mem_flatMap,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨⟨a', s⟩, ⟨hx, hs⟩, ⟨c', s'⟩, ⟨hy, hs'⟩, hxy⟩, hl⟩, rfl, rfl⟩
    cases hxy
    obtain ⟨ha', rfl⟩ := (σ.mem_sealT R).1 hx
    obtain ⟨hc', rfl⟩ := (σ.mem_sealT R).1 hy
    by_cases hin : σ.sside R a' = .ins ∨ σ.sside R c' = .ins
    · simp only [hin, ite_true] at hl
      exact ⟨⟨⟨ha', hs⟩, ⟨hc', hs'⟩⟩, hin, hl⟩
    · simp only [hin, ite_false, Bool.false_eq_true] at hl
  · rintro ⟨⟨⟨ha, hs⟩, ⟨hc, hs'⟩⟩, hin, hl⟩
    refine ⟨((a, σ.sside R a), (c, σ.sside R c)), ⟨⟨(a, σ.sside R a), ⟨(σ.mem_sealT R).2 ⟨ha, rfl⟩, hs⟩,
      (c, σ.sside R c), ⟨(σ.mem_sealT R).2 ⟨hc, rfl⟩, hs'⟩, rfl⟩, ?_⟩, rfl, rfl⟩
    simp only [hin, ite_true]; exact hl

theorem lside_top (a : Nat) : σ.lside R R.top a = if a ∈ R.holders then σ.sside R a else .out := by
  by_cases h : a ∈ R.holders <;> simp [lside, Pres.top, Pres.topOwner, h]

theorem topOwner_holder {a : Nat} (h : a ∈ R.holders) : R.topOwner a = some a := by
  simp [Pres.topOwner, h]

theorem topOwner_not {a : Nat} (h : a ∉ R.holders) : R.topOwner a = none := by
  simp [Pres.topOwner, h]

theorem mem_topIn {e : Edge} : e ∈ σ.topIn R ↔ e ∈ σ.inE R R.top := by
  rw [σ.mem_inE R, σ.lside_top R, σ.lside_top R, σ.topIn_iff R]
  constructor
  · rintro ⟨⟨⟨h1, n1⟩, ⟨h2, n2⟩⟩, hin, hl⟩
    refine ⟨(R.mem_topE).2 ⟨List.mem_append_left _ h1, List.mem_append_left _ h2, ?_⟩, ?_⟩
    · rw [topOwner_holder R h1, topOwner_holder R h2]; exact hl
    · rw [(ite_eq_left h1), (ite_eq_left h2)]; exact hin
  · rintro ⟨he, hin⟩
    obtain ⟨-, -, hl⟩ := (R.mem_topE).1 he
    -- an inner end forces the other end to be an inner holder
    have other : ∀ a c, (a ∈ R.holders ∧ σ.sside R a = .ins) →
        (R.lic (R.topOwner a) (R.topOwner c) = true ∨ R.lic (R.topOwner c) (R.topOwner a) = true) →
        c ∈ R.holders ∧ σ.sside R c ≠ .out := by
      rintro a c ⟨ha, hs⟩ hl
      rw [topOwner_holder R ha] at hl
      by_cases hc : c ∈ R.holders
      · refine ⟨hc, fun hco => ?_⟩
        rw [topOwner_holder R hc] at hl
        obtain ⟨e1, e2⟩ := σ.sealed_out R hs hc hco
        rcases hl with hl | hl
        · rw [e1] at hl; cases hl
        · rw [e2] at hl; cases hl
      · rw [topOwner_not R hc] at hl
        obtain ⟨e1, e2⟩ := σ.sealed_ext R hs
        rcases hl with hl | hl
        · rw [e1] at hl; cases hl
        · rw [e2] at hl; cases hl
    rcases hin with h | h
    · have h1 : e.1 ∈ R.holders := by by_contra hn; rw [(ite_eq_right hn)] at h; cases h
      rw [(ite_eq_left h1)] at h
      obtain ⟨h2, n2⟩ := other e.1 e.2 ⟨h1, h⟩ (Or.inl hl)
      refine ⟨⟨⟨h1, by rw [h]; decide⟩, ⟨h2, n2⟩⟩, Or.inl h, ?_⟩
      rwa [topOwner_holder R h1, topOwner_holder R h2] at hl
    · have h2 : e.2 ∈ R.holders := by by_contra hn; rw [(ite_eq_right hn)] at h; cases h
      rw [(ite_eq_left h2)] at h
      obtain ⟨h1, n1⟩ := other e.2 e.1 ⟨h2, h⟩ (Or.inr hl)
      refine ⟨⟨⟨h1, n1⟩, ⟨h2, by rw [h]; decide⟩⟩, Or.inr h, ?_⟩
      rwa [topOwner_holder R h1, topOwner_holder R h2] at hl

theorem mem_outerL {a : Nat} :
    a ∈ σ.outerL R ↔ a ∈ R.topLeaves ∧ σ.lside R R.top a ≠ .ins := by
  rw [σ.lside_top R, σ.outerL_iff R]
  simp only [Pres.topLeaves, List.mem_append, List.mem_singleton]
  constructor
  · rintro (⟨h, hs⟩ | rfl)
    · exact ⟨Or.inl h, by rw [(ite_eq_left h)]; exact hs⟩
    · exact ⟨Or.inr rfl, by rw [(ite_eq_right R.hub_not_holder)]; decide⟩
  · rintro ⟨h | h, hs⟩
    · rw [(ite_eq_left h)] at hs; exact Or.inl ⟨h, hs⟩
    · exact Or.inr h

theorem mem_topOut {e : Edge} : e ∈ σ.topOut R ↔ e ∈ σ.outE R R.top := by
  rw [σ.mem_outE R, σ.topOut_eq R]
  simp only [List.mem_filter, mem_pairs, σ.mem_outerL R]
  constructor
  · rintro ⟨⟨⟨h1, n1⟩, ⟨h2, n2⟩⟩, hl⟩
    exact ⟨(R.mem_topE).2 ⟨h1, h2, hl⟩, n1, n2⟩
  · rintro ⟨he, n1, n2⟩
    obtain ⟨h1, h2, hl⟩ := (R.mem_topE).1 he
    exact ⟨⟨⟨h1, n1⟩, ⟨h2, n2⟩⟩, hl⟩

theorem mem_faceH {a : Nat} : a ∈ σ.faceH R ↔ a ∈ σ.faceL R R.top := by
  rw [σ.mem_faceL R, σ.lside_top R, σ.faceH_iff R]
  constructor
  · rintro ⟨h, hs⟩; exact ⟨List.mem_append_left _ h, by rw [(ite_eq_left h)]; exact hs⟩
  · rintro ⟨-, hs⟩
    by_cases h : a ∈ R.holders
    · rw [(ite_eq_left h)] at hs; exact ⟨h, hs⟩
    · rw [(ite_eq_right h)] at hs; cases hs

/-! ### Counted cost of the top's pieces -/

theorem topInC_fst : (σ.topInC R).1 = σ.topIn R := rfl

theorem innerOf_length : (innerOf (σ.sealT R)).length = (σ.innerH R).length := by
  simp [innerH]

/-- **The cost of the top's inside piece**: at most `2 + 2·o` licences per holder declared inside
(the sealing table) and one per ordered pair of inner holders. -/
theorem topInC_snd_le :
    (σ.topInC R).2 ≤ (σ.insH R).length * (2 + 2 * (σ.outH R).length) +
      (σ.innerH R).length * (σ.innerH R).length := by
  have h1 := σ.sealTC_snd_le R
  have h2 : (topInOf R (σ.sealT R)).2 ≤ (σ.innerH R).length * (σ.innerH R).length := by
    simp only [topInOf]
    refine (filterCount_snd_le _ 1 _ (fun e _ => by split <;> simp)).trans ?_
    rw [Nat.mul_one, ← σ.innerOf_length R]
    exact length_flatMap_le _ _ _ (fun _ _ => by simp)
  show (σ.sealTC R).2 + (topInOf R (σ.sealT R)).2 ≤ _
  omega

/-- **The cost of the top's outside piece**: the sealing table and one licence per ordered pair of
outer leaves. -/
theorem topOutC_snd_le :
    (σ.topOutC R).2 ≤ (σ.insH R).length * (2 + 2 * (σ.outH R).length) +
      (σ.outerL R).length * (σ.outerL R).length := by
  have h1 := σ.sealTC_snd_le R
  have h2 : ((σ.outerL R).flatMap (fun a => (σ.outerL R).map (fun c => (a, c)))).length ≤
      (σ.outerL R).length * (σ.outerL R).length :=
    length_flatMap_le _ _ _ (fun _ _ => by simp)
  show (σ.sealTC R).2 + ((σ.outerL R).flatMap (fun a => (σ.outerL R).map (fun c => (a, c)))).length ≤ _
  omega

theorem outH_eq : σ.outH R = R.holders.dedup.filter (fun h => !decide (σ.sside R h ≠ .out)) := by
  unfold outH
  congr 1
  funext h
  have := σ.sside_out_iff R h
  by_cases hs : σ.side h = .out
  · simp [hs, this.2 hs]
  · have h2 : σ.sside R h ≠ .out := fun e => hs (this.1 e)
    simp [hs, h2]

/-- **The inside piece never costs more than the global top**: its licence evaluations, sealing
included, are at most those of the global top `Form.Pres.topE` (one per ordered pair of its `n + 1`
leaves) less `(o + 1)²`. -/
theorem topInC_snd_le_top :
    (σ.topInC R).2 + ((σ.outH R).length + 1) * ((σ.outH R).length + 1) ≤
      R.topLeaves.length * R.topLeaves.length := by
  have hc := σ.topInC_snd_le R
  have hio : (σ.insH R).length ≤ (σ.innerH R).length := by
    rw [σ.innerH_eq R]; unfold insH
    refine (List.monotone_filter_right _ (fun h hh => ?_)).length_le
    simp only [decide_eq_true_eq] at hh ⊢
    exact σ.sside_ne_out R (by rw [hh]; decide)
  have hsum : (σ.innerH R).length + (σ.outH R).length = R.holders.dedup.length := by
    rw [σ.innerH_eq R, σ.outH_eq R]
    exact (List.length_eq_length_filter_add _).symm
  have hd : R.holders.dedup.length ≤ R.holders.length := (List.dedup_sublist _).length_le
  have hN : R.topLeaves.length = R.holders.length + 1 := by simp [Pres.topLeaves]
  rw [hN]
  have m1 : (σ.insH R).length * (2 + 2 * (σ.outH R).length) ≤
      (σ.innerH R).length * (2 + 2 * (σ.outH R).length) := Nat.mul_le_mul_right _ hio
  have m2 : ((σ.innerH R).length + (σ.outH R).length + 1) * ((σ.innerH R).length + (σ.outH R).length + 1) ≤
      (R.holders.length + 1) * (R.holders.length + 1) := Nat.mul_le_mul (by omega) (by omega)
  have e : ∀ x y : Nat, (x + y + 1) * (x + y + 1) = x * x + x * (2 + 2 * y) + (y + 1) * (y + 1) := by
    intro x y
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_left_comm x 2 y,
      Nat.mul_comm y x]
    omega
  rw [e] at m2
  omega

/-! ## The local summary is the top's excursion summary -/

/-- For a split agreeing with a sealed cut on the holders, the sides of the top's leaves are the
cut's. -/
theorem cls_top_eq (C : Cut R) (hσ : ∀ h ∈ R.holders, σ.side h = C.side h) (a : Nat) :
    C.cls R.top a = σ.lside R R.top a := by
  rw [σ.lside_top R]
  by_cases h : a ∈ R.holders
  · rw [ite_eq_left h, σ.sside_of_cut R C hσ h, hσ a h]
    simp [Cut.cls, Pres.top, Pres.topOwner, h]
  · rw [ite_eq_right h]
    simp [Cut.cls, Pres.top, Pres.topOwner, h]

/-- **The route's outside summary generates the top's excursion summary**: for a split agreeing
with a sealed cut on the holders, an excursion of length at most `ℓ` of the top's outside part
between two interface holders exists iff a summary walk through the route's top summary does
(`Form.Pres.Open.Cut.exc_bounded_iff_summ`). -/
theorem topSumm_exc (C : Cut R) (hσ : ∀ h ∈ R.holders, σ.side h = C.side h) {a b : Nat}
    (ha : a ∈ σ.faceH R) (hb : b ∈ σ.faceH R) (ℓ : Nat) :
    (∃ k, k ≤ ℓ ∧ C.exc (C.out R.top) k a b) ↔ SRoute (σ.topSumm R ℓ) [a] [b] ℓ := by
  have hfl : ∀ v, v ∈ C.faceLeaves R.top ↔ v ∈ σ.faceH R := by
    intro v
    rw [σ.mem_faceH R, σ.mem_faceL R, ← σ.cls_top_eq R C hσ v]
    simp [Cut.faceLeaves]
  have hoe : ∀ e, e ∈ C.outEdges R.top ↔ e ∈ σ.topOut R := by
    intro e
    rw [σ.mem_topOut R, σ.mem_outE R, ← σ.cls_top_eq R C hσ e.1, ← σ.cls_top_eq R C hσ e.2]
    simp [Cut.outEdges, Cut.InEdge]
  rw [C.exc_bounded_iff_summ ((hfl a).2 ha) ((hfl b).2 hb) ℓ, σ.topSumm_eq R]
  exact SRoute.congr (mem_summ_congr hoe hfl ℓ)

/-! ## The procedure -/

/-- Every holder below an endpoint is declared inside or on the interface. -/
def innerB (S : List Nat) : Bool :=
  S.all (fun s => R.holders.all (fun h => !decide (s ∈ R.ups h) || decide (σ.side h ≠ .out)))

theorem innerB_iff {S : List Nat} :
    σ.innerB R S = true ↔ ∀ s ∈ S, ∀ h ∈ R.holders, s ∈ R.ups h → σ.side h ≠ .out := by
  simp only [innerB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · intro h s hs x hx hu; exact (h s hs x hx).resolve_left (not_not.2 hu)
  · intro h s hs x hx
    by_cases hu : s ∈ R.ups x
    · exact Or.inr (h s hs x hx hu)
    · exact Or.inl hu

/-- **The local yes-search**, with a given outside summary. -/
def yesWith (tOut : List (Nat × Nat × Nat)) (S T : List Nat) (ℓ : Nat) : Bool :=
  sRouteB (unitE (σ.topIn R) ++ tOut) (R.topSet S) (R.topSet T) ℓ

/-- **The local route search in the bottom**, with a given outside summary. -/
def botWith (bOut : List (Nat × Nat × Nat)) (S T : List Nat) (ℓ : Nat) : Bool :=
  sRouteB (unitE (σ.inE R R.bot) ++ bOut) (R.botSet S) (R.botSet T) ℓ

theorem topSet_inner {S : List Nat} (hS : σ.innerB R S = true) :
    ∀ a ∈ R.topSet S, a ∈ R.top.leaves → σ.lside R R.top a ≠ .out := by
  intro a ha _
  simp only [Pres.topSet, List.mem_filter, List.any_eq_true, decide_eq_true_eq] at ha
  obtain ⟨hh, s, hs, hu⟩ := ha
  rw [σ.lside_top R, (ite_eq_left hh)]
  exact σ.sside_ne_out R ((σ.innerB_iff R).1 hS s hs a hh hu)

theorem botSet_inner (hr : R.resolved = true) {S : List Nat} (hS : σ.innerB R S = true) :
    ∀ a ∈ R.botSet S, a ∈ R.bot.leaves → σ.lside R R.bot a ≠ .out := by
  intro a ha hl
  simp only [Pres.botSet, List.mem_filter, List.any_eq_true, R.denB_iff] at ha
  obtain ⟨-, s, hs, o, ho, hu⟩ := ha
  have hH := ((R.bot_completes hr).own a hl o ho).1
  rw [σ.lside_some R ho]
  exact σ.sside_ne_out R ((σ.innerB_iff R).1 hS s hs o (R.mem_holders.2 hH) hu)

/-- **The local yes-search is the global top search.** -/
theorem yesWith_eq (hp : R.presOK = true) (hk : R.knownOK = true) {S T : List Nat}
    (hS : σ.innerB R S = true) (hT : σ.innerB R T = true) (ℓ : Nat) :
    σ.yesWith R (σ.topSumm R ℓ) S T ℓ = routeB R.topE (R.topSet S) (R.topSet T) ℓ := by
  rw [Bool.eq_iff_iff, routeB_iff, yesWith, sRouteB_iff]
  have hc := R.top_completes hp hk
  rw [show R.topE = R.top.E from rfl,
    σ.route_local R hc (σ.topSet_inner R hS) (σ.topSet_inner R hT) ℓ]
  apply SRoute.congr
  rintro ⟨p, q, w⟩
  simp only [List.mem_append, mem_unitE, topSumm_eq]
  rw [σ.mem_topIn R, mem_summ_congr (fun e => σ.mem_topOut R) (fun v => σ.mem_faceH R) ℓ]

/-- **The local bottom search is the global bottom search** (resolved presentations). -/
theorem botWith_eq (hr : R.resolved = true) {S T : List Nat}
    (hS : σ.innerB R S = true) (hT : σ.innerB R T = true) (ℓ : Nat) :
    σ.botWith R (σ.botSumm R ℓ) S T ℓ = routeB R.botE (R.botSet S) (R.botSet T) ℓ := by
  rw [Bool.eq_iff_iff, routeB_iff, botWith, sRouteB_iff]
  rw [show R.botE = R.bot.E from rfl,
    σ.route_local R (R.bot_completes hr) (σ.botSet_inner R hr hS) (σ.botSet_inner R hr hT) ℓ]
  rfl

def msgUndeclared : String := "an endpoint is not a declared referent"
def msgUnsettled : String :=
  "an endpoint is of unsettled existence: the route question presupposes its endpoints"
def msgOuter : String := "an endpoint has a holder below it declared outside the split"

/-- Every endpoint is of settled existence. -/
def settledB (S T : List Nat) : Bool := (S ++ T).all (fun x => !decide (x ∈ R.unsettled))

/-- **The procedure with given outside summaries**: the class checks, the global guard, then the
local searches. -/
def askWith (tOut bOut : List (Nat × Nat × Nat)) (S T : List Nat) (ℓ : Nat) : Out :=
  if !R.wellDeclared then .unsupported msgMalformed
  else if !(S ++ T).all (fun x => decide (x ∈ R.refs)) then .unsupported msgUndeclared
  else if !settledB R S T then .unsupported msgUnsettled
  else if !(σ.innerB R S && σ.innerB R T) then .unsupported msgOuter
  else if !(R.presOK && R.knownOK) then .noAdmissible
  else if !σ.yesWith R tOut S T ℓ then .determined false
  else if !R.resolved then .unsupported msgUnresolved
  else if σ.botWith R bOut S T ℓ then .determined true
  else .underdetermined

/-- **The local procedure**: the outside summaries are computed from the outside pieces. -/
def askLocal (S T : List Nat) (ℓ : Nat) : Out := σ.askWith R (σ.topSumm R ℓ) (σ.botSumm R ℓ) S T ℓ

/-- **The class test**: well declared, endpoints declared and of settled existence, no endpoint
above an outside holder. -/
def classB (S T : List Nat) : Bool :=
  R.wellDeclared && (S ++ T).all (fun x => decide (x ∈ R.refs)) && settledB R S T &&
    σ.innerB R S && σ.innerB R T

theorem endpointsOK_iff {S T : List Nat} :
    R.endpointsOK S T = true ↔
      (S ++ T).all (fun x => decide (x ∈ R.refs)) = true ∧ settledB R S T = true := by
  simp only [Pres.endpointsOK, settledB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

/-- **Equal to the global procedure** `Form.Pres.ask` when the endpoints are declared, of settled
existence, and have no holder below them declared outside the split. -/
theorem askLocal_eq_ask (hw : R.wellDeclared = true) {S T : List Nat}
    (he : R.endpointsOK S T = true) (hS : σ.innerB R S = true) (hT : σ.innerB R T = true)
    (ℓ : Nat) : σ.askLocal R S T ℓ = R.ask S T ℓ := by
  obtain ⟨hd, hu⟩ := (endpointsOK_iff R).1 he
  have hs := R.wellDeclared_struct hw
  unfold askLocal askWith Pres.ask
  simp only [hw, hd, hu, he, hS, hT, hs, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
    Bool.true_and]
  by_cases hpk : (R.presOK && R.knownOK) = true
  · have hp : R.presOK = true := by simp only [Bool.and_eq_true] at hpk; exact hpk.1
    have hk : R.knownOK = true := by simp only [Bool.and_eq_true] at hpk; exact hpk.2
    rw [σ.yesWith_eq R hp hk hS hT ℓ]
    simp only [hpk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hr : R.resolved = true
    · rw [σ.botWith_eq R hr hS hT ℓ]
    · simp [hr]
  · simp [hpk]

/-- **An endpoint of unsettled existence is declined**, with the reason that the route question
presupposes its endpoints. -/
theorem askLocal_unsettled (hw : R.wellDeclared = true) {S T : List Nat}
    (hd : (S ++ T).all (fun x => decide (x ∈ R.refs)) = true) (hu : ∃ x ∈ S ++ T, x ∈ R.unsettled)
    (ℓ : Nat) : σ.askLocal R S T ℓ = .unsupported msgUnsettled := by
  have hu' : settledB R S T = false := by
    obtain ⟨x, hx, hxu⟩ := hu
    simp only [settledB, List.all_eq_false]
    exact ⟨x, hx, by simp [hxu]⟩
  unfold askLocal askWith
  simp [hw, hd, hu']

/-- The verdict an outcome reports, if it reports one. -/
def _root_.Form.Pres.Out.verdict? : Out → Option Cascade.Verdict
  | .noAdmissible => some .noAdmissible
  | .determined true => some (.determined .yes)
  | .determined false => some (.determined .no)
  | .underdetermined => some (.underdetermined ⟨true, true, false⟩)
  | .unsupported _ => none
  | .refused _ => none

/-- **It answers only where the global procedure answers, with the same outcome**: the local
procedure answers no question that `Form.Pres.ask` declines. -/
theorem askLocal_eq_ask_of_verdict {S T : List Nat} {ℓ : Nat} {v : Cascade.Verdict}
    (h : (σ.askLocal R S T ℓ).verdict? = some v) : σ.askLocal R S T ℓ = R.ask S T ℓ := by
  have h' := h
  unfold askLocal askWith at h'
  by_cases hw : R.wellDeclared = true
  swap; · simp [hw, Out.verdict?] at h'
  by_cases hd : (S ++ T).all (fun x => decide (x ∈ R.refs)) = true
  swap; · simp [hw, hd, Out.verdict?] at h'
  by_cases hu : settledB R S T = true
  swap; · simp [hw, hd, hu, Out.verdict?] at h'
  by_cases hi : (σ.innerB R S && σ.innerB R T) = true
  swap; · simp [hw, hd, hu, hi, Out.verdict?] at h'
  simp only [Bool.and_eq_true] at hi
  exact σ.askLocal_eq_ask R hw ((endpointsOK_iff R).2 ⟨hd, hu⟩) hi.1 hi.2 ℓ

open Classical in
/-- **Soundness against the declarative verdict**: every verdict the local procedure returns is the
verdict over all completions of the route question.  (Its endpoints are of settled existence, so
they exist in every completion and the route question's presupposition holds throughout.) -/
theorem askLocal_sound {S T : List Nat} {ℓ : Nat} {v : Cascade.Verdict}
    (h : (σ.askLocal R S T ℓ).verdict? = some v) :
    v = R.qVerdict .tt (.atom (.route S T ℓ)) := by
  rw [R.qVerdict_route]
  unfold askLocal askWith at h
  by_cases hw : R.wellDeclared = true
  swap; · simp [hw, Out.verdict?] at h
  by_cases hd : (S ++ T).all (fun x => decide (x ∈ R.refs)) = true
  swap; · simp [hw, hd, Out.verdict?] at h
  by_cases hu : settledB R S T = true
  swap; · simp [hw, hd, hu, Out.verdict?] at h
  by_cases hi : (σ.innerB R S && σ.innerB R T) = true
  swap; · simp [hw, hd, hu, hi, Out.verdict?] at h
  have hS : σ.innerB R S = true := by simp only [Bool.and_eq_true] at hi; exact hi.1
  have hT : σ.innerB R T = true := by simp only [Bool.and_eq_true] at hi; exact hi.2
  simp only [hw, hd, hu, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hpk : (R.presOK && R.knownOK) = true
  swap
  · simp only [hpk, Bool.not_false, ↓reduceIte, Out.verdict?, Option.some.injEq] at h
    subst h
    have hn : ¬ ∃ G, R.Completes G := by
      rw [R.nonempty_iff]; rintro ⟨h1, h2⟩; simp [h1, h2] at hpk
    have e1 : decide (∃ G, R.Completes G ∧ R.Ans G S T ℓ) = false :=
      decide_eq_false (fun ⟨G, hG, _⟩ => hn ⟨G, hG⟩)
    have e2 : decide (∃ G, R.Completes G ∧ ¬ R.Ans G S T ℓ) = false :=
      decide_eq_false (fun ⟨G, hG, _⟩ => hn ⟨G, hG⟩)
    rw [e1, e2]; rfl
  have hp : R.presOK = true := by simp only [Bool.and_eq_true] at hpk; exact hpk.1
  have hk : R.knownOK = true := by simp only [Bool.and_eq_true] at hpk; exact hpk.2
  have htop := R.top_completes hp hk
  simp only [hpk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, σ.yesWith_eq R hp hk hS hT ℓ] at h
  by_cases hy : routeB R.topE (R.topSet S) (R.topSet T) ℓ = true
  swap
  · simp only [hy, Bool.not_false, ↓reduceIte, Out.verdict?, Option.some.injEq] at h
    subst h
    have hyes : ¬ R.Ans R.top S T ℓ := fun h' => hy ((R.ans_top_iff S T ℓ).1 h')
    have e1 : decide (∃ G, R.Completes G ∧ R.Ans G S T ℓ) = false :=
      decide_eq_false (fun h' => hyes ((R.possYes_iff S T ℓ).1 h').2.2)
    have e2 : decide (∃ G, R.Completes G ∧ ¬ R.Ans G S T ℓ) = true :=
      decide_eq_true ⟨_, htop, hyes⟩
    rw [e1, e2]; rfl
  have e1 : decide (∃ G, R.Completes G ∧ R.Ans G S T ℓ) = true :=
    decide_eq_true ((R.possYes_iff S T ℓ).2 ⟨hp, hk, (R.ans_top_iff S T ℓ).2 hy⟩)
  rw [e1]
  simp only [hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hr : R.resolved = true
  swap; · simp [hr, Out.verdict?] at h
  have hs := R.wellDeclared_struct hw
  simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, σ.botWith_eq R hr hS hT ℓ] at h
  by_cases hb : routeB R.botE (R.botSet S) (R.botSet T) ℓ = true
  · simp only [hb, ↓reduceIte, Out.verdict?, Option.some.injEq] at h
    subst h
    have e2 : decide (∃ G, R.Completes G ∧ ¬ R.Ans G S T ℓ) = false :=
      decide_eq_false (fun h' => ((R.possNo_iff hs hr S T ℓ).1 h') ((R.ans_bot_iff S T ℓ).2 hb))
    rw [e2]; rfl
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Out.verdict?, Option.some.injEq] at h
    subst h
    have e2 : decide (∃ G, R.Completes G ∧ ¬ R.Ans G S T ℓ) = true :=
      decide_eq_true ((R.possNo_iff hs hr S T ℓ).2 (fun h' => hb ((R.ans_bot_iff S T ℓ).1 h')))
    rw [e2]; rfl

/-- **On its class, for resolved presentations, the local procedure always answers.** -/
theorem askLocal_answers {S T : List Nat} (hc : σ.classB R S T = true) (hr : R.resolved = true)
    (ℓ : Nat) : ∃ v, (σ.askLocal R S T ℓ).verdict? = some v := by
  simp only [classB, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hw, hd⟩, hu⟩, hS⟩, hT⟩ := hc
  unfold askLocal askWith
  simp only [hw, hd, hu, hS, hT, hr, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The local procedure never reports a resource refusal. -/
theorem askWith_ne_refused (tOut bOut : List (Nat × Nat × Nat)) (S T : List Nat) (ℓ b : Nat) :
    σ.askWith R tOut bOut S T ℓ ≠ .refused b := by
  unfold askWith
  repeat (first | split | simp)

/-! ## Reuse of stored outside summaries -/

/-- **Stored outside summaries equal (as sets) to the current ones give the current answer**; the
class checks and the global guard are run on the current presentation. -/
theorem askWith_stored {tOut bOut : List (Nat × Nat × Nat)} {S T : List Nat} {ℓ : Nat}
    (ht : ∀ x, x ∈ tOut ↔ x ∈ σ.topSumm R ℓ) (hb : ∀ x, x ∈ bOut ↔ x ∈ σ.botSumm R ℓ) :
    σ.askWith R tOut bOut S T ℓ = σ.askLocal R S T ℓ := by
  have e1 : σ.yesWith R tOut S T ℓ = σ.yesWith R (σ.topSumm R ℓ) S T ℓ := by
    unfold yesWith
    exact sRouteB_congr (mem_append_congr (fun _ => Iff.rfl) ht) _ _ _
  have e2 : σ.botWith R bOut S T ℓ = σ.botWith R (σ.botSumm R ℓ) S T ℓ := by
    unfold botWith
    exact sRouteB_congr (mem_append_congr (fun _ => Iff.rfl) hb) _ _ _
  unfold askLocal askWith
  rw [e1, e2]

/-- The outer owners of a presentation for a split: the exterior and the sealed-outer holders. -/
def outerOwners : List (Option Nat) :=
  none :: (R.holders.filter (fun h => decide (σ.sside R h ≠ .ins))).map some

/-- **Executable agreement of two outsides**: the same sealed-outer holders with the same sides, and
the same licensing among them and the exterior. -/
def outsideAgreeB (R' : Pres) : Bool :=
  R'.holders.all (fun h => decide (σ.sside R' h = .ins) ||
    (decide (h ∈ R.holders) && decide (σ.sside R h = σ.sside R' h))) &&
  R.holders.all (fun h => decide (σ.sside R h = .ins) ||
    (decide (h ∈ R'.holders) && decide (σ.sside R' h = σ.sside R h))) &&
  (σ.outerOwners R).all (fun oa => (σ.outerOwners R).all (fun oc => R'.lic oa oc == R.lic oa oc))

/-- The exchange of the two hubs. -/
def hubSwap (R R' : Pres) (a : Nat) : Nat := if a = R.hub then R'.hub else if a = R'.hub then R.hub else a

theorem hubSwap_ne {R R' : Pres} {a : Nat} (h1 : a ≠ R.hub) (h2 : a ≠ R'.hub) : hubSwap R R' a = a := by
  simp [hubSwap, h1, h2]

theorem hub_ne_of_holder {P : Pres} {a : Nat} (h : a ∈ P.holders) : a ≠ P.hub :=
  fun e => P.hub_not_holder (e ▸ h)

/-- One direction of the agreement of top summaries. -/
theorem topSumm_sub {R' : Pres}
    (hhold : ∀ h, h ∈ R.holders → σ.sside R h ≠ .ins → h ∈ R'.holders ∧ σ.sside R' h = σ.sside R h)
    (hlic : ∀ oa oc, oa ∈ σ.outerOwners R → oc ∈ σ.outerOwners R → R'.lic oa oc = R.lic oa oc)
    (ℓ : Nat) (x : Nat × Nat × Nat) (hx : x ∈ σ.topSumm R ℓ) : x ∈ σ.topSumm R' ℓ := by
  -- membership of outer owners
  have own : ∀ a ∈ σ.outerL R, R.topOwner a ∈ σ.outerOwners R ∧
      R'.topOwner (hubSwap R R' a) = R.topOwner a ∧ hubSwap R R' a ∈ σ.outerL R' := by
    intro a ha
    rw [σ.outerL_iff R] at ha
    rcases ha with ⟨h, hs⟩ | rfl
    · obtain ⟨h', hs'⟩ := hhold a h hs
      have hsw : hubSwap R R' a = a := hubSwap_ne (hub_ne_of_holder h) (hub_ne_of_holder h')
      rw [hsw, topOwner_holder R h, topOwner_holder R' h']
      refine ⟨List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨h, by simpa using hs⟩, rfl⟩),
        rfl, ?_⟩
      rw [σ.outerL_iff R']
      exact Or.inl ⟨h', by rw [hs']; exact hs⟩
    · have hsw : hubSwap R R' R.hub = R'.hub := by simp [hubSwap]
      rw [hsw, topOwner_not R R.hub_not_holder, topOwner_not R' R'.hub_not_holder]
      exact ⟨List.mem_cons_self .., rfl, (σ.outerL_iff R').2 (Or.inr rfl)⟩
  have hE : ∀ a c, (a, c) ∈ σ.topOut R → (hubSwap R R' a, hubSwap R R' c) ∈ σ.topOut R' := by
    intro a c h
    rw [σ.topOut_eq R] at h; rw [σ.topOut_eq R']
    simp only [List.mem_filter, mem_pairs] at h ⊢
    obtain ⟨⟨ha, hc⟩, hl⟩ := h
    obtain ⟨oa, ea, ma⟩ := own a ha
    obtain ⟨oc, ec, mc⟩ := own c hc
    exact ⟨⟨ma, mc⟩, by rw [ea, ec, hlic _ _ oa oc]; exact hl⟩
  have hfaceR : ∀ p, p ∈ σ.faceH R → hubSwap R R' p = p ∧ p ∈ σ.faceH R' := by
    intro p hp
    rw [σ.faceH_iff R] at hp; rw [σ.faceH_iff R']
    obtain ⟨h', hs'⟩ := hhold p hp.1 (by rw [hp.2]; decide)
    exact ⟨hubSwap_ne (hub_ne_of_holder hp.1) (hub_ne_of_holder h'), h', by rw [hs']; exact hp.2⟩
  have hI : ∀ m, Occ (σ.topOut R) m → m ∉ σ.faceH R → hubSwap R R' m ∉ σ.faceH R' := by
    rintro m ⟨e, he, hm⟩ hmf hf'
    rw [σ.topOut_eq R] at he
    simp only [List.mem_filter, mem_pairs] at he
    have hmo : m ∈ σ.outerL R := by rcases hm with rfl | rfl; exact he.1.1; exact he.1.2
    rw [σ.faceH_iff R'] at hf'; rw [σ.faceH_iff R] at hmf
    rw [σ.outerL_iff R] at hmo
    rcases hmo with ⟨h, hs⟩ | rfl
    · obtain ⟨h', hs'⟩ := hhold m h hs
      rw [hubSwap_ne (hub_ne_of_holder h) (hub_ne_of_holder h')] at hf'
      exact hmf ⟨h, by rw [← hs']; exact hf'.2⟩
    · have hsw : hubSwap R R' R.hub = R'.hub := by simp [hubSwap]
      rw [hsw] at hf'
      exact R'.hub_not_holder hf'.1
  rw [σ.topSumm_eq R] at hx; rw [σ.topSumm_eq R']
  exact summ_map (hubSwap R R') hE hI hfaceR hx

/-- **The top's outside summary is a function of the outside scope**: presentations whose outsides
agree (`outsideAgreeB`) have the same top summary, whatever their inside declarations and their
hubs. -/
theorem topSumm_agree {R' : Pres} (h : σ.outsideAgreeB R R' = true) (ℓ : Nat) :
    ∀ x, x ∈ σ.topSumm R' ℓ ↔ x ∈ σ.topSumm R ℓ := by
  simp only [outsideAgreeB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hhold : ∀ h, h ∈ R.holders → σ.sside R h ≠ .ins → h ∈ R'.holders ∧ σ.sside R' h = σ.sside R h :=
    fun h hh hs => (h2 h hh).resolve_left hs
  have hhold' : ∀ h, h ∈ R'.holders → σ.sside R' h ≠ .ins → h ∈ R.holders ∧ σ.sside R h = σ.sside R' h :=
    fun h hh hs => (h1 h hh).resolve_left hs
  have hlic : ∀ oa oc, oa ∈ σ.outerOwners R → oc ∈ σ.outerOwners R → R'.lic oa oc = R.lic oa oc :=
    fun oa oc ha hc => h3 oa ha oc hc
  -- the outer owners of the two presentations are the same
  have hown : ∀ o, o ∈ σ.outerOwners R' ↔ o ∈ σ.outerOwners R := by
    intro o
    simp only [outerOwners, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨h, ⟨hh, hs⟩, rfl⟩)
      · exact Or.inl rfl
      · obtain ⟨hh', hs'⟩ := hhold' h hh hs
        exact Or.inr ⟨h, ⟨hh', by rw [hs']; exact hs⟩, rfl⟩
    · rintro (rfl | ⟨h, ⟨hh, hs⟩, rfl⟩)
      · exact Or.inl rfl
      · obtain ⟨hh', hs'⟩ := hhold h hh hs
        exact Or.inr ⟨h, ⟨hh', by rw [hs']; exact hs⟩, rfl⟩
  intro x
  constructor
  · intro hx
    exact σ.topSumm_sub R' (R' := R) (fun h hh hs => hhold' h hh hs)
      (fun oa oc ha hc => (hlic oa oc ((hown oa).1 ha) ((hown oc).1 hc)).symm) ℓ x hx
  · exact σ.topSumm_sub R (fun h hh hs => hhold h hh hs) hlic ℓ x

/-- **Reuse of a stored top summary for a new inside**: a top summary stored for `R` serves every
`R'` whose outside agrees with `R`'s, with the bottom summary and the guard computed for `R'`. -/
theorem askWith_reuse_top {R' : Pres} (h : σ.outsideAgreeB R R' = true) {S T : List Nat} {ℓ : Nat} :
    σ.askWith R' (σ.topSumm R ℓ) (σ.botSumm R' ℓ) S T ℓ = σ.askLocal R' S T ℓ :=
  σ.askWith_stored R' (fun x => (σ.topSumm_agree R h ℓ x).symm) (fun _ => Iff.rfl)

end Split

/-! ## Recombination needs more than a sealed split

The decomposition above holds for every sealed split.  Recombination — the inside part of one
completion with the outside part of another of the same interface value — does not: when a
referent has holders on both sides of the sealed inside, a known connection attached to it can be
realized inside in one completion and outside in the other (`Straddle.no_recombination`), and its
presence can be realized on different sides (`Straddle.nested_no_recombination`, for a resolved
presentation).  The containment conditions of a sealed cut (`Form.Pres.Open.Cut`) exclude both, and
there recombination is a theorem (`Form.Pres.Open.Cut.recomb_completes`). -/

namespace Straddle
open Split

/-- An inside whole `1` with a closed point part `2` and an open-boundary point part `3`; an
interface point `4`.  The whole is known to connect to `4`.  The part `3` is licensed to the exterior,
so the sealed side moves it to the interface: the whole straddles the sealed inside and the
interface. -/
def R : Pres := ⟨[1, 2, 3, 4], [(2, 1), (3, 1)], [], [2, 4], [], [(1, 4)], [(2, 4), (3, 4)], []⟩

def σ : Split := ⟨[1, 2, 3], [4]⟩

theorem three_moves : σ.sside R 3 = .face ∧ σ.sside R 2 = .ins := by decide

/-- The sealed side is not the side of any sealed cut: the moved part lies below an inside whole. -/
theorem not_a_cut : ¬ ∃ C : Cut R, ∀ h ∈ R.holders, C.side h = σ.sside R h := by
  rintro ⟨C, hC⟩
  have h3 : C.side 3 = .face := by rw [hC 3 (by decide)]; decide
  have := C.ups_face 3 (by decide) h3 1 (by decide)
  omega

/-- The known connection realized through the moved part (an outside connection). -/
def G₁ : Comp := ⟨[2, 3, 4], fun a => if a = 2 ∨ a = 3 ∨ a = 4 then some a else none, [(3, 4)]⟩
/-- The known connection realized through the sealed part (an inside connection). -/
def G₂ : Comp := ⟨[2, 3, 4], fun a => if a = 2 ∨ a = 3 ∨ a = 4 then some a else none, [(2, 4)]⟩

theorem G₁_completes : R.Completes G₁ := (R.completesB_iff G₁).1 (by decide)
theorem G₂_completes : R.Completes G₂ := (R.completesB_iff G₂).1 (by decide)

/-- Both completions have the same interface leaves with the same owners. -/
theorem same_face : σ.faceL R G₁ = σ.faceL R G₂ := by decide

/-- **No recombination**: no completion has the inside piece of `G₁` and the outside piece of `G₂`,
although they have the same interface value — the known connection at the straddling whole is
realized inside in one and outside in the other. -/
theorem no_recombination :
    ¬ ∃ G, R.Completes G ∧ (∀ e, e ∈ σ.inE R G ↔ e ∈ σ.inE R G₁) ∧
      (∀ e, e ∈ σ.outE R G ↔ e ∈ σ.outE R G₂) := by
  rintro ⟨G, hG, hin, hout⟩
  obtain ⟨f, hf, ⟨o, ho, h1⟩, ⟨o', ho', h4⟩⟩ := hG.kn (1, 4) (by decide)
  have hl := hG.edges f hf
  have own1 := hG.own _ hl.1 o ho
  have own2 := hG.own _ hl.2 o' ho'
  have key : ∀ o ∈ R.refs, R.isHolder o = true → 1 ∈ R.ups o → o = 2 ∨ o = 3 := by decide
  have key4 : ∀ o ∈ R.refs, R.isHolder o = true → 4 ∈ R.ups o → o = 4 := by decide
  have pts : ∀ o ∈ R.refs, R.isHolder o = true → R.isPoint o = true := by decide
  have e2 := key4 o' (R.mem_refs_of_isHolder own2.1) own2.1 h4
  subst e2
  have f2 : f.2 = 4 := own2.2 (pts _ (R.mem_refs_of_isHolder own2.1) own2.1)
  rcases key o (R.mem_refs_of_isHolder own1.1) own1.1 h1 with rfl | rfl
  · have f1 : f.1 = 2 := own1.2 (pts _ (R.mem_refs_of_isHolder own1.1) own1.1)
    have : f ∈ σ.inE R G := (σ.mem_inE R).2 ⟨hf, Or.inl (by rw [σ.lside_some R ho]; decide)⟩
    have := (hin f).1 this
    rw [show f = (2, 4) from Prod.ext f1 f2] at this
    exact absurd this (by decide)
  · have f1 : f.1 = 3 := own1.2 (pts _ (R.mem_refs_of_isHolder own1.1) own1.1)
    have : f ∈ σ.outE R G := (σ.mem_outE R).2 ⟨hf, by rw [σ.lside_some R ho]; decide,
      by rw [σ.lside_some R ho']; decide⟩
    have := (hout f).1 this
    rw [show f = (3, 4) from Prod.ext f1 f2] at this
    exact absurd this (by decide)

/-! ### Resolution does not rescue recombination -/

/-- A settled open inside holder `1` with an outside point part `2` of unsettled existence; both
boundaries closed.  The split is sealed and the presentation is resolved. -/
def Rn : Pres := ⟨[1, 2], [(2, 1)], [1], [1, 2], [2], [], [], []⟩

def σn : Split := ⟨[1], []⟩

theorem nested_sealed_resolved : σn.sside Rn 1 = .ins ∧ σn.sside Rn 2 = .out ∧ Rn.resolved = true := by
  decide

/-- `1` present through its part `2` (an outside leaf). -/
def H₁ : Comp := ⟨[2], fun a => if a = 2 then some 2 else none, []⟩
/-- `1` present through a leaf of its own (an inside leaf). -/
def H₂ : Comp := ⟨[5], fun a => if a = 5 then some 1 else none, []⟩

theorem H₁_completes : Rn.Completes H₁ := (Rn.completesB_iff H₁).1 (by decide)
theorem H₂_completes : Rn.Completes H₂ := (Rn.completesB_iff H₂).1 (by decide)

/-- **No recombination, although the presentation is resolved**: no completion has the inside
leaves of `H₁` (none) and the other leaves of `H₂` (none) — the settled referent `1` has holders on
both sides of the sealed inside, and each completion makes it present on a different side. -/
theorem nested_no_recombination :
    ¬ ∃ G, Rn.Completes G ∧
      (∀ a, (a ∈ G.leaves ∧ σn.lside Rn G a = .ins) ↔ (a ∈ H₁.leaves ∧ σn.lside Rn H₁ a = .ins)) ∧
      (∀ a, (a ∈ G.leaves ∧ σn.lside Rn G a ≠ .ins) ↔ (a ∈ H₂.leaves ∧ σn.lside Rn H₂ a ≠ .ins)) := by
  rintro ⟨G, hG, hin, hout⟩
  obtain ⟨a, ha, -⟩ := hG.pres 1 (by decide) (by decide)
  by_cases hs : σn.lside Rn G a = .ins
  · obtain ⟨ha1, hs1⟩ := (hin a).1 ⟨ha, hs⟩
    simp only [H₁, List.mem_cons, List.not_mem_nil, or_false] at ha1
    subst ha1; exact absurd hs1 (by decide)
  · obtain ⟨ha2, hs2⟩ := (hout a).1 ⟨ha, hs⟩
    simp only [H₂, List.mem_cons, List.not_mem_nil, or_false] at ha2
    subst ha2; exact hs2 (by decide)

end Straddle

end Form.Pres.Open
