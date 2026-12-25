import CascadeMemory.Form.LeafClaim.FlagExactness
import CascadeMemory.Organization.Redescription.PortionCovers
import Form.Ops.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Point tokens for shared portions

Let `P` be well declared, and declare `K` new points of unsettled existence below each open holder.  A shared-portion
formula over declared names with at most `K` co-witness atoms holds in some completion and leaf valuation exactly when
its compilation holds in some completion of the extended presentation with a leaf-language valuation, for any
injective coding of the features and with no further guard (`compile_iff`).  Any `K` or fewer leaves of a completion
that have owners can be moved to points at once, to tokens unless a point owns them already (`exists_tokens`).  Kept as
declared parts while their holder is closed, the tokens change an answer (`tokens_kept_across_closure`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.PointTokens
open _root_.Form _root_.Form.Pres PortionFormulas FlagTranslation FlagTranslation.CodedFragment
open Organization.Redescription (PortionCover)

/-- The `i`-th token of the holder `r`; its number is above every declared one. -/
def tok (P : Pres) (r i : ℕ) : ℕ := P.hub + Nat.pair r i

/-- The tokens, each with its holder. -/
def toks (P : Pres) (K : ℕ) : List (ℕ × ℕ) :=
  P.openI.dedup.flatMap fun r => (List.range K).map fun i => (tok P r i, r)

/-- `P` with `K` declared points of unsettled existence below each open holder. The holders stay open. -/
def tokP (P : Pres) (K : ℕ) : Pres :=
  { P with
    refs := P.refs ++ (toks P K).map Prod.fst
    parent := P.parent ++ toks P K
    unsettled := P.unsettled ++ (toks P K).map Prod.fst }

/-- The holder of a token; other numbers are unchanged. -/
def red (P : Pres) (o : ℕ) : ℕ := if o < P.hub then o else (Nat.unpair (o - P.hub)).1

/-- The translation of a formula into `Form.Lf`, with shared portions looked for among the points, tokens included. -/
def compileT (enc : ℕ → ℕ) (Q : Pres) : SF → Lf
  | .tt => .tt
  | .ff => .ff
  | .route S T ℓ => .atom (.route S T ℓ)
  | .ex x => .atom (.ex x)
  | .some a x => supC enc Q a x
  | .same as s r => if as = [] then .atom (.route [s] [r] 1) else siteLfL enc Q as s r
  | .co a b x => if a = b then supC enc Q a x else coLf enc Q a b x
  | .not p => .not (compileT enc Q p)
  | .and p q => .and (compileT enc Q p) (compileT enc Q q)
  | .or p q => .or (compileT enc Q p) (compileT enc Q q)

/-- The compiled test over the tokens, with the law that a flagged holder exists. -/
def compileF (enc : ℕ → ℕ) (P : Pres) (K : ℕ) (φ : SF) : Lf :=
  .and (compileT enc (tokP P K) φ) (coupleC enc (tokP P K) φ.feats)

variable {P : Pres} {K : ℕ} {G H : Comp} {w : LVal}

theorem _root_.Cascade.Form.LeafClaim.FlagTranslation.SF.names_of_same :
    ∀ φ : SF, ∀ t ∈ φ.sames, ∀ x ∈ [t.2.1, t.2.2], x ∈ φ.names
  | .same _ _ _, t, h, x, hx => by simp only [SF.sames, List.mem_singleton] at h; subst h; exact hx
  | .not p, t, h, x, hx => names_of_same p t h x hx
  | .and p q, t, h, x, hx | .or p q, t, h, x, hx => (List.mem_append.1 h).elim
      (fun h => List.mem_append_left _ (names_of_same p t h x hx))
      (fun h => List.mem_append_right _ (names_of_same q t h x hx))

theorem _root_.Cascade.Form.LeafClaim.FlagTranslation.SF.names_of_co : ∀ φ : SF, ∀ t ∈ φ.cos, t.2.2 ∈ φ.names
  | .co _ _ _, t, h => by simp only [SF.cos, List.mem_singleton] at h; subst h; simp [SF.names]
  | .not p, t, h => names_of_co p t h
  | .and p q, t, h | .or p q, t, h => (List.mem_append.1 h).elim
      (fun h => List.mem_append_left _ (names_of_co p t h)) (fun h => List.mem_append_right _ (names_of_co q t h))

/-! ## The extended presentation -/

theorem red_tok (r i : ℕ) : red P (tok P r i) = r := by simp [red, tok]

theorem red_old {o : ℕ} (h : o ∈ P.refs) : red P o = o := if_pos (P.lt_hub h)

theorem mem_toks {t r : ℕ} : (t, r) ∈ toks P K ↔ r ∈ P.openI ∧ ∃ i < K, t = tok P r i := by
  simp only [toks, List.mem_flatMap, List.mem_dedup, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, i, hi, rfl, rfl⟩; exact ⟨hr, i, hi, rfl⟩
  · rintro ⟨hr, i, hi, rfl⟩; exact ⟨r, hr, i, hi, rfl, rfl⟩

theorem mem_refs {o : ℕ} : o ∈ (tokP P K).refs ↔ o ∈ P.refs ∨ ∃ r, (o, r) ∈ toks P K := by simp [tokP]

theorem tok_fresh {t r : ℕ} (h : (t, r) ∈ toks P K) : t ∉ P.refs := by
  obtain ⟨-, i, -, rfl⟩ := mem_toks.1 h
  exact fun h => absurd (P.lt_hub h) (by simp [tok])

theorem red_of_mem {t r : ℕ} (h : (t, r) ∈ toks P K) : red P t = r := by
  obtain ⟨-, i, -, rfl⟩ := mem_toks.1 h; exact red_tok r i

theorem parentOf_old {x : ℕ} (hx : x ∈ P.refs) :
    (tokP P K).parentOf x = P.parentOf x := by
  have : (toks P K).find? (fun p => p.1 == x) = none :=
    List.find?_eq_none.2 fun p hp e => tok_fresh (K := K) hp (beq_iff_eq.1 e ▸ hx)
  simp [parentOf, tokP, List.find?_append, this]

theorem parentOf_tok (hm : P.mentionsOK = true) {t r : ℕ} (h : (t, r) ∈ toks P K) :
    (tokP P K).parentOf t = some r := by
  have h1 : P.parent.find? (fun p => p.1 == t) = none :=
    List.find?_eq_none.2 fun p hp e => tok_fresh h (beq_iff_eq.1 e ▸ (mentions_parent hm hp).1)
  obtain ⟨⟨t', r'⟩, h2⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := fun p : ℕ × ℕ => p.1 == t).2 ⟨_, h, by simp⟩)
  have h3 : t' = t := by simpa using List.find?_some h2
  subst h3
  have := (red_of_mem (List.mem_of_find?_eq_some h2)).symm.trans (red_of_mem h)
  simp [parentOf, tokP, List.find?_append, h1, h2, this]

theorem ups_old (hw : P.wellDeclared = true) {o : ℕ} (ho : o ∈ P.refs) {k : ℕ} (hk : P.refs.length ≤ k) :
    (tokP P K).upsF k o = P.ups o := by
  have ht := P.wellDeclared_term hw
  simp only [term, List.all_eq_true] at ht
  have e := P.upsF_stable _ o (ht o ho) k hk
  rw [upsF_congr P, e, Pres.ups]
  intro x hx
  rw [e] at hx
  exact parentOf_old (P.struct_up (P.wellDeclared_struct hw) ho hx).1

theorem ups_tok (hw : P.wellDeclared = true) {t r : ℕ} (h : (t, r) ∈ toks P K) :
    (tokP P K).ups t = t :: P.ups r := by
  have hm := P.wellDeclared_mentions hw
  obtain ⟨n, hn⟩ : ∃ n, (toks P K).length = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_of_mem h)).symm⟩
  have : (tokP P K).refs.length = (P.refs.length + n) + 1 := by simp [tokP, hn, Nat.add_assoc]
  rw [Pres.ups, this]
  simp only [upsF, parentOf_tok hm h, ups_old hw (mentions_openI hm (mem_toks.1 h).1) (Nat.le_add_right _ n)]

theorem mem_ups (hw : P.wellDeclared = true) {o x : ℕ} (ho : o ∈ (tokP P K).refs) (hx : x ∈ P.refs) :
    x ∈ (tokP P K).ups o ↔ x ∈ P.ups (red P o) := by
  rcases mem_refs.1 ho with ho | ⟨r, ho⟩
  · rw [red_old ho, Pres.ups, ups_old hw ho (by simp [tokP])]
  · rw [red_of_mem ho, ups_tok hw ho, List.mem_cons, or_iff_right]
    rintro rfl; exact tok_fresh ho hx

theorem tokP_struct (hw : P.wellDeclared = true) (K : ℕ) : (tokP P K).struct = true := by
  have hs := P.wellDeclared_struct hw
  have hm := P.wellDeclared_mentions hw
  have old : ∀ o ∈ P.refs, (tokP P K).ups o = P.ups o := fun o ho => ups_old hw ho (by simp [tokP])
  simp only [struct, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true]
  have key : ∀ o ∈ P.refs, ∀ x ∈ P.ups o, (x ∈ (tokP P K).refs ∧ ∀ y ∈ (tokP P K).ups x, y ∈ P.ups o) ∧
      (x = o ∨ ∃ c ∈ P.ups o, (tokP P K).parentOf c = some x) := by
    intro o ho x hx
    obtain ⟨h1, h2, h3⟩ := P.struct_up hs ho hx
    refine ⟨⟨mem_refs.2 (.inl h1), old x h1 ▸ h2⟩, h3.imp_right fun ⟨c, hc, e⟩ => ⟨c, hc, ?_⟩⟩
    rw [parentOf_old (P.struct_up hs ho hc).1, e]
  intro o ho x hx
  rcases mem_refs.1 ho with ho | ⟨r, ho⟩
  · rw [old o ho] at hx ⊢; exact key o ho x hx
  · have hr := mentions_openI hm (mem_toks.1 ho).1
    rw [ups_tok hw ho] at hx ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨⟨mem_refs.2 (.inr ⟨r, ho⟩), by rw [ups_tok hw ho]; exact fun _ h => h⟩, .inl rfl⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := key r hr x hx
      refine ⟨⟨h1, fun y hy => List.mem_cons_of_mem _ (h2 y hy)⟩, .inr ?_⟩
      rcases h3 with rfl | ⟨c, hc, e⟩
      · exact ⟨o, List.mem_cons_self, parentOf_tok hm ho⟩
      · exact ⟨c, List.mem_cons_of_mem _ hc, e⟩

theorem lic_red (hw : P.wellDeclared = true) {oa oc : Option ℕ} (ha : ∀ o, oa = some o → o ∈ (tokP P K).refs)
    (hc : ∀ o, oc = some o → o ∈ (tokP P K).refs) :
    (tokP P K).lic oa oc = P.lic (oa.map (red P)) (oc.map (red P)) := by
  have hm := P.wellDeclared_mentions hw
  have u : ∀ {oa : Option ℕ}, (∀ o, oa = some o → o ∈ (tokP P K).refs) → ∀ {x}, x ∈ P.refs →
      (x ∈ (tokP P K).upsO oa ↔ x ∈ P.upsO (oa.map (red P))) := by
    intro oa h x hx
    cases oa with
    | none => exact Iff.rfl
    | some o => exact mem_ups hw (h o rfl) hx
  have u' : ∀ {d x}, d ∈ P.refs → x ∈ P.refs → (x ∈ (tokP P K).ups d ↔ x ∈ P.ups d) := fun hd hx => by
    rw [mem_ups hw (mem_refs.2 (.inl hd)) hx, red_old hd]
  rw [Bool.eq_iff_iff, lic_iff, lic_iff]
  refine and_congr (not_congr (exists_congr fun e => and_congr_right fun he => ?_))
    (forall₂_congr fun x hx => or_congr ?_ (exists_congr fun d => and_congr_right fun hd => ?_))
  · have h := mentions_edge hm (Or.inr (Or.inr he)); exact and_congr (u ha h.1) (u hc h.2)
  · have h := mentions_closedB hm hx; exact iff_congr (u ha h) (u hc h)
  · have h := mentions_edge hm (Or.inr (Or.inl hd))
    have hx := mentions_closedB hm hx
    exact and_congr (u ha h.1) (and_congr (u hc h.2) (not_congr (iff_congr (u' h.1 hx) (u' h.2 hx))))

theorem hasChild_iff {o : ℕ} (ho : o ∉ P.openI) :
    (tokP P K).hasChild o = P.hasChild o := by
  have : (toks P K).any (fun p => p.2 == o) = false := List.any_eq_false.2 fun p hp e =>
    ho (beq_iff_eq.1 e ▸ (mem_toks (t := p.1).1 hp).1)
  simp [hasChild, tokP, List.any_append, this]

theorem isPoint_tok (hm : P.mentionsOK = true) {t r : ℕ} (h : (t, r) ∈ toks P K) : (tokP P K).isPoint t = true := by
  have ht : t ∉ P.openI := fun e => tok_fresh h (mentions_openI hm e)
  have hc : P.hasChild t = false := List.any_eq_false.2 fun p hp e =>
    tok_fresh h (beq_iff_eq.1 e ▸ (mentions_parent hm hp).2)
  have h1 : t ∈ (tokP P K).refs := mem_refs.2 (.inr ⟨r, h⟩)
  have h2 : t ∉ (tokP P K).openI := ht
  simp [isPoint, h1, h2, hasChild_iff ht, hc]

theorem kind_old {o : ℕ} (ho : o ∈ P.refs) :
    (tokP P K).isHolder o = P.isHolder o ∧ (tokP P K).isPoint o = P.isPoint o := by
  have h1 : o ∈ (tokP P K).refs := mem_refs.2 (.inl ho)
  by_cases h : o ∈ P.openI
  · have h2 : o ∈ (tokP P K).openI := h
    simp [isHolder, isPoint, h, h1, h2, ho]
  · have h2 : o ∉ (tokP P K).openI := h
    simp [isHolder, isPoint, h, h1, h2, ho, hasChild_iff h]

/-! ## Forgetting which token owns a leaf -/

/-- `G` is `H` with each token's leaf returned to the token's holder. -/
structure Reduct (P : Pres) (K : ℕ) (H G : Comp) : Prop where
  leaves : H.leaves = G.leaves
  edges : H.E = G.E
  refs : ∀ a ∈ G.leaves, ∀ o, H.owner a = some o → o ∈ (tokP P K).refs
  owner : ∀ a ∈ G.leaves, (H.owner a).map (red P) = G.owner a

theorem Reduct.den (hw : P.wellDeclared = true) (h : Reduct P K H G) {a x : ℕ} (ha : a ∈ G.leaves)
    (hx : x ∈ P.refs) : (tokP P K).den H x a ↔ P.den G x a := by
  simp only [Pres.den, ← h.owner a ha, Option.map_eq_some_iff]
  constructor
  · rintro ⟨o, ho, h'⟩; exact ⟨_, ⟨o, ho, rfl⟩, (mem_ups hw (h.refs a ha o ho) hx).1 h'⟩
  · rintro ⟨_, ⟨o, ho, rfl⟩, h'⟩; exact ⟨o, ho, (mem_ups hw (h.refs a ha o ho) hx).2 h'⟩

theorem Reduct.completes_iff (hw : P.wellDeclared = true) (h : Reduct P K H G)
    (ht : ∀ a ∈ G.leaves, ∀ o r, H.owner a = some o → (o, r) ∈ toks P K → a = o) :
    (tokP P K).Completes H ↔ P.Completes G := by
  have hm := P.wellDeclared_mentions hw
  have lic : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves →
      (tokP P K).lic (H.owner e.1) (H.owner e.2) = P.lic (G.owner e.1) (G.owner e.2) := fun e _ hl => by
    rw [lic_red hw (h.refs _ hl.1) (h.refs _ hl.2), h.owner _ hl.1, h.owner _ hl.2]
  constructor
  · intro hH
    have hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves := fun e he => h.leaves ▸ hH.edges e (h.edges ▸ he)
    refine ⟨hE, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
    · rw [← h.owner a ha, Option.map_eq_some_iff] at ho
      obtain ⟨o, ho, rfl⟩ := ho
      have := hH.own a (h.leaves ▸ ha) o ho
      rcases mem_refs.1 (h.refs a ha o ho) with hr | ⟨r, hr⟩
      · rwa [(kind_old hr).1, (kind_old hr).2, ← red_old hr] at this
      · have hr' := (mem_toks.1 hr).1
        rw [red_of_mem hr]
        exact ⟨by simp [isHolder, hr', mentions_openI hm hr'], fun hp => by simp [isPoint, hr'] at hp⟩
    · obtain ⟨a, ha, hd⟩ := hH.pres x (mem_refs.2 (.inl hx)) (by
        simp only [tokP, List.mem_append, List.mem_map, not_or]
        exact ⟨hu, fun ⟨p, hp, e⟩ => tok_fresh (t := p.1) hp (e.symm ▸ hx)⟩)
      rw [h.leaves] at ha
      exact ⟨a, ha, (h.den hw ha hx).1 hd⟩
    · rw [← lic e he (hE e he)]; exact hH.lic e (h.edges ▸ he)
    · obtain ⟨f, hf, h1, h2⟩ := hH.kn e he
      rw [h.edges] at hf
      have hr := mentions_edge hm (Or.inl he)
      exact ⟨f, hf, (h.den hw (hE f hf).1 hr.1).1 h1, (h.den hw (hE f hf).2 hr.2).1 h2⟩
  · intro hG
    refine ⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
    · rw [h.leaves]; exact hG.edges e (h.edges ▸ he)
    · rw [h.leaves] at ha
      rcases mem_refs.1 (h.refs a ha o ho) with hr | ⟨r, hr⟩
      · rw [(kind_old hr).1, (kind_old hr).2]
        exact hG.own a ha o (by rw [← h.owner a ha, ho, Option.map_some, red_old hr])
      · exact ⟨isHolder_of_isPoint _ (isPoint_tok hm hr), fun _ => ht a ha o r ho hr⟩
    · simp only [tokP, List.mem_append, not_or] at hx hu
      obtain ⟨a, ha, hd⟩ := hG.pres x (hx.resolve_right hu.2) hu.1
      exact ⟨a, h.leaves ▸ ha, (h.den hw ha (hx.resolve_right hu.2)).2 hd⟩
    · rw [h.edges] at he; rw [lic e he (hG.edges e he)]; exact hG.lic e he
    · obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
      have hr := mentions_edge hm (Or.inl he)
      exact ⟨f, h.edges ▸ hf, (h.den hw (hG.edges f hf).1 hr.1).2 h1, (h.den hw (hG.edges f hf).2 hr.2).2 h2⟩

theorem Reduct.holds_iff (hw : P.wellDeclared = true) (h : Reduct P K H G) (hG : P.Completes G) (w : LVal) :
    ∀ χ : SF, (∀ x ∈ χ.names, x ∈ P.refs) → (χ.holds (tokP P K) H w ↔ χ.holds P G w) := by
  intro χ hn
  have hH : ∀ e ∈ H.E, e.1 ∈ H.leaves ∧ e.2 ∈ H.leaves := by rw [h.edges, h.leaves]; exact hG.edges
  have C : PortionCover (tokP P K) P P.refs H G id := by
    refine ⟨hH, fun b hb => h.leaves ▸ hb, fun a ha => ⟨a, h.leaves ▸ ha, rfl⟩,
      fun x hx b hb => h.den hw (h.leaves ▸ hb) hx, fun e he => h.edges ▸ he, fun _ _ a he => ⟨a, rfl, h.edges ▸ he⟩⟩
  exact (toQF_holds (fun e he => (hH e he).2) χ).symm.trans
    ((C.holds hG.edges w _ fun x hx => hn x (toQF_names χ x hx)).trans (toQF_holds (fun e he => (hG.edges e he).2) χ))

theorem rename_cover {ρ ι : ℕ → ℕ} (V : List ℕ) (hG : P.Completes G) (h : RenameOK P G ρ ι) :
    PortionCover P P V (rename ρ ι G) G ι := by
  refine ⟨(rename_completes hG h).edges, fun b hb => ?_, fun a ha => ⟨ρ a, List.mem_map_of_mem ha, h.inv a ha⟩,
    fun x _ b hb => ?_, fun e he => ?_, fun b hb a he => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb; rwa [h.inv a ha]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb; rw [h.inv a ha]; exact den_rename h ha
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    simpa [h.inv _ (hG.edges f hf).1, h.inv _ (hG.edges f hf).2] using hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    rw [h.inv c hc] at he
    exact ⟨ρ a, h.inv a (hG.edges _ he).1, List.mem_map.2 ⟨_, he, rfl⟩⟩

theorem holds_rename {ρ ι : ℕ → ℕ} (hG : P.Completes G) (h : RenameOK P G ρ ι) (w : LVal) (χ : SF) :
    χ.holds P (rename ρ ι G) (fun a b => w a (ι b)) ↔ χ.holds P G w :=
  (toQF_holds (fun e he => ((rename_completes hG h).edges e he).2) χ).symm.trans
    (((rename_cover _ hG h).holds hG.edges w _ fun _ h => h).trans (toQF_holds (fun e he => (hG.edges e he).2) χ))

/-! ## The compilation -/

theorem compileT_iff {Q : Pres} (hs : Q.struct = true) (hG : Q.Completes G) {enc : ℕ → ℕ} {Φ : SF} {v v₀ : Val}
    (hv : ∀ a ∈ Φ.feats, ∀ h, v.attr (enc a) h = v₀.attr a h)
    (h1 : ∀ t ∈ Φ.sames, t.1 ≠ [] → Flagged Q v₀ (codeS Φ t) t.2.2 → (siteLfL id Q t.1 t.2.1 t.2.2).holds Q G v₀)
    (h2 : ∀ t ∈ Φ.cos, t.1 ≠ t.2.1 → Flagged Q v₀ (codeC Φ t) t.2.2 → (coLf id Q t.1 t.2.1 t.2.2).holds Q G v₀) :
    ∀ χ, Φ.Within χ → ((compileT enc Q χ).holds Q G v ↔ (cF0 Q Φ χ).holds Q G v₀) := by
  have fl : ∀ c x, (Lf.disj ((opensBelow Q x).map fun h => .atom (.attr c h))).holds Q G v₀ ↔ Flagged Q v₀ c x := by
    intro c x; simp [Lf.holds_disj, Lf.holds, AHolds, mem_opensBelow, Flagged, and_assoc]
  have sup : ∀ a ∈ Φ.feats, ∀ x, (supC enc Q a x).holds Q G v ↔ (supC id Q a x).holds Q G v₀ := by
    intro a ha x; simp only [supC_iff, hv a ha, id]
  intro χ
  induction χ with
  | tt | ff | route | ex => exact fun _ => Iff.rfl
  | some a x => exact fun h => sup a (h.2.2 (by simp [SF.feats])) x
  | same as s r =>
    intro h
    by_cases e : as = []
    · simp only [compileT, cF0, e, if_true]; exact Iff.rfl
    · have ht := h.1 (show (as, s, r) ∈ (SF.same as s r).sames by simp [SF.sames])
      simp only [compileT, cF0, e, if_false, Lf.holds, fl]
      rw [or_iff_left_of_imp (h1 (as, s, r) ht e), siteLfL_iff hs hG, siteLfL_iff hs hG]
      refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun a ha => ?_
      rw [hv a (SF.feats_of_same Φ _ ht a ha), id]
  | co a b x =>
    intro h
    by_cases e : a = b
    · simpa [compileT, cF0, e] using sup b (h.2.2 (by simp [SF.feats])) x
    · have ht := h.2.1 (show (a, b, x) ∈ (SF.co a b x).cos by simp [SF.cos])
      have hf := SF.feats_of_co Φ _ ht
      simp only [compileT, cF0, e, if_false, Lf.holds, fl]
      rw [or_iff_left_of_imp (h2 (a, b, x) ht e), coLf_iff hs hG, coLf_iff hs hG]
      simp only [hv a hf.1, hv b hf.2, id]
  | not p ih => exact fun h => not_congr (ih h)
  | and p q ih ih' | or p q ih ih' =>
    intro h
    simp only [SF.Within, SF.sames, SF.cos, SF.feats, List.append_subset] at h
    first
    | exact and_congr (ih ⟨h.1.1, h.2.1.1, h.2.2.1⟩) (ih' ⟨h.1.2, h.2.1.2, h.2.2.2⟩)
    | exact or_congr (ih ⟨h.1.1, h.2.1.1, h.2.2.1⟩) (ih' ⟨h.1.2, h.2.1.2, h.2.2.2⟩)

theorem exists_tokens (hw : P.wellDeclared = true) (hG : P.Completes G) (w : LVal) (W : List ℕ) (hW : W.length ≤ K) :
    ∃ H u, ∃ ρ : ℕ → ℕ, (tokP P K).Completes H ∧
      (∀ χ : SF, (∀ x ∈ χ.names, x ∈ P.refs) → (χ.holds (tokP P K) H u ↔ χ.holds P G w)) ∧
      (∀ e ∈ G.E, (ρ e.1, ρ e.2) ∈ H.E) ∧ (∀ a l, l ∈ G.leaves → u a (ρ l) = w a l) ∧
      ∀ l ∈ G.leaves, ρ l ∈ H.leaves ∧ (∀ x ∈ P.refs, (tokP P K).den H x (ρ l) ↔ P.den G x l) ∧
        (l ∈ W → G.owner l ≠ none → (tokP P K).isPoint (ρ l) = true ∧ H.owner (ρ l) = some (ρ l)) := by
  classical
  have hm := P.wellDeclared_mentions hw
  let Q := tokP P K
  let ρ : ℕ → ℕ := fun l => match G.owner l with
    | some o => if P.isPoint o = true then l else if l ∈ W then tok P o (W.idxOf l) else Q.hub + l
    | none => Q.hub + l
  -- the three kinds of renamed leaf
  have kinds : ∀ l ∈ G.leaves, (G.owner l = some l ∧ P.isPoint l = true ∧ l ∈ P.refs ∧ ρ l = l) ∨
      (l ∈ W ∧ ∃ o, G.owner l = some o ∧ P.isPoint o = false ∧ (ρ l, o) ∈ toks P K ∧ ρ l = tok P o (W.idxOf l)) ∨
      (ρ l = Q.hub + l ∧ (l ∈ W → G.owner l = none) ∧ ∀ o, G.owner l = some o → P.isPoint o = false) := by
    intro l hl
    cases ho : G.owner l with
    | none => exact .inr (.inr ⟨by simp [ρ, ho], fun _ => rfl, by simp⟩)
    | some o =>
      obtain ⟨hh, hp'⟩ := hG.own l hl o ho
      cases hp : P.isPoint o
      · by_cases hlW : l ∈ W
        · have e : ρ l = tok P o (W.idxOf l) := by simp [ρ, ho, hp, hlW]
          exact .inr (.inl ⟨hlW, o, rfl, hp, mem_toks.2 ⟨openI_of_holder hh hp, _,
            (List.idxOf_lt_length_of_mem hlW).trans_le hW, e⟩, e⟩)
        · exact .inr (.inr ⟨by simp [ρ, ho, hp, hlW], fun h => absurd h hlW, by simp [hp]⟩)
      · obtain rfl := hp' hp
        exact .inl ⟨rfl, hp, P.mem_refs_of_isHolder hh, by simp [ρ, ho, hp]⟩
  have low : ∀ {t r}, (t, r) ∈ toks P K → t < Q.hub := fun h => Q.lt_hub (mem_refs.2 (.inr ⟨_, h⟩))
  have low' : ∀ {t}, t ∈ P.refs → t < Q.hub := fun h => Q.lt_hub (mem_refs.2 (.inl h))
  have inj : Set.InjOn ρ {l | l ∈ G.leaves} := by
    intro a ha b hb e
    rcases kinds a ha with ⟨-, -, a1, a2⟩ | ⟨a0, o, -, -, a1, a2⟩ | ⟨a1, -⟩ <;>
      rcases kinds b hb with ⟨-, -, b1, b2⟩ | ⟨b0, o', -, -, b1, b2⟩ | ⟨b1', -⟩
    · exact a2.symm.trans (e.trans b2)
    · exact absurd (e ▸ a2.symm ▸ a1 : ρ b ∈ P.refs) (tok_fresh b1)
    · have := low' a1; omega
    · exact absurd (e.symm ▸ b2.symm ▸ b1 : ρ a ∈ P.refs) (tok_fresh a1)
    · have := (a2.symm.trans (e.trans b2))
      simp only [tok, Nat.add_left_cancel_iff, Nat.pair_eq_pair] at this
      exact (List.idxOf_inj a0).1 this.2
    · have := low a1; omega
    · have := low' b1; omega
    · have := low b1; omega
    · omega
  let ι := Function.invFunOn ρ {l | l ∈ G.leaves}
  have hι : ∀ a ∈ G.leaves, ι (ρ a) = a := inj.leftInvOn_invFunOn
  have ok : RenameOK P G ρ ι := ⟨hι, fun a ha o ho hp => by
    rcases kinds a ha with ⟨-, -, -, h⟩ | ⟨-, o', ho', hp', -⟩ | ⟨-, -, h⟩
    · exact h
    · simp_all
    · simp [h o ho] at hp⟩
  let H : Comp := { rename ρ ι G with
    owner := fun b => if ∃ r, (b, r) ∈ toks P K then some b else G.owner (ι b) }
  have oH : ∀ l ∈ G.leaves, (∃ r, G.owner l = some r ∧ (ρ l, r) ∈ toks P K ∧ H.owner (ρ l) = some (ρ l)) ∨
      ((¬ ∃ r, (ρ l, r) ∈ toks P K) ∧ H.owner (ρ l) = G.owner l ∧
        (l ∈ W → G.owner l ≠ none → P.isPoint (ρ l) = true ∧ G.owner l = some (ρ l) ∧ ρ l ∈ P.refs)) := by
    intro l hl
    rcases kinds l hl with ⟨h1, h2, h3, h4⟩ | ⟨-, o, h1, -, h2, -⟩ | ⟨h1, h2, -⟩
    · have hn : ¬ ∃ r, (ρ l, r) ∈ toks P K := fun ⟨r, h⟩ => tok_fresh h (h4.symm ▸ h3)
      exact .inr ⟨hn, by simp only [H, if_neg hn, hι l hl], fun _ _ => by rw [h4]; exact ⟨h2, h1, h3⟩⟩
    · exact .inl ⟨o, h1, h2, if_pos ⟨o, h2⟩⟩
    · have hn : ¬ ∃ r, (ρ l, r) ∈ toks P K := fun ⟨r, h⟩ => by have := low h; omega
      exact .inr ⟨hn, by simp only [H, if_neg hn, hι l hl], fun h h' => absurd (h2 h) h'⟩
  have old : ∀ l ∈ G.leaves, ∀ o, G.owner l = some o → o ∈ P.refs := fun l hl o ho =>
    P.mem_refs_of_isHolder (hG.own l hl o ho).1
  have rd : Reduct P K H (rename ρ ι G) := by
    refine ⟨rfl, rfl, fun b hb o ho => ?_, fun b hb => ?_⟩ <;> obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
    · rcases oH l hl with ⟨r, h1, h2, h3⟩ | ⟨-, h, -⟩
      · obtain rfl := Option.some.inj (h3.symm.trans ho); exact mem_refs.2 (.inr ⟨r, h2⟩)
      · exact mem_refs.2 (.inl (old l hl o (h ▸ ho)))
    · change _ = G.owner (ι (ρ l))
      rw [hι l hl]
      rcases oH l hl with ⟨r, h1, h2, h3⟩ | ⟨-, h, -⟩
      · rw [h3, h1, Option.map_some, red_of_mem h2]
      · rw [h]
        cases ho : G.owner l with
        | none => rfl
        | some o => rw [Option.map_some, red_old (old l hl o ho)]
  have hR := rename_completes hG ok
  refine ⟨H, fun a b => w a (ι b), ρ, (rd.completes_iff hw fun b hb o r ho hr => ?_).2 hR, fun χ hχ =>
    (rd.holds_iff hw hR _ χ hχ).trans (holds_rename hG ok w χ), fun e he => List.mem_map.2 ⟨e, he, rfl⟩,
    fun a l hl => by simp only [hι l hl], fun l hl => ⟨List.mem_map.2 ⟨l, hl, rfl⟩, fun x hx =>
      (rd.den hw (List.mem_map.2 ⟨l, hl, rfl⟩) hx).trans (den_rename ok hl), fun hlW hn => ?_⟩⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
    rcases oH l hl with ⟨r, h1, h2, h3⟩ | ⟨-, h, -⟩
    · exact Option.some.inj (h3.symm.trans ho)
    · exact absurd (old l hl o (h ▸ ho)) (tok_fresh hr)
  · rcases oH l hl with ⟨r, h1, h2, h3⟩ | ⟨-, h, h'⟩
    · exact ⟨isPoint_tok hm h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := h' hlW hn
      exact ⟨(kind_old h3).2.trans h1, h.trans h2⟩

theorem compile_iff (hw : P.wellDeclared = true) {φ : SF} (hφ : SF.oldB P φ = true) {enc : ℕ → ℕ}
    (he : Function.Injective enc) (hK : φ.sites ≤ K) :
    (∃ G w, P.Completes G ∧ φ.holds P G w) ↔
      ∃ H v, (tokP P K).Completes H ∧ (compileF enc P K φ).holds (tokP P K) H v := by
  classical
  have hs := tokP_struct hw K
  have hn : ∀ x ∈ φ.names, x ∈ P.refs := by simpa [SF.oldB] using hφ
  have self : φ.Within φ := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  constructor
  · rintro ⟨G, w, hG, h⟩
    -- one witness for each true co-witness atom
    let W₁ := φ.sames.filterMap fun t => if h : SameSiteL P G w t.1 t.2.1 t.2.2 then some h.choose.2 else none
    let W₂ := φ.cos.filterMap fun t => if h : CoSup P G w t.1 t.2.1 t.2.2 then some h.choose else none
    obtain ⟨H, u, ρ, hH, hu, hE, hw', hl⟩ := exists_tokens (K := K) hw hG w (W₁ ++ W₂) (by
      rw [List.length_append]
      exact (Nat.add_le_add (List.length_filterMap_le ..) (List.length_filterMap_le ..)).trans hK)
    obtain ⟨v₀, hv₀, ev⟩ := encode hs hH u φ
    have at0 : ∀ a ∈ φ.feats, ∀ l ∈ H.leaves, (tokP P K).isPoint l = true → H.owner l = some l → u a l = true →
        v₀.attr a l = true := by
      intro a ha l hl hp ho hua
      obtain ⟨o, hh, hx, h⟩ := supC_iff.1 ((ev (.some a l) ⟨by simp [SF.sames], by simp [SF.cos],
        by simpa [SF.feats] using ha⟩).2 ⟨l, hl, ⟨l, ho, Pres.self_mem_ups _ l⟩, hua⟩)
      exact Pres.point_bottom _ hs (Pres.mem_refs_of_isHolder _ hh) hx hp ▸ h
    refine ⟨H, { val0 with attr := fun c h => decide (∃ a, enc a = c ∧ v₀.attr a h = true) }, hH, ?_, ?_⟩
    · refine (compileT_iff hs hH (v₀ := v₀) (fun a _ h => ?_) (fun t ht h1 hf => ?_) (fun t ht h1 hf => ?_) φ self).2
        ((ev φ self).2 ((hu φ hn).2 h))
      · simp [he.eq_iff]
      · have hG' : SameSiteL P G w t.1 t.2.1 t.2.2 := by
          refine (hu (.same t.1 t.2.1 t.2.2) (fun x hx => hn x (SF.names_of_same φ t ht x ?_))).1
            ((ev (.same t.1 t.2.1 t.2.2) ⟨?_, by simp [SF.cos], ?_⟩).1 ?_)
          · simpa [SF.names] using hx
          · simpa [SF.sames] using ht
          · exact SF.feats_of_same φ t ht
          · simp only [cF0, h1, if_false, Lf.holds]
            right
            obtain ⟨h, hh, hx, ho, hv⟩ := hf
            exact (Lf.holds_disj _).2 ⟨_, List.mem_map.2 ⟨h, mem_opensBelow.2 ⟨hh, hx, ho⟩, rfl⟩, hv⟩
        have hW : hG'.choose.2 ∈ W₁ ++ W₂ :=
          List.mem_append_left _ (List.mem_filterMap.2 ⟨t, ht, dif_pos hG'⟩)
        obtain ⟨hf, d1, d2, hw''⟩ := hG'.choose_spec
        obtain ⟨l1, l2⟩ := hG.edges _ hf
        obtain ⟨o, ho, -⟩ := id d2
        have hr := SF.names_of_same φ t ht
        obtain ⟨m, dm, pt⟩ := hl _ l2
        obtain ⟨p1, p2⟩ := pt hW (by simp [ho])
        obtain ⟨o', ho', hx⟩ := (dm _ (hn _ (hr t.2.2 (by simp)))).2 d2
        obtain rfl := Option.some.inj (p2.symm.trans ho')
        exact (siteLfL_iff hs hH).2 ⟨_, hE _ hf, ((hl _ l1).2.1 _ (hn _ (hr t.2.1 (by simp)))).2 d1, p1, p2, hx,
          fun a ha => at0 a (SF.feats_of_same φ t ht a ha) _ m p1 p2 ((hw' a _ l2).trans (hw'' a ha))⟩
      · have hG' : CoSup P G w t.1 t.2.1 t.2.2 := by
          refine (hu (.co t.1 t.2.1 t.2.2) (fun x hx => hn x ?_)).1
            ((ev (.co t.1 t.2.1 t.2.2) ⟨by simp [SF.sames], ?_, ?_⟩).1 ?_)
          · obtain rfl : x = t.2.2 := by simpa [SF.names] using hx
            exact SF.names_of_co φ t ht
          · simpa [SF.cos] using ht
          · simpa [SF.feats] using SF.feats_of_co φ t ht
          · simp only [cF0, h1, if_false, Lf.holds]
            right
            obtain ⟨h, hh, hx, ho, hv⟩ := hf
            exact (Lf.holds_disj _).2 ⟨_, List.mem_map.2 ⟨h, mem_opensBelow.2 ⟨hh, hx, ho⟩, rfl⟩, hv⟩
        have hW : hG'.choose ∈ W₁ ++ W₂ :=
          List.mem_append_right _ (List.mem_filterMap.2 ⟨t, ht, dif_pos hG'⟩)
        obtain ⟨l2, d2, hw1, hw2⟩ := hG'.choose_spec
        obtain ⟨o, ho, -⟩ := id d2
        obtain ⟨m, dm, pt⟩ := hl _ l2
        obtain ⟨p1, p2⟩ := pt hW (by simp [ho])
        obtain ⟨o', ho', hx⟩ := (dm _ (hn _ (SF.names_of_co φ t ht))).2 d2
        obtain rfl := Option.some.inj (p2.symm.trans ho')
        have hf := SF.feats_of_co φ t ht
        exact (coLf_iff hs hH).2 ⟨_, m, p1, p2, hx, at0 _ hf.1 _ m p1 p2 ((hw' _ _ l2).trans hw1),
          at0 _ hf.2 _ m p1 p2 ((hw' _ _ l2).trans hw2)⟩
    · refine coupleC_iff.2 fun h hh a ha hv => coupleC_iff.1 hv₀.2 h hh a ha ?_
      simpa [he.eq_iff] using hv
  · rintro ⟨H, v, hH, h, hc⟩
    let v₀ : Val := { val0 with attr := fun c h => decide (c < B φ) && v.attr (enc c) h }
    have at0 : ∀ a ∈ φ.feats, ∀ h, v.attr (enc a) h = v₀.attr a h := fun a ha h => by simp [v₀, lt_B ha]
    have nS : ∀ t h, v₀.attr (codeS φ t) h = false := fun t h => by
      have : ¬ codeS φ t < B φ := by simp only [codeS]; omega
      simp [v₀, this]
    have nC : ∀ t h, v₀.attr (codeC φ t) h = false := fun t h => by
      have : ¬ codeC φ t < B φ := by simp only [codeC]; omega
      simp [v₀, this]
    obtain ⟨H', w, hH', -, ew⟩ := decode (Φ := φ) (v := v₀) hs hH ⟨axioms0_iff.2 fun h _ _ => by simp [nS, nC],
      coupleC_iff.2 fun h hh a ha hv => coupleC_iff.1 hc h hh a ha (at0 a ha h ▸ hv)⟩ (fun t _ h _ hv => by
        simp [nS] at hv)
    have hφ' := (ew φ self).1 ((compileT_iff hs hH at0 (fun t _ _ ⟨h, _, _, _, hv⟩ => by simp [nS] at hv)
      (fun t _ _ ⟨h, _, _, _, hv⟩ => by simp [nC] at hv) φ self).1 h)
    let G : Comp := { H' with owner := fun a => (H'.owner a).map (red P) }
    have rd : Reduct P K H' G := ⟨rfl, rfl, fun a ha o ho => Pres.mem_refs_of_isHolder _ (hH'.own a ha o ho).1,
      fun _ _ => rfl⟩
    have hG := (rd.completes_iff hw fun a ha o r ho hr =>
      (hH'.own a ha o ho).2 (isPoint_tok (P.wellDeclared_mentions hw) hr)).1 hH'
    exact ⟨G, w, hG, (rd.holds_iff hw hG w φ hn).1 hφ'⟩

theorem tokens_kept_across_closure :
    (¬ ∃ G w, ({ OneHolder.P with openI := [] } : Pres).Completes G ∧
      source.holds { OneHolder.P with openI := [] } G w) ∧
    ∃ G w, ({ tokP OneHolder.P 2 with openI := [] } : Pres).Completes G ∧
      source.holds { tokP OneHolder.P 2 with openI := [] } G w := by
  constructor
  · rintro ⟨G, w, hG, ⟨a, ha, da, h0⟩, ⟨b, hb, db, h1⟩, hn⟩
    obtain ⟨rfl, -⟩ := (den_point (by decide) hG (by decide) ha).1 da
    obtain ⟨rfl, -⟩ := (den_point (by decide) hG (by decide) hb).1 db
    exact hn ⟨_, ha, da, h0, h1⟩
  · refine ⟨⟨[9, 10], some, []⟩, fun a l => l == 9 + a, (completesB_iff _ _).1 (by decide), ?_⟩
    simp only [source, SF.holds, SomeSup, CoSup, ← denB_iff]
    decide

end Cascade.Form.LeafClaim.PointTokens
