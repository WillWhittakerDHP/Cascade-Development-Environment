/-!
# ASIMath.Move — identity-preserving reconfiguration of organized present conditions (kernel)

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).  **Literal relocation** of the static,
core-only kernel of `ASI.R11.Core` (historical source `inputs/historical/R11/ASI_R11_Core.lean`,
SHA-256 `442b649e338afb2871c558609796b53bc2a7a151665ec55f4b2db2560edf324d`, lines 53–441: organizations `Gph/Derives/OrgSys`, borne conditions `Asg`, moves
`Mv/Tr`, present conditions `Pres`, `PStep`, revalidation, composition `Mv.comp/Side/tr_seq_iff`,
`seq_pstep_iff`).  Only the namespace (`ASI.R11` → `ASIMath.Move`) and this header differ from the
source text; statements and proofs are unchanged and are re-checked by the combined build, not
inherited.  R11's time part (§5, which imports R03/R09) and its interpretations are NOT relocated
here; its original standing (experimental retention, repair UNREVIEWED; identity by name; finite
discrete scope; no continuous foundation) is unchanged by this relocation.
-/

set_option autoImplicit false

namespace ASIMath.Move

/-! ## 1. Organizations: bearers, attachments, the rule shape and its guard -/

/-- A finite-special-case organization graph over a fixed world of named bearers: membership and
attachment to sites.  Attachments of non-members are not allowed (`wf`). -/
structure Gph (B Site : Type) where
  mem : B → Prop
  att : B → Site → Prop
  wf : ∀ b s, att b s → mem b

/-- **Direct derivation, finite identity-by-name special case** of Söldner–Plump Defs 2.7/2.14.
`K` (interface) sits inside both `L` and `R`; `L` is matched into the host `G`; deleted bearers
(`L` minus `K`) may carry no host attachment outside `L` (`dangling`); created material (`R` minus
`K`) is fresh for `G` (`fresh_*`); `H` is `G` minus deleted plus created.  Identities are names: no
morphism data other than inclusion is kept. -/
structure Derives {B Site : Type} (G L K R H : Gph B Site) : Prop where
  k_mem_L : ∀ b, K.mem b → L.mem b
  k_att_L : ∀ b s, K.att b s → L.att b s
  k_mem_R : ∀ b, K.mem b → R.mem b
  k_att_R : ∀ b s, K.att b s → R.att b s
  match_mem : ∀ b, L.mem b → G.mem b
  match_att : ∀ b s, L.att b s → G.att b s
  dangling : ∀ b s, L.mem b → ¬ K.mem b → G.att b s → L.att b s
  fresh_mem : ∀ b, R.mem b → ¬ K.mem b → ¬ G.mem b
  fresh_att : ∀ b s, R.att b s → ¬ K.att b s → ¬ G.att b s
  H_mem : ∀ b, H.mem b ↔ (G.mem b ∧ ¬ (L.mem b ∧ ¬ K.mem b)) ∨ (R.mem b ∧ ¬ K.mem b)
  H_att : ∀ b s, H.att b s ↔ (G.att b s ∧ ¬ (L.att b s ∧ ¬ K.att b s)) ∨ (R.att b s ∧ ¬ K.att b s)

section Derivation
variable {B Site : Type} {G L K R H : Gph B Site}

/-- **Preserved identity.** A bearer present both before and after a derivation is exactly one that
the rule did not delete: the overlap is determined by the rule, not chosen. -/
theorem Derives.overlap (d : Derives G L K R H) (b : B) :
    (G.mem b ∧ H.mem b) ↔ (G.mem b ∧ ¬ (L.mem b ∧ ¬ K.mem b)) := by
  constructor
  · rintro ⟨hG, hH⟩
    refine ⟨hG, ?_⟩
    rcases (d.H_mem b).1 hH with h | h
    · exact h.2
    · exact absurd hG (d.fresh_mem b h.1 h.2)
  · rintro ⟨hG, hn⟩
    exact ⟨hG, (d.H_mem b).2 (Or.inl ⟨hG, hn⟩)⟩

/-- **The guard is exactly what makes the result an organization.**  If the formulas for `H` hold of
a well-formed `H` (which has no attachment of a non-member), the dangling condition holds. -/
theorem dangling_necessary
    (match_mem : ∀ b, L.mem b → G.mem b)
    (fresh_mem : ∀ b, R.mem b → ¬ K.mem b → ¬ G.mem b)
    (H_mem : ∀ b, H.mem b ↔ (G.mem b ∧ ¬ (L.mem b ∧ ¬ K.mem b)) ∨ (R.mem b ∧ ¬ K.mem b))
    (H_att : ∀ b s, H.att b s ↔ (G.att b s ∧ ¬ (L.att b s ∧ ¬ K.att b s)) ∨ (R.att b s ∧ ¬ K.att b s)) :
    ∀ b s, L.mem b → ¬ K.mem b → G.att b s → L.att b s := by
  intro b s hL hK hG
  refine Classical.byContradiction fun hn => ?_
  have hHa : H.att b s := (H_att b s).2 (Or.inl ⟨hG, fun h => hn h.1⟩)
  have hHm := H.wf b s hHa
  rcases (H_mem b).1 hHm with h | h
  · exact h.2 ⟨hL, hK⟩
  · exact fresh_mem b h.1 h.2 (match_mem b hL)

end Derivation

/-- A system of organizations over a bearer world: each organization has its graph. -/
structure OrgSys (B Site : Type) where
  O : Type
  gph : O → Gph B Site

namespace OrgSys
variable {B Site : Type}
abbrev mem (OS : OrgSys B Site) (G : OS.O) (b : B) : Prop := (OS.gph G).mem b
abbrev att (OS : OrgSys B Site) (G : OS.O) (b : B) (s : Site) : Prop := (OS.gph G).att b s
end OrgSys

/-! ## 2. Borne conditions and the move: identity, frame, lawful change, supplied admission -/

/-- A borne condition on a membership: what each member bears. Stored per bearer; a bearer outside
the membership has no coordinate in this account. -/
abbrev Asg {B : Type} (St : B → Type) (m : B → Prop) : Type := ∀ b, m b → St b

section Moves
variable {B Site : Type} {OS : OrgSys B Site} {St : B → Type}

/-- Restriction of a borne condition to a smaller membership. -/
def Asg.restrict {m m' : B → Prop} (h : ∀ b, m' b → m b) (a : Asg St m) : Asg St m' :=
  fun b hb => a b (h b hb)

/-- A **move** from organization `G` to `H`: the lawful change relation `chg` of a bearer present
before and after (equality is *framed*), and the supplied admission condition `ini` of a bearer that
enters.  Both are supplied physical premises; the mathematics below says what follows from them. -/
structure Mv (OS : OrgSys B Site) (St : B → Type) (G H : OS.O) where
  chg : ∀ b, St b → St b → Prop
  ini : ∀ b, St b → Prop

/-- The frame move: every preserved bearer keeps its coordinate exactly. -/
def Mv.frame {G H : OS.O} (ini : ∀ b, St b → Prop) : Mv OS St G H := ⟨fun _ x y => x = y, ini⟩

/-- The identity move of one organization. -/
def Mv.idm {G : OS.O} : Mv OS St G G := ⟨fun _ x y => x = y, fun _ _ => True⟩

/-- The coordinate of bearer `b` is framed by `m`: no lawful change. -/
def Mv.Framed {G H : OS.O} (m : Mv OS St G H) (b : B) : Prop := ∀ x y, m.chg b x y → x = y

/-- **Transport.** `a'` is a lawful next borne condition from `a` under `m`: preserved bearers change
only as `chg` allows; entering bearers satisfy `ini`; leaving bearers are dropped. -/
def Tr {G H : OS.O} (m : Mv OS St G H) (a : Asg St (OS.mem G)) (a' : Asg St (OS.mem H)) : Prop :=
  (∀ b (hG : OS.mem G b) (hH : OS.mem H b), m.chg b (a b hG) (a' b hH)) ∧
  (∀ b (hH : OS.mem H b), ¬ OS.mem G b → m.ini b (a' b hH))

theorem tr_frame_iff {G H : OS.O} (ini : ∀ b, St b → Prop) (a : Asg St (OS.mem G))
    (a' : Asg St (OS.mem H)) :
    Tr (Mv.frame ini : Mv OS St G H) a a' ↔
      (∀ b (hG : OS.mem G b) (hH : OS.mem H b), a b hG = a' b hH) ∧
        (∀ b (hH : OS.mem H b), ¬ OS.mem G b → ini b (a' b hH)) := Iff.rfl

theorem tr_id_iff {G : OS.O} (a a' : Asg St (OS.mem G)) :
    Tr (Mv.idm : Mv OS St G G) a a' ↔ a = a' := by
  constructor
  · rintro ⟨h, _⟩
    funext b hb
    exact h b hb hb
  · intro e
    subst e
    exact ⟨fun b hG hH => rfl, fun b hH hn => absurd hH hn⟩

/-- **Existence of a lawful next borne condition.**  It exists exactly when each preserved bearer has
some lawful change available and each entering bearer has some admissible condition.  An entering
bearer with no supplied admissible condition blocks the move (no magic recovery). -/
theorem exists_tr_iff {G H : OS.O} (m : Mv OS St G H) (a : Asg St (OS.mem G)) :
    (∃ a', Tr m a a') ↔
      (∀ b (hH : OS.mem H b) (hG : OS.mem G b), ∃ y, m.chg b (a b hG) y) ∧
        (∀ b (hH : OS.mem H b), ¬ OS.mem G b → ∃ y, m.ini b y) := by
  classical
  constructor
  · rintro ⟨a', h1, h2⟩
    exact ⟨fun b hH hG => ⟨a' b hH, h1 b hG hH⟩, fun b hH hn => ⟨a' b hH, h2 b hH hn⟩⟩
  · rintro ⟨h1, h2⟩
    have key : ∀ b (hH : OS.mem H b), ∃ y : St b,
        (∀ hG : OS.mem G b, m.chg b (a b hG) y) ∧ (¬ OS.mem G b → m.ini b y) := by
      intro b hH
      by_cases hG : OS.mem G b
      · obtain ⟨y, hy⟩ := h1 b hH hG
        exact ⟨y, fun _ => hy, fun hn => absurd hG hn⟩
      · obtain ⟨y, hy⟩ := h2 b hH hG
        exact ⟨y, fun hG' => absurd hG' hG, fun _ => hy⟩
    let f : Asg St (OS.mem H) := fun b hH => Classical.choose (key b hH)
    have hf : ∀ b (hH : OS.mem H b), _ := fun b hH => Classical.choose_spec (key b hH)
    exact ⟨f, fun b hG hH => (hf b hH).1 hG, fun b hH hn => (hf b hH).2 hn⟩

/-! ## 3. Present conditions: borne part, re-formed part, joint validity, locality -/

/-- A presentation of present conditions over organizations.  `Op G` is the organization-dependent
re-formed part; `valid G a x` is joint validity of the whole `(a, x)` in `G`.  `ok G s a` is the
obligation at site `s` and `sdesc` the data a site's law reads besides its attached bearers.
`real_iff`: some re-formed part makes `(a, ·)` valid exactly when every site's obligation holds
(supplied/instance-proved: the joint relation is groupwise).  `ok_local`: a site obligation is
unchanged between organizations that agree on that site's descriptor, attached bearers, and their
borne values. -/
structure Pres (OS : OrgSys B Site) (St : B → Type) where
  Op : OS.O → Type
  valid : ∀ G : OS.O, Asg St (OS.mem G) → Op G → Prop
  Dsc : Type
  sdesc : OS.O → Site → Dsc
  ok : ∀ G : OS.O, Site → Asg St (OS.mem G) → Prop
  real_iff : ∀ (G : OS.O) (a : Asg St (OS.mem G)), (∃ x, valid G a x) ↔ ∀ s, ok G s a
  ok_local : ∀ (G H : OS.O) (s : Site) (a : Asg St (OS.mem G)) (a' : Asg St (OS.mem H)),
    sdesc G s = sdesc H s → (∀ b, OS.att G b s ↔ OS.att H b s) →
    (∀ b (hG : OS.mem G b) (hH : OS.mem H b), OS.att G b s → a b hG = a' b hH) →
    (ok G s a ↔ ok H s a')

variable (P : Pres OS St)

/-- The borne condition `a` of `G` can be completed to a valid joint present condition. -/
def Realizable (G : OS.O) (a : Asg St (OS.mem G)) : Prop := ∃ x, P.valid G a x

/-- **One reconfiguration step of a joint present condition.**  Valid before; the borne part moves
by `Tr`; the re-formed part is NOT carried but re-established valid for the new organization. -/
def PStep {G H : OS.O} (m : Mv OS St G H) (a : Asg St (OS.mem G)) (x : P.Op G)
    (a' : Asg St (OS.mem H)) (x' : P.Op H) : Prop :=
  P.valid G a x ∧ Tr m a a' ∧ P.valid H a' x'

/-- **A valid successor exists exactly when a lawful next borne condition is realizable.**  Joint
validity after the change is an obligation; identity and a transport premise alone do not supply it. -/
theorem pstep_exists_iff {G H : OS.O} (m : Mv OS St G H) (a : Asg St (OS.mem G)) (x : P.Op G) :
    (∃ a' x', PStep P m a x a' x') ↔ P.valid G a x ∧ ∃ a', Tr m a a' ∧ Realizable P H a' := by
  constructor
  · rintro ⟨a', x', h1, h2, h3⟩
    exact ⟨h1, a', h2, x', h3⟩
  · rintro ⟨h1, a', h2, x', h3⟩
    exact ⟨a', x', h1, h2, h3⟩

/-- No lawful borne successor is realizable ⇒ no valid successor (a supported obstruction: no
totality is claimed). -/
theorem no_pstep_of_unrealizable {G H : OS.O} (m : Mv OS St G H) (a : Asg St (OS.mem G))
    (x : P.Op G) (h : ∀ a', Tr m a a' → ¬ Realizable P H a') :
    ¬ ∃ a' x', PStep P m a x a' x' := by
  rintro ⟨a', x', _, h2, h3⟩
  exact h a' h2 ⟨x', h3⟩

/-- A site is **stable** between `(G,a)` and `(H,a')` when its descriptor and attachment set are
unchanged and its attached bearers carry the same borne values. -/
def Stable {G H : OS.O} (a : Asg St (OS.mem G)) (a' : Asg St (OS.mem H)) (s : Site) : Prop :=
  P.sdesc G s = P.sdesc H s ∧ (∀ b, OS.att G b s ↔ OS.att H b s) ∧
    ∀ b (hG : OS.mem G b) (hH : OS.mem H b), OS.att G b s → a b hG = a' b hH

theorem ok_of_stable {G H : OS.O} {a : Asg St (OS.mem G)} {a' : Asg St (OS.mem H)} {s : Site}
    (h : Stable P a a' s) : P.ok G s a ↔ P.ok H s a' :=
  P.ok_local G H s a a' h.1 h.2.1 h.2.2

/-- **Incremental re-validation** (the abstract form of Cascade's `reattach_joint_iff` locality).
From a realizable `(G,a)`, the borne condition `a'` of `H` is realizable iff the obligations of the
non-stable sites hold.  Stable sites inherit validity; nothing about them is re-checked. -/
theorem revalidate {G H : OS.O} {a : Asg St (OS.mem G)} {a' : Asg St (OS.mem H)}
    (hG : Realizable P G a) :
    Realizable P H a' ↔ ∀ s, ¬ Stable P a a' s → P.ok H s a' := by
  have hG' := (P.real_iff G a).1 hG
  show (∃ x, P.valid H a' x) ↔ _
  rw [P.real_iff]
  constructor
  · intro h s _
    exact h s
  · intro h s
    by_cases hs : Stable P a a' s
    · exact (ok_of_stable P hs).1 (hG' s)
    · exact h s hs

/-- Two next conditions with the same non-stable obligations are alike realizable. -/
theorem realizable_congr {G H : OS.O} {a : Asg St (OS.mem G)} {a' a'' : Asg St (OS.mem H)}
    (hG : Realizable P G a)
    (hs : ∀ s, (¬ Stable P a a' s ↔ ¬ Stable P a a'' s))
    (ho : ∀ s, ¬ Stable P a a' s → (P.ok H s a' ↔ P.ok H s a'')) :
    Realizable P H a' ↔ Realizable P H a'' := by
  rw [revalidate P hG, revalidate P hG]
  constructor
  · intro h s hn
    exact (ho s ((hs s).2 hn)).1 (h s ((hs s).2 hn))
  · intro h s hn
    exact (ho s hn).2 (h s ((hs s).1 hn))

/-- **Frame ⇒ stability.**  Under a framed move, a site whose descriptor and attachment set are
unchanged is stable. -/
theorem stable_of_frame {G H : OS.O} {ini : ∀ b, St b → Prop} {a : Asg St (OS.mem G)}
    {a' : Asg St (OS.mem H)} (t : Tr (Mv.frame ini : Mv OS St G H) a a') {s : Site}
    (hd : P.sdesc G s = P.sdesc H s) (ha : ∀ b, OS.att G b s ↔ OS.att H b s) :
    Stable P a a' s :=
  ⟨hd, ha, fun b hG hH _ => t.1 b hG hH⟩

/-- **Framed re-validation.**  Moving a realizable condition by the frame move, the new condition is
realizable iff the obligations at the sites whose descriptor or attachment set changed hold. -/
theorem framed_revalidate {G H : OS.O} {ini : ∀ b, St b → Prop} {a : Asg St (OS.mem G)}
    {a' : Asg St (OS.mem H)} (hG : Realizable P G a) (t : Tr (Mv.frame ini : Mv OS St G H) a a') :
    Realizable P H a' ↔
      ∀ s, ¬ (P.sdesc G s = P.sdesc H s ∧ ∀ b, OS.att G b s ↔ OS.att H b s) → P.ok H s a' := by
  rw [revalidate P hG]
  constructor
  · intro h s hn
    exact h s (fun hs => hn ⟨hs.1, hs.2.1⟩)
  · intro h s hn
    exact h s (fun hc => hn (stable_of_frame P t hc.1 hc.2))

/-! ## 4. Composition of successive moves -/

/-- The bearerwise composite of two moves.  A bearer present at the intermediate organization is
carried through it; a bearer absent there gets only the second move's admission condition: leaving
and re-entering does not recover the earlier value. -/
def Mv.comp {G H K : OS.O} (m₁ : Mv OS St G H) (m₂ : Mv OS St H K) : Mv OS St G K where
  chg b x z := (OS.mem H b → ∃ y, m₁.chg b x y ∧ m₂.chg b y z) ∧ (¬ OS.mem H b → m₂.ini b z)
  ini b z := (OS.mem H b → ∃ y, m₁.ini b y ∧ m₂.chg b y z) ∧ (¬ OS.mem H b → m₂.ini b z)

/-- Side condition: a bearer present at the intermediate organization but absent at the end had a
lawful intermediate coordinate (the composite relation no longer sees it). -/
def Side {G H : OS.O} (m₁ : Mv OS St G H) (K : OS.O) (a : Asg St (OS.mem G)) : Prop :=
  ∀ b (hH : OS.mem H b), ¬ OS.mem K b →
    (∀ hG : OS.mem G b, ∃ y, m₁.chg b (a b hG) y) ∧ (¬ OS.mem G b → ∃ y, m₁.ini b y)

/-- **Composition through a shared intermediate borne condition.**  Two successive transports exist
exactly when the bearerwise composite holds and the side condition holds. -/
theorem tr_seq_iff {G H K : OS.O} (m₁ : Mv OS St G H) (m₂ : Mv OS St H K)
    (a : Asg St (OS.mem G)) (a'' : Asg St (OS.mem K)) :
    (∃ a' : Asg St (OS.mem H), Tr m₁ a a' ∧ Tr m₂ a' a'') ↔
      Tr (m₁.comp m₂) a a'' ∧ Side m₁ K a := by
  classical
  constructor
  · rintro ⟨a', ⟨h1c, h1i⟩, ⟨h2c, h2i⟩⟩
    refine ⟨⟨fun b hG hK => ⟨fun hH => ⟨a' b hH, h1c b hG hH, h2c b hH hK⟩,
              fun hnH => h2i b hK hnH⟩,
            fun b hK hnG => ⟨fun hH => ⟨a' b hH, h1i b hH hnG, h2c b hH hK⟩,
              fun hnH => h2i b hK hnH⟩⟩,
            fun b hH _ => ⟨fun hG => ⟨a' b hH, h1c b hG hH⟩, fun hnG => ⟨a' b hH, h1i b hH hnG⟩⟩⟩
  · rintro ⟨⟨c1, c2⟩, side⟩
    have key : ∀ b (hH : OS.mem H b), ∃ y : St b,
        (∀ hG : OS.mem G b, m₁.chg b (a b hG) y) ∧ (¬ OS.mem G b → m₁.ini b y) ∧
        (∀ hK : OS.mem K b, m₂.chg b y (a'' b hK)) := by
      intro b hH
      by_cases hK : OS.mem K b
      · by_cases hG : OS.mem G b
        · obtain ⟨y, h1, h2⟩ := (c1 b hG hK).1 hH
          exact ⟨y, fun _ => h1, fun hn => absurd hG hn, fun _ => h2⟩
        · obtain ⟨y, h1, h2⟩ := (c2 b hK hG).1 hH
          exact ⟨y, fun hG' => absurd hG' hG, fun _ => h1, fun _ => h2⟩
      · by_cases hG : OS.mem G b
        · obtain ⟨y, h1⟩ := (side b hH hK).1 hG
          exact ⟨y, fun _ => h1, fun hn => absurd hG hn, fun hK' => absurd hK' hK⟩
        · obtain ⟨y, h1⟩ := (side b hH hK).2 hG
          exact ⟨y, fun hG' => absurd hG' hG, fun _ => h1, fun hK' => absurd hK' hK⟩
    let f : Asg St (OS.mem H) := fun b hH => Classical.choose (key b hH)
    have hf : ∀ b (hH : OS.mem H b), _ := fun b hH => Classical.choose_spec (key b hH)
    refine ⟨f, ⟨fun b hG hH => (hf b hH).1 hG, fun b hH hn => (hf b hH).2.1 hn⟩,
      ⟨fun b hH hK => (hf b hH).2.2 hK, fun b hK hnH => ?_⟩⟩
    by_cases hG : OS.mem G b
    · exact (c1 b hG hK).2 hnH
    · exact (c2 b hK hG).2 hnH

/-- **No recovery across absence.**  A bearer present before and after but absent in between gets
only the readmission condition: the composite constrains its final value by `ini` alone. -/
theorem comp_gap {G H K : OS.O} (m₁ : Mv OS St G H) (m₂ : Mv OS St H K)
    {a : Asg St (OS.mem G)} {a'' : Asg St (OS.mem K)} (h : Tr (m₁.comp m₂) a a'')
    {b : B} (hG : OS.mem G b) (hK : OS.mem K b) (hnH : ¬ OS.mem H b) :
    m₂.ini b (a'' b hK) :=
  (h.1 b hG hK).2 hnH

/-- The earlier value of such a bearer is irrelevant to the composite: two starting conditions that
agree on the bearers present at the intermediate organization have the same composite successors. -/
theorem comp_gap_indep {G H K : OS.O} (m₁ : Mv OS St G H) (m₂ : Mv OS St H K)
    {a₁ a₂ : Asg St (OS.mem G)} (hag : ∀ b (hG : OS.mem G b), OS.mem H b → a₁ b hG = a₂ b hG)
    (a'' : Asg St (OS.mem K)) :
    Tr (m₁.comp m₂) a₁ a'' ↔ Tr (m₁.comp m₂) a₂ a'' := by
  have e : ∀ b (hG : OS.mem G b) (hK : OS.mem K b),
      (m₁.comp m₂).chg b (a₁ b hG) (a'' b hK) ↔ (m₁.comp m₂).chg b (a₂ b hG) (a'' b hK) := by
    intro b hG hK
    by_cases hH : OS.mem H b
    · rw [hag b hG hH]
    · exact ⟨fun h => ⟨fun h' => absurd h' hH, h.2⟩, fun h => ⟨fun h' => absurd h' hH, h.2⟩⟩
  exact ⟨fun h => ⟨fun b hG hK => (e b hG hK).1 (h.1 b hG hK), h.2⟩,
    fun h => ⟨fun b hG hK => (e b hG hK).2 (h.1 b hG hK), h.2⟩⟩

/-- A supplied *shelf* premise (the readmission condition is pinned to the departure value) closes
the gap: the composite then carries the departure value.  The pin is a premise, not derived. -/
theorem comp_pinned {G H K : OS.O} (m₁ : Mv OS St G H) (m₂ : Mv OS St H K)
    {a : Asg St (OS.mem G)} {a'' : Asg St (OS.mem K)} (h : Tr (m₁.comp m₂) a a'')
    {b : B} (hG : OS.mem G b) (hK : OS.mem K b) (hnH : ¬ OS.mem H b)
    (hpin : ∀ y, m₂.ini b y ↔ y = a b hG) : a'' b hK = a b hG :=
  (hpin _).1 (comp_gap m₁ m₂ h hG hK hnH)

/-- Identity is a unit for the composite transport (left). -/
theorem tr_comp_idm_left {G K : OS.O} (m : Mv OS St G K) (a : Asg St (OS.mem G))
    (a'' : Asg St (OS.mem K)) :
    Tr ((Mv.idm : Mv OS St G G).comp m) a a'' ↔ Tr m a a'' := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b hG hK => ?_, fun b hK hnG => ?_⟩
    · obtain ⟨y, hy, hm⟩ := (h1 b hG hK).1 hG
      have : a b hG = y := hy
      rw [this]; exact hm
    · exact (h2 b hK hnG).2 hnG
  · rintro ⟨h1, h2⟩
    refine ⟨fun b hG hK => ⟨fun _ => ⟨a b hG, rfl, h1 b hG hK⟩, fun hn => absurd hG hn⟩,
      fun b hK hnG => ⟨fun hG => absurd hG hnG, fun _ => h2 b hK hnG⟩⟩

/-- Identity is a unit for the composite transport (right). -/
theorem tr_comp_idm_right {G H : OS.O} (m : Mv OS St G H) (a : Asg St (OS.mem G))
    (a'' : Asg St (OS.mem H)) :
    Tr (m.comp (Mv.idm : Mv OS St H H)) a a'' ↔ Tr m a a'' := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b hG hH => ?_, fun b hH hnG => ?_⟩
    · obtain ⟨y, hy, he⟩ := (h1 b hG hH).1 hH
      have : y = a'' b hH := he
      rw [← this]; exact hy
    · obtain ⟨y, hy, he⟩ := (h2 b hH hnG).1 hH
      have : y = a'' b hH := he
      rw [← this]; exact hy
  · rintro ⟨h1, h2⟩
    exact ⟨fun b hG hH => ⟨fun _ => ⟨a'' b hH, h1 b hG hH, rfl⟩, fun hn => absurd hH hn⟩,
      fun b hH hnG => ⟨fun _ => ⟨a'' b hH, h2 b hH hnG, rfl⟩, fun hn => absurd hH hn⟩⟩

/-- **Joint validity must hold at the shared intermediate organization.**  Two successive valid
steps exist iff the composite transport and side condition hold through *some* intermediate borne
condition that is itself realizable in the intermediate organization. -/
theorem seq_pstep_iff {G H K : OS.O} (m₁ : Mv OS St G H) (m₂ : Mv OS St H K)
    (a : Asg St (OS.mem G)) (x : P.Op G) (a'' : Asg St (OS.mem K)) (x'' : P.Op K) :
    (∃ a' x', PStep P m₁ a x a' x' ∧ PStep P m₂ a' x' a'' x'') ↔
      P.valid G a x ∧ P.valid K a'' x'' ∧
        ∃ a' : Asg St (OS.mem H), Tr m₁ a a' ∧ Tr m₂ a' a'' ∧ Realizable P H a' := by
  constructor
  · rintro ⟨a', x', ⟨v0, t1, v1⟩, ⟨_, t2, v2⟩⟩
    exact ⟨v0, v2, a', t1, t2, x', v1⟩
  · rintro ⟨v0, v2, a', t1, t2, x', v1⟩
    exact ⟨a', x', ⟨v0, t1, v1⟩, ⟨v1, t2, v2⟩⟩

end Moves

end ASIMath.Move
