import Cascade.Semantics

/-!
# Cascade.Invariance — what a formula can see

* **Locality** (`fsem_local`, whole language): a formula's meaning depends on an interpretation
  only through the references of descriptions, the existence flags, and attribute values **at
  referents of descriptions**; and on the environment only through the references of its
  entries.
* **Token-blindness** (`fsem_token_blind`): substituting co-referring descriptions never changes a
  formula's meaning.  Qualifications are therefore about bearers, not about description tokens.
  A token-level qualification can still be *encoded* — by shadow descriptions referring to
  dedicated token bearers (`reify`, `qualTok_reify`) — and the encoding keeps co-reference and
  denotation of the original descriptions (`coref_reify`, `denotes_reify`), never confuses a
  shadow with a real description (`reify_shadow_not_coref`), and makes the token qualification of
  a non-denoting description askable (`reify_askable_nondenoting`).
* **Unreferred bearers are invisible** (`unreferred_invisible`): changing an attribute of a bearer
  no description refers to preserves admissibility and every answer.
* **Bearer renaming** (`fsem_rename`): on the *anonymous* fragment (formulas naming no bearer
  token and not consulting the organization), meaning is invariant under any injective renaming
  of bearers, so answers are neutral (`answerOf_neutral`).  `refIs` names a bearer token and is
  not neutral (`refIs_not_neutral`).
-/

namespace Cascade

theorem tm_ref_local (W : World) {env env' : List Nat}
    (h : ∀ k, W.ref (env'.getD k 0) = W.ref (env.getD k 0)) (t : Tm) :
    W.ref (t.eval env') = W.ref (t.eval env) := by
  cases t with
  | d i => rfl
  | v k => exact h k

theorem env_map_local (W : World) {env env' : List Nat}
    (h : ∀ k, W.ref (env'.getD k 0) = W.ref (env.getD k 0)) (args : List Tm) :
    ∀ k, W.ref ((args.map (Tm.eval env')).getD k 0) = W.ref ((args.map (Tm.eval env)).getD k 0) := by
  intro k
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map]
  cases hk : args[k]? with
  | none => rfl
  | some t => exact tm_ref_local W h t

theorem env_cons_local (W : World) {env env' : List Nat}
    (h : ∀ k, W.ref (env'.getD k 0) = W.ref (env.getD k 0)) (x : Nat) :
    ∀ k, W.ref ((x :: env').getD k 0) = W.ref ((x :: env).getD k 0)
  | 0 => rfl
  | k + 1 => by simpa using h k

/-- **Locality (whole language).** -/
theorem fsem_local (I : Input) (W W' : World) (href : ∀ d, W'.ref d = W.ref d)
    (hex : W'.ex = W.ex) (hval : ∀ a d b, W.ref d = some b → W'.val a b = W.val a b) :
    ∀ (L : List Law) (env env' : List Nat), (∀ k, W.ref (env'.getD k 0) = W.ref (env.getD k 0)) →
      ∀ φ : Fml, fsem I W' L env' φ ↔ fsem I W L env φ
  | L, env, env', h, .tt => by rw [fsem, fsem]
  | L, env, env', h, .ff => by rw [fsem, fsem]
  | L, env, env', h, .not p => by rw [fsem, fsem, fsem_local I W W' href hex hval L env env' h p]
  | L, env, env', h, .and p q => by
    rw [fsem, fsem, fsem_local I W W' href hex hval L env env' h p,
      fsem_local I W W' href hex hval L env env' h q]
  | L, env, env', h, .or p q => by
    rw [fsem, fsem, fsem_local I W W' href hex hval L env env' h p,
      fsem_local I W W' href hex hval L env env' h q]
  | L, env, env', h, .denotes t => by rw [fsem, fsem]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .exists_ b => by rw [fsem, fsem, hex]
  | L, env, env', h, .refIs t b => by rw [fsem, fsem]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .coref t u => by rw [fsem, fsem]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .attrIs a t v => by
    rw [fsem, fsem]; simp only [href, tm_ref_local W h]
    exact exists_congr fun b => and_congr_right fun hb => by rw [hval a _ b hb]
  | L, env, env', h, .constituent X t => by rw [fsem, fsem]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .member X t => by rw [fsem, fsem]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .inComponent X c t => by
    rw [fsem, fsem]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .reaches t Y l => by rw [fsem, fsem]; simp only [href, tm_ref_local W h]
  | L, env, env', h, .law i args => by
    rw [fsem, fsem]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      exact fsem_local I W W' href hex hval (L.take i) _ _ (env_map_local W h args) lw.body
    · exact Iff.rfl
  | L, env, env', h, .allQ κ p => by
    rw [fsem, fsem]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsem_local I W W' href hex hval L _ _ (env_cons_local W h x) κ)
      (fsem_local I W W' href hex hval L _ _ (env_cons_local W h x) p)
  | L, env, env', h, .someQ κ p => by
    rw [fsem, fsem]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsem_local I W W' href hex hval L _ _ (env_cons_local W h x) κ)
      (fsem_local I W W' href hex hval L _ _ (env_cons_local W h x) p)
termination_by L _ _ _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- **Token-blindness (whole language).**  Substituting co-referring descriptions for the bound
variables never changes a formula's meaning: every formula — in particular every qualification
`κ` — is *bearer-grounded*.  A qualification of the description token itself (rather than of its
bearer) therefore has no direct expression; see `reify` for its encoding by shadow descriptions. -/
theorem fsem_token_blind (I : Input) (W : World) (L : List Law) (env env' : List Nat)
    (h : ∀ k, W.ref (env'.getD k 0) = W.ref (env.getD k 0)) (φ : Fml) :
    fsem I W L env' φ ↔ fsem I W L env φ :=
  fsem_local I W W (fun _ => rfl) rfl (fun _ _ _ _ => rfl) L env env' h φ

theorem qual_coref_agree (I : Input) (W : World) (L : List Law) (env : List Nat) (κ : Fml)
    {d e : Nat} (h : W.ref e = W.ref d) : fsem I W L (e :: env) κ ↔ fsem I W L (d :: env) κ :=
  fsem_token_blind I W L (d :: env) (e :: env) (fun k => by cases k <;> simp [h]) κ

theorem admissible_val_local (I : Input) (W : World) (f : Nat → Nat → Bool)
    (hf : ∀ a d b, W.ref d = some b → f a b = W.val a b) (hW : Admissible I W) :
    Admissible I ⟨W.ref, W.ex, f⟩ := by
  refine ⟨hW.dom, hW.exist, fun c hc => ?_, fun r hr => ?_⟩
  · exact (fsem_local I W ⟨W.ref, W.ex, f⟩ (fun _ => rfl) rfl hf I.laws [] []
      (fun _ => rfl) c).mpr (hW.cons c hc)
  · have := hW.rep r hr
    cases hp : I.policyOf r.source with
    | record => trivial
    | ifDenotes =>
      rw [hp] at this
      intro b hb
      change f r.attr b = r.claim
      rw [hf _ r.desc b hb]; exact this b hb
    | strict =>
      rw [hp] at this
      obtain ⟨b, hb, hv⟩ := this
      refine ⟨b, hb, ?_⟩
      change f r.attr b = r.claim
      rw [hf _ r.desc b hb]; exact hv

theorem answerOf_val_local (I : Input) (q : Question) (W : World) (f : Nat → Nat → Bool)
    (hf : ∀ a d b, W.ref d = some b → f a b = W.val a b) :
    answerOf I q ⟨W.ref, W.ex, f⟩ = answerOf I q W := by
  have e1 := fsem_local I W ⟨W.ref, W.ex, f⟩ (fun _ => rfl) rfl hf I.laws [] [] (fun _ => rfl) q.presup
  have e2 := fsem_local I W ⟨W.ref, W.ex, f⟩ (fun _ => rfl) rfl hf I.laws [] [] (fun _ => rfl) q.body
  unfold answerOf
  by_cases a : fsem I W I.laws [] q.presup <;> by_cases b : fsem I W I.laws [] q.body <;>
    simp [a, b, e1, e2]

/-- **Unreferred bearers are invisible.**  An attribute of a bearer that no description refers to
is invisible to every question: changing it keeps the interpretation admissible and keeps every
answer.  Questions about *unlisted* bearers therefore need a placeholder description (or a new
bearer-level atom). -/
theorem unreferred_invisible (I : Input) (q : Question) (W : World) (hW : Admissible I W)
    (a0 b0 : Nat) (v : Bool) (hb0 : ∀ d, W.ref d ≠ some b0) :
    Admissible I ⟨W.ref, W.ex, fun a b => if a = a0 ∧ b = b0 then v else W.val a b⟩ ∧
      answerOf I q ⟨W.ref, W.ex, fun a b => if a = a0 ∧ b = b0 then v else W.val a b⟩ =
        answerOf I q W := by
  have hf : ∀ a d b, W.ref d = some b →
      (fun a b => if a = a0 ∧ b = b0 then v else W.val a b) a b = W.val a b := by
    intro a d b hb
    have : b ≠ b0 := fun e => hb0 d (e ▸ hb)
    simp [this]
  exact ⟨admissible_val_local I W _ hf hW, answerOf_val_local I q W _ hf⟩

/-- A bearer that is no description's candidate is unreferred in every admissible world. -/
theorem uncandidate_unreferred {I : Input} {W : World} (hW : Admissible I W) {b0 : Nat}
    (hc : ∀ d, some b0 ∉ I.candOf d) (d : Nat) : W.ref d ≠ some b0 := by
  intro e; exact hc d (e ▸ hW.dom d)

/-! ### Bearer renaming -/

/-- The *anonymous* fragment: formulas that name no bearer token and do not consult the
organization. -/
def Anon : Fml → Bool
  | .tt => true
  | .ff => true
  | .not p => Anon p
  | .and p q => Anon p && Anon q
  | .or p q => Anon p && Anon q
  | .denotes _ => true
  | .exists_ _ => false
  | .refIs _ _ => false
  | .coref _ _ => true
  | .attrIs _ _ _ => true
  | .constituent _ _ => false
  | .member _ _ => false
  | .inComponent _ _ _ => false
  | .reaches _ _ _ => false
  | .law _ _ => true
  | .allQ κ p => Anon κ && Anon p
  | .someQ κ p => Anon κ && Anon p

def AnonL (L : List Law) : Prop := ∀ lw ∈ L, Anon lw.body = true

/-- **Renaming invariance (anonymous fragment).** -/
theorem fsem_rename (I : Input) (W W' : World) (σ : Nat → Nat) (hσ : Function.Injective σ)
    (href : ∀ d, W'.ref d = (W.ref d).map σ)
    (hval : ∀ a d b, W.ref d = some b → W'.val a (σ b) = W.val a b) :
    ∀ (L : List Law) (env : List Nat), AnonL L → ∀ φ : Fml, Anon φ = true →
      (fsem I W' L env φ ↔ fsem I W L env φ)
  | L, env, hL, .tt, _ => by rw [fsem, fsem]
  | L, env, hL, .ff, _ => by rw [fsem, fsem]
  | L, env, hL, .not p, hφ => by
    rw [fsem, fsem, fsem_rename I W W' σ hσ href hval L env hL p hφ]
  | L, env, hL, .and p q, hφ => by
    simp only [Anon, Bool.and_eq_true] at hφ
    rw [fsem, fsem, fsem_rename I W W' σ hσ href hval L env hL p hφ.1,
      fsem_rename I W W' σ hσ href hval L env hL q hφ.2]
  | L, env, hL, .or p q, hφ => by
    simp only [Anon, Bool.and_eq_true] at hφ
    rw [fsem, fsem, fsem_rename I W W' σ hσ href hval L env hL p hφ.1,
      fsem_rename I W W' σ hσ href hval L env hL q hφ.2]
  | L, env, hL, .denotes t, _ => by
    rw [fsem, fsem, href]; cases W.ref (t.eval env) <;> simp
  | L, env, hL, .exists_ b, hφ => by simp [Anon] at hφ
  | L, env, hL, .refIs t b, hφ => by simp [Anon] at hφ
  | L, env, hL, .coref t u, _ => by
    rw [fsem, fsem]; simp only [href]
    cases W.ref (t.eval env) <;> cases W.ref (u.eval env) <;> simp [hσ.eq_iff]
  | L, env, hL, .attrIs a t v, _ => by
    rw [fsem, fsem]; simp only [href]
    cases hx : W.ref (t.eval env) with
    | none => simp
    | some c => simp [hval a _ c hx]
  | L, env, hL, .constituent X t, hφ => by simp [Anon] at hφ
  | L, env, hL, .member X t, hφ => by simp [Anon] at hφ
  | L, env, hL, .inComponent X c t, hφ => by simp [Anon] at hφ
  | L, env, hL, .reaches t Y l, hφ => by simp [Anon] at hφ
  | L, env, hL, .law i args, _ => by
    rw [fsem, fsem]
    split
    · rename_i lw hL'
      have := (List.getElem?_eq_some_iff.mp hL').1
      have hmem : lw ∈ L := by
        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hL'; exact h2 ▸ List.getElem_mem h1
      exact fsem_rename I W W' σ hσ href hval (L.take i) _
        (fun lw' h' => hL lw' (List.mem_of_mem_take h')) lw.body (hL lw hmem)
    · exact Iff.rfl
  | L, env, hL, .allQ κ p, hφ => by
    simp only [Anon, Bool.and_eq_true] at hφ
    rw [fsem, fsem]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsem_rename I W W' σ hσ href hval L _ hL κ hφ.1)
      (fsem_rename I W W' σ hσ href hval L _ hL p hφ.2)
  | L, env, hL, .someQ κ p, hφ => by
    simp only [Anon, Bool.and_eq_true] at hφ
    rw [fsem, fsem]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsem_rename I W W' σ hσ href hval L _ hL κ hφ.1)
      (fsem_rename I W W' σ hσ href hval L _ hL p hφ.2)
termination_by L _ _ φ _ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- A bearer renaming of one interpretation that transports attribute values at every
referent. -/
def BIso (W W' : World) : Prop :=
  ∃ σ : Nat → Nat, Function.Injective σ ∧ (∀ d, W'.ref d = (W.ref d).map σ) ∧
    ∀ a d b, W.ref d = some b → W'.val a (σ b) = W.val a b

/-- A property of interpretations is *neutral* if bearer renamings preserve it. -/
def ANeutral (Q : World → Prop) : Prop := ∀ W W', BIso W W' → (Q W' ↔ Q W)

theorem anon_neutral (I : Input) (L : List Law) (hL : AnonL L) (env : List Nat) (φ : Fml)
    (hφ : Anon φ = true) : ANeutral (fun W => fsem I W L env φ) := by
  rintro W W' ⟨σ, hσ, href, hval⟩
  exact fsem_rename I W W' σ hσ href hval L env hL φ hφ

/-- **Neutrality of answers.** A question in the anonymous fragment (over anonymous laws) gives
the same answer in bearer-isomorphic interpretations. -/
theorem answerOf_neutral (I : Input) (q : Question) (hL : AnonL I.laws)
    (hp : Anon q.presup = true) (hb : Anon q.body = true) {W W' : World} (h : BIso W W') :
    answerOf I q W' = answerOf I q W := by
  obtain ⟨σ, hσ, href, hval⟩ := h
  have e1 := fsem_rename I W W' σ hσ href hval I.laws [] hL q.presup hp
  have e2 := fsem_rename I W W' σ hσ href hval I.laws [] hL q.body hb
  unfold answerOf
  by_cases a : fsem I W I.laws [] q.presup <;> by_cases b : fsem I W I.laws [] q.body <;>
    simp [a, b, e1, e2]

def wR0 : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩
def wR1 : World := ⟨fun d => if d = 0 then some 1 else none, fun _ => true, fun _ _ => false⟩

theorem biso_wR : BIso wR0 wR1 :=
  ⟨(· + 1), fun a b h => by simpa using h,
   fun d => by by_cases h : d = 0 <;> simp [wR0, wR1, h], fun _ _ _ _ => rfl⟩

/-- **`refIs` is not neutral.**  `refIs` names a bearer token, so it is not invariant under
bearer renaming.  This is intended: candidate bearers are input-declared tokens, placed in the
organization by `μ`, not anonymous world-local objects. -/
theorem refIs_not_neutral (I : Input) (L : List Law) (env : List Nat) :
    ¬ ANeutral (fun W => fsem I W L env (.refIs (.d 0) 0)) := by
  intro h
  have : fsem I wR1 L env (.refIs (.d 0) 0) ↔ fsem I wR0 L env (.refIs (.d 0) 0) :=
    h wR0 wR1 biso_wR
  rw [fsem, fsem] at this
  simp [wR0, wR1, Tm.eval] at this

/-! ## Token-level qualifications, encoded by shadow descriptions -/

/-- Shadow encoding of a token-level qualification `tok` of the descriptions `0 … k-1`:
descriptions `d < k` keep their reference; the shadow description `k + d` refers to the dedicated
token bearer `off + d`, whose attribute `a` records `tok d`.  Bearers `off, …, off + k - 1` must be
fresh (above every referent of a real description) for the encoding to be faithful. -/
def reify (k off a : Nat) (tok : Nat → Bool) (W : World) : World where
  ref d := if d < k then W.ref d else if d < 2 * k then some (off + (d - k)) else none
  ex b := if off ≤ b ∧ b - off < k then true else W.ex b
  val a' b := if a' = a ∧ off ≤ b ∧ b - off < k then tok (b - off) else W.val a' b

theorem reify_ref_real (k off a : Nat) (tok : Nat → Bool) (W : World) {d : Nat} (hd : d < k) :
    (reify k off a tok W).ref d = W.ref d := by
  simp [reify, hd]

theorem reify_ref_shadow (k off a : Nat) (tok : Nat → Bool) (W : World) {d : Nat} (hd : d < k) :
    (reify k off a tok W).ref (k + d) = some (off + d) := by
  have h1 : ¬ (k + d < k) := by omega
  have h2 : k + d < 2 * k := by omega
  simp [reify, h1, h2]

theorem reify_val_token (k off a : Nat) (tok : Nat → Bool) (W : World) {d : Nat} (hd : d < k) :
    (reify k off a tok W).val a (off + d) = tok d := by
  have h : a = a ∧ off ≤ off + d ∧ off + d - off < k := ⟨rfl, by omega, by omega⟩
  simp only [reify, h, and_self, ite_true]
  congr 1; omega

/-- **The token qualification becomes an attribute question about the shadow.** -/
theorem qualTok_reify (I : Input) (L : List Law) (env : List Nat) (k off a : Nat)
    (tok : Nat → Bool) (W : World) {d : Nat} (hd : d < k) (v : Bool) :
    tok d = v ↔ fsem I (reify k off a tok W) L env (.attrIs a (.d (k + d)) v) := by
  rw [fsem]
  simp only [Tm.eval, reify_ref_shadow k off a tok W hd, Option.some.injEq, exists_eq_left',
    reify_val_token k off a tok W hd]

/-- Co-reference of real descriptions is unchanged. -/
theorem coref_reify (I : Input) (L : List Law) (env : List Nat) (k off a : Nat)
    (tok : Nat → Bool) (W : World) {d e : Nat} (hd : d < k) (he : e < k) :
    fsem I (reify k off a tok W) L env (.coref (.d d) (.d e)) ↔
      fsem I W L env (.coref (.d d) (.d e)) := by
  rw [fsem, fsem]
  simp only [Tm.eval, reify_ref_real k off a tok W hd, reify_ref_real k off a tok W he]

/-- Denotation of real descriptions is unchanged. -/
theorem denotes_reify (I : Input) (L : List Law) (env : List Nat) (k off a : Nat)
    (tok : Nat → Bool) (W : World) {d : Nat} (hd : d < k) :
    fsem I (reify k off a tok W) L env (.denotes (.d d)) ↔ fsem I W L env (.denotes (.d d)) := by
  rw [fsem, fsem]
  simp only [Tm.eval, reify_ref_real k off a tok W hd]

/-- With fresh token bearers, a shadow never co-refers with a real description. -/
theorem reify_shadow_not_coref (I : Input) (L : List Law) (env : List Nat) (k off a : Nat)
    (tok : Nat → Bool) (W : World) (hfresh : ∀ d b, d < k → W.ref d = some b → b < off)
    {d e : Nat} (hd : d < k) (he : e < k) :
    ¬ fsem I (reify k off a tok W) L env (.coref (.d d) (.d (k + e))) := by
  rw [fsem]
  simp only [Tm.eval, reify_ref_real k off a tok W hd, reify_ref_shadow k off a tok W he]
  rintro ⟨b, h1, h2⟩
  cases h2
  have := hfresh d _ hd h1
  omega

/-- **Token qualifications are not native, but are encodable.**  Two co-referring descriptions
satisfy exactly the same formulas (token-blindness), while a token-level qualification may
distinguish them; after the shadow encoding the distinction is an attribute question. -/
theorem tokenQual_encoded (I : Input) (L : List Law) (κ : Fml) :
    let W : World := ⟨fun d => if d < 2 then some 0 else none, fun _ => true, fun _ _ => false⟩
    let tok : Nat → Bool := fun d => d == 0
    (fsem I W L [1] κ ↔ fsem I W L [0] κ) ∧ tok 0 ≠ tok 1 ∧
      fsem I (reify 2 1 1 tok W) L [] (.coref (.d 0) (.d 1)) ∧
      fsem I (reify 2 1 1 tok W) L [] (.attrIs 1 (.d 2) true) ∧
      fsem I (reify 2 1 1 tok W) L [] (.attrIs 1 (.d 3) false) := by
  intro W tok
  refine ⟨fsem_token_blind I W L [0] [1] (fun j => ?_) κ, by decide, ?_, ?_, ?_⟩
  · cases j with
    | zero => rfl
    | succ j => rfl
  · rw [coref_reify I L [] 2 1 1 tok W (by decide) (by decide), fsem]
    exact ⟨0, rfl, rfl⟩
  · exact (qualTok_reify I L [] 2 1 1 tok W (d := 0) (by decide) true).mp rfl
  · exact (qualTok_reify I L [] 2 1 1 tok W (d := 1) (by decide) false).mp rfl

/-- **The token qualification of a non-denoting description is askable.**  Description 0 denotes
nothing, while its token qualification (via shadow 1) holds. -/
theorem reify_askable_nondenoting (I : Input) (L : List Law) (env : List Nat) :
    let W : World := ⟨fun _ => none, fun _ => true, fun _ _ => false⟩
    ¬ fsem I (reify 1 0 1 (fun _ => true) W) L env (.denotes (.d 0)) ∧
      fsem I (reify 1 0 1 (fun _ => true) W) L env (.attrIs 1 (.d 1) true) := by
  intro W
  refine ⟨fun h => ?_, (qualTok_reify I L env 1 0 1 (fun _ => true) W (d := 0) (by decide)
    true).mp rfl⟩
  rw [denotes_reify I L env 1 0 1 _ W (by decide), fsem] at h
  exact h rfl

end Cascade
