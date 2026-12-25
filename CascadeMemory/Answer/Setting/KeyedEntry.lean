import Cascade.Ask

/-!
# The entry as a key-indexed sum

For settings `S k` indexed by any type of keys, a question is a key with a question of its setting, and the entry asks
that setting.  With one key per setting, and one per slot count for each stand-in family, this is `Cascade.askWith`:
questions and replies correspond one to one, refusals with their reasons included (`askWith_eq_askAt`).  The index need
not be finite, as it must be for `Cascade.Answer.SettingSum.sum`, which is a setting itself.
-/

set_option autoImplicit false

namespace Cascade.Answer.KeyedEntry

variable {K : Type} (S : K → AskSetting)

/-- A question with the key of its setting. -/
abbrev KeyedQuestion := Σ k, (S k).setting.Q

/-- A reply with the key of its setting. -/
abbrev KeyedReply := Σ k, Out (S k).setting.Id (S k).setting.A

/-- Ask the setting that the key names. -/
def askAt (p : AskPolicy) (x : KeyedQuestion S) : KeyedReply S := ⟨x.1, (S x.1).ask p x.2⟩

/-- The keys of the settings of `Cascade.ask`. -/
inductive Key where
  | polar | which | request | standins (n : ℕ) | standinCandidates (n : ℕ) | orgs | presentation | leafClaim | split
  | joint | relational | supplied | tree

/-- The setting of each key. -/
@[reducible] def Key.setting : Key → AskSetting
  | polar => .polar | which => .which | request => .request | standins n => .standins n
  | standinCandidates n => .standinCandidates n | orgs => .orgs | presentation => .presentation
  | leafClaim => .leafClaim | split => .split | joint => .joint | relational => .relational
  | supplied => .supplied | tree => .tree

/-- The questions of `Cascade.ask` are the keyed ones. -/
def questionEquiv : KeyedQuestion Key.setting ≃ Ask where
  toFun
    | ⟨.polar, a⟩ => .polar a | ⟨.which, a⟩ => .which a | ⟨.request, a⟩ => .request a
    | ⟨.standins n, a⟩ => .standins n a | ⟨.standinCandidates n, a⟩ => .standinCandidates n a
    | ⟨.orgs, a⟩ => .orgs a | ⟨.presentation, a⟩ => .presentation a | ⟨.leafClaim, a⟩ => .leafClaim a
    | ⟨.split, a⟩ => .split a | ⟨.joint, a⟩ => .joint a | ⟨.relational, a⟩ => .relational a
    | ⟨.supplied, a⟩ => .supplied a | ⟨.tree, a⟩ => .tree a
  invFun
    | .polar a => ⟨.polar, a⟩ | .which a => ⟨.which, a⟩ | .request a => ⟨.request, a⟩
    | .standins n a => ⟨.standins n, a⟩ | .standinCandidates n a => ⟨.standinCandidates n, a⟩
    | .orgs a => ⟨.orgs, a⟩ | .presentation a => ⟨.presentation, a⟩ | .leafClaim a => ⟨.leafClaim, a⟩
    | .split a => ⟨.split, a⟩ | .joint a => ⟨.joint, a⟩ | .relational a => ⟨.relational, a⟩
    | .supplied a => ⟨.supplied, a⟩ | .tree a => ⟨.tree, a⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- The replies of `Cascade.ask` are the keyed ones. -/
def replyEquiv : KeyedReply Key.setting ≃ Reply where
  toFun
    | ⟨.polar, o⟩ => .polar o | ⟨.which, o⟩ => .which o | ⟨.request, o⟩ => .request o
    | ⟨.standins n, o⟩ => .standins n o | ⟨.standinCandidates n, o⟩ => .standinCandidates n o
    | ⟨.orgs, o⟩ => .orgs o | ⟨.presentation, o⟩ => .presentation o | ⟨.leafClaim, o⟩ => .leafClaim o
    | ⟨.split, o⟩ => .split o | ⟨.joint, o⟩ => .joint o | ⟨.relational, o⟩ => .relational o
    | ⟨.supplied, o⟩ => .supplied o | ⟨.tree, o⟩ => .tree o
  invFun
    | .polar o => ⟨.polar, o⟩ | .which o => ⟨.which, o⟩ | .request o => ⟨.request, o⟩
    | .standins n o => ⟨.standins n, o⟩ | .standinCandidates n o => ⟨.standinCandidates n, o⟩
    | .orgs o => ⟨.orgs, o⟩ | .presentation o => ⟨.presentation, o⟩ | .leafClaim o => ⟨.leafClaim, o⟩
    | .split o => ⟨.split, o⟩ | .joint o => ⟨.joint, o⟩ | .relational o => ⟨.relational, o⟩
    | .supplied o => ⟨.supplied, o⟩ | .tree o => ⟨.tree, o⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

theorem askWith_eq_askAt (p : AskPolicy) (x : KeyedQuestion Key.setting) :
    askWith p (questionEquiv x) = replyEquiv (askAt Key.setting p x) := by
  rcases x with ⟨_ | _, _⟩ <;> rfl

end Cascade.Answer.KeyedEntry
