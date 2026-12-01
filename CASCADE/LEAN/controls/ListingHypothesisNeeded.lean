import Cascade.AskScoped
/-! Planted control: **the listing hypothesis cannot be dropped**.  `Spec.listing_invariant` keeps the
answers of the generated organization when the listing is extended, provided every candidate bearer of the input
is listed.  Without that hypothesis the invariance is false: the bearer `13` is classified (gas) but not listed;
listing it turns *no* into *yes*.  The planted claim asserts the unrestricted invariance on this instance and
must fail. -/
open Cascade Cascade.Answer Organization.CellGen
def cls : ℕ → ℕ → Bool
  | 0, b => b == 10 || b == 13
  | _, _ => false
def S : Spec := ⟨1, [0], [10], cls⟩
def S' : Spec := ⟨1, [0], [10, 13], cls⟩
def I : Input := ⟨1, [[some 13]], S.org, [], [], [], []⟩
def q : Question := ⟨.denotes (.d 0), .constituent 2 (.d 0)⟩
def verdict (o : Out PolarRoute Verdict × CellScope) : Option Verdict :=
  match o.1 with
  | .answered v _ => some v
  | .refused _ => none
#guard verdict (askCellScoped S I q) == verdict (askCellScoped S' I q)
