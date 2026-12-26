module
public import StagedDecoderReplay
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Read the unary length before the first zero. Failure to encounter
a delimiter is invalid, including a finite all-one word. -/
def texHierarchyUnaryDescriptionHeaderMaterial : List Bool→Option (Nat×List Bool)
  | []=>none
  | false::tail=>some (0,tail)
  | true::tail=>(texHierarchyUnaryDescriptionHeaderMaterial tail).map (fun p=>(p.1+1,p.2))

/-- The literal self-delimiting manuscript prefix, as a description
and possibly empty suffix. Invalid/truncated descriptions do not
decode. The separate description grammar will validate the code. -/
def texHierarchyParseDescriptionMaterial (x : List Bool):Option (List Bool×List Bool):=do
  let (n,tail)←texHierarchyUnaryDescriptionHeaderMaterial x
  if n≤tail.length then some (tail.take n,tail.drop n) else none

theorem texHierarchyUnaryDescriptionHeaderExactMaterial (n : Nat) (tail : List Bool):
    texHierarchyUnaryDescriptionHeaderMaterial (List.replicate n true++false::tail)=some (n,tail):=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [List.replicate_succ,List.cons_append,texHierarchyUnaryDescriptionHeaderMaterial,ih,Option.map_some]

/-- The original delimiter selects exactly e, not its suffix. The
interpreter receives the whole word as its input, not the returned
suffix as a substitute for the original input. -/
theorem texHierarchyDescriptionPrefixExactMaterial (e suffix : List Bool):
    texHierarchyParseDescriptionMaterial (List.replicate e.length true++false::(e++suffix))=some (e,suffix):=by
  unfold texHierarchyParseDescriptionMaterial
  rw [texHierarchyUnaryDescriptionHeaderExactMaterial]
  have enough : e.length≤(e++suffix).length:=by simp only [List.length_append];omega
  change (if e.length≤(e++suffix).length then some ((e++suffix).take e.length,(e++suffix).drop e.length) else none)=some (e,suffix)
  rw [ite_eq_left enough,List.take_append_length,List.drop_append_length]

/-- For every sufficiently large prescribed n, the same fixed
description has a length-n binary input beginning with its exact
self-delimiting prefix. The padding is not passed as the simulated
input. -/
theorem texHierarchyDescriptionInputOfLengthMaterial (e : List Bool) (n : Nat)
    (enough : 2*e.length+1≤n):
    ∃ x suffix : List Bool,x.length=n ∧
      x=List.replicate e.length true++false::(e++suffix) ∧
      texHierarchyParseDescriptionMaterial x=some (e,suffix):=by
  let suffix:=List.replicate (n-(2*e.length+1)) false
  let x:=List.replicate e.length true++false::(e++suffix)
  refine ⟨x,suffix,?_,rfl,texHierarchyDescriptionPrefixExactMaterial e suffix⟩
  dsimp [x,suffix]
  simp only [List.length_append,List.length_replicate,List.length_cons]
  omega

end TwoTapes.Physical.Preparation
