module
public import TrailingOriginalPaperPhysicalPrePort
public import TwoTapes.Schedule
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The original strict child exponent and exact uniform width
decomposition. The ordered child row has the literal same source
date as its parent interval plus the child's width times its index. -/
theorem texActualStrictChildScaleAndDateMaterial
    (s row j epochStart : Nat) (positive : 0<s) :
    s-decrement s<s ∧ 0<(2:Nat)^(s-decrement s) ∧
    arity s*2^(s-decrement s)=2^s ∧
    epochStart+(row*arity s+j)*2^(s-decrement s)=
      epochStart+row*2^s+j*2^(s-decrement s) := by
  have dePos : 1≤decrement s := decrement_at_least (by omega) (by omega)
  have deLe : decrement s≤s := by
    unfold decrement
    exact Nat.min_le_left _ _
  have width : arity s*2^(s-decrement s)=2^s := by
    unfold arity
    rw [←Nat.pow_add,show decrement s+(s-decrement s)=s by omega]
  refine ⟨by omega,Nat.two_pow_pos _,width,?_⟩
  rw [Nat.add_mul,Nat.mul_assoc,width]
  omega

/-- The actual cursor of an ordered strict child (given by the
same-run frame fold) is the genuine row-indexed input cursor required
by the strict hypothesis. Every command of its smaller interval is
already supplied by the parent's actual contiguous source, never by
a separately chosen source or a future input. -/
theorem texActualStrictChildSourceIntervalMaterial {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (s row j epochStart parentCursor childCursor : Nat)
    (positive : 0<s) (live : j<arity s)
    (parentDate : parentCursor=epochStart+row*2^s)
    (actualChildDate : childCursor=parentCursor+j*2^(s-decrement s))
    (parentAvailable : ∀ i<2^s,∃ cmd,source (parentCursor+i)=some cmd) :
    s-decrement s<s ∧
    childCursor=epochStart+(row*arity s+j)*2^(s-decrement s) ∧
    (∀ i<2^(s-decrement s),∃ cmd,source (childCursor+i)=some cmd) := by
  obtain ⟨strict,_positiveWidth,width,date⟩ :=
    texActualStrictChildScaleAndDateMaterial s row j epochStart positive
  refine ⟨strict,?_,?_⟩
  · rw [actualChildDate,parentDate,←date]
  · intro i hi
    have step : j+1≤arity s := by omega
    have limit : (j+1)*2^(s-decrement s)≤arity s*2^(s-decrement s) :=
      Nat.mul_le_mul_right _ step
    have ix : j*2^(s-decrement s)+i<2^s := by
      rw [Nat.add_mul,Nat.one_mul,width] at limit
      omega
    obtain ⟨cmd,provided⟩ := parentAvailable _ ix
    refine ⟨cmd,?_⟩
    rw [actualChildDate,Nat.add_assoc]
    exact provided

end TwoTapes.Physical.Preparation
