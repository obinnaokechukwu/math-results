module
public import WindowTexActualRootPositiveReturnedChartPacketMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Re-index the exact closing data of the one attained root
return packet. Caller code is preserved by the actual raw
rectangle exterior, never assumed from a guessed new return.
All charts, Work and virtual exit remain attached to the same
physical return. This pure transport is independent of the
large finite selected outer program's implementation. -/
theorem texActualRootPositiveReturnedPacketClosingInputsMaterial {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (returned : Fin q) (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (epochStart price s K SB : Nat) (positive : 0<s) (Bp D0 : Int) (home : Bp=D0-Int.ofNat s)
    (child : Configuration q a b) (childB : child.headB=Bp) (logical : TexActualVirtualRecordMaterial k g)
    (ctrl : Fin v) (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (cursorDate : cursor=epochStart)
    (ownsA ownsB : Int→Prop)
    (readA : Fin a→Fin k→Fin g×Bool) (guideA : Fin a→Fin k→Bool)
    (masterLow masterHigh bToken bFirst bLast recordLeft : Fin b→Bool)
    (readEnd : Fin b→Fin 2) (column : Fin b→Fin k→Fin g×Bool) (code : Fin b→Fin 4)
    (authored : code (child.tapeB (child.headB-1))=0)
    (ret : TexActualRootPositiveReturnedChartPacketMaterial P source coins returned read marked epochStart price s K SB Bp
      child logical ctrl ordinal coin cursor latch ownsA ownsB readA guideA masterLow masterHigh bToken bFirst bLast recordLeft readEnd column) :
    ret.finish.headB=D0-Int.ofNat s ∧
    code (ret.finish.tapeB (ret.finish.headB-1))=0 ∧ bToken (ret.finish.tapeB ret.finish.headB)=true ∧
    (∀ i<s,let w:=ret.finish.tapeB (ret.finish.headB+Int.ofNat i);bToken w=true∧bFirst w=decide (i=0)∧bLast w=decide (i+1=s)) ∧
    (∀ i<2^s,let w:=ret.finish.tapeB (ret.finish.headB+Int.ofNat s+Int.ofNat i);masterLow w=decide (i=0)∧masterHigh w=decide (i+1=2^s)) ∧
    (∀ i≤4*2^s,readEnd (ret.finish.tapeB (ret.finish.headB+Int.ofNat s+Int.ofNat i))=(if i=4*2^s then 1 else 0)) ∧
    (∀ i≤4*2^s,recordLeft (ret.finish.tapeB (ret.finish.headB+Int.ofNat s+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤4*2^s,∀ j,let z:=logical.head j-2*Int.ofNat (2^s)+Int.ofNat i;
      column (ret.finish.tapeB (ret.finish.headB+Int.ofNat s+Int.ofNat i)) j=(ret.output.data j z,decide (z=ret.output.head j))) ∧
    TexActualVirtualExitMaterial source (2^s) epochStart D0 read marked child ret.finish logical ret.output ret.rows :=by
  have dHome : Bp+Int.ofNat s=D0:=by rw [home]; omega
  have saved:=ret.exteriorB (Bp-1) (Or.inl (by omega))
  have codeAt : code (ret.finish.tapeB (ret.finish.headB-1))=0:=by
    rw [ret.headB,saved,←childB]
    exact authored
  have hasToken : bToken (ret.finish.tapeB ret.finish.headB)=true:=by
    rw [ret.headB]
    have h:=(ret.header 0 positive).1
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using h
  refine ⟨ret.headB.trans home,codeAt,hasToken,?_,?_,?_,?_,?_,?_⟩
  · rw [ret.headB]
    exact ret.header
  · rw [ret.headB]
    exact ret.master
  · rw [ret.headB]
    exact ret.endChart
  · rw [ret.headB]
    exact ret.leftChart
  · rw [ret.headB]
    exact ret.columns
  · have dateEq:=congrArg (fun date : Nat=>TexActualVirtualExitMaterial source (2^s) date (Bp+Int.ofNat s)
      read marked child ret.finish logical ret.output ret.rows) cursorDate
    have homeEq:=congrArg (fun z : Int=>TexActualVirtualExitMaterial source (2^s) epochStart z
      read marked child ret.finish logical ret.output ret.rows) dHome
    exact Eq.mp (dateEq.trans homeEq) ret.actualExit

end TwoTapes.Physical.Preparation
