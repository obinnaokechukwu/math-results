module
public import WindowTexActualRecursiveI4ExplicitDataMaterial
public import WindowTexActualRootPositiveClosingHeaderAndGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Read the actual already attained positive root author's
physical chart in the exact global reached root configuration.
The original I1 is retained unchanged, and the independent
physical RecordEnd/RecordLeft fields are supplied at the true
recursive frame addresses. The actual stationary permanent/
guide/master/header and root caller fields are also carried
forward, ready for the same actual receipt and closing. -/
theorem texActualOuterPositiveRootReachedEnrichedChartsMaterial
    {q r a b k g pa pb : Nat}
    (zero entry : Fin q) (high : Fin a→Bool) (token first last : Fin b→Bool)
    (U : UnaryCountCodec a b pa pb) (V : TexStationaryRecordView pb k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart s K SB ordinal cursor : Nat) (positive : 0<s)
    (D0 Bp : Int) (home : Bp=D0-Int.ofNat s)
    (out : Configuration q a b) (auth : Configuration r a b)
    (logical : TexActualVirtualRecordMaterial k g)
    (ownsA ownsB writesA writesB : Int→Prop)
    (readA : Fin a→Fin k→Fin g×Bool) (guideA : Fin a→Fin k→Bool)
    (masterLow masterHigh bToken bFirst bLast recordLeft : Fin b→Bool)
    (readEnd : Fin b→Fin 2) (code : Fin b→Fin 4)
    (beforeA : Int→Fin a)
    (actualA : out.tapeA=auth.tapeA) (actualB : out.tapeB=auth.tapeB)
    (outB : out.headB=Bp) (authB : auth.headB=Bp)
    (i1 : TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart 0 s K SB
      0 Bp out logical ordinal cursor ownsA ownsB writesA writesB)
    (oldPermanent : ∀ z j,readA (beforeA z) j=(logical.data j z,decide (z=logical.head j)))
    (heldPermanent : ∀ z,readA (auth.tapeA z)=readA (beforeA z))
    (guide : ∀ z,(-3:Int)*Int.ofNat (2^s)≤z → z≤3*Int.ofNat (2^s) → ∀ j,
      guideA (auth.tapeA z) j=decide (z=logical.head j-2*Int.ofNat (2^s)))
    (master : ∀ i<2^s,let w:=auth.tapeB (D0+Int.ofNat i);masterLow w=decide (i=0)∧masterHigh w=decide (i+1=2^s))
    (header : ∀ i,0<i → i≤s → let w:=auth.tapeB (D0-Int.ofNat i);bToken w=true∧bFirst w=decide (i=s)∧bLast w=decide (i=1))
    (endChart : ∀ i≤4*2^s,readEnd (auth.tapeB (D0+Int.ofNat i))=(if i=4*2^s then 1 else 0))
    (leftChart : ∀ i≤4*2^s,recordLeft (auth.tapeB (D0+Int.ofNat i))=decide (i=0))
    (caller : code (auth.tapeB (auth.headB-1))=0 ∧ bToken (auth.tapeB (auth.headB-1))=false) :
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart 0 s K SB
      0 Bp out logical ordinal cursor ownsA ownsB writesA writesB ∧
    (∀ i≤4*2^s,readEnd (out.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*2^s then 1 else 0)) ∧
    (∀ i≤4*2^s,recordLeft (out.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)) ∧
    (∀ z j,readA (out.tapeA z) j=(logical.data j z,decide (z=logical.head j))) ∧
    (∀ z,(-3:Int)*Int.ofNat (2^s)≤z → z≤3*Int.ofNat (2^s) → ∀ j,
      guideA (out.tapeA z) j=decide (z=logical.head j-2*Int.ofNat (2^s))) ∧
    (∀ i<2^s,let w:=out.tapeB (Bp+Int.ofNat s+Int.ofNat i);masterLow w=decide (i=0)∧masterHigh w=decide (i+1=2^s)) ∧
    (∀ i<s,let w:=out.tapeB (Bp+Int.ofNat i);bToken w=true∧bFirst w=decide (i=0)∧bLast w=decide (i+1=s)) ∧
    code (out.tapeB (out.headB-1))=0 ∧ bToken (out.tapeB (out.headB-1))=false ∧ bToken (out.tapeB Bp)=true :=by
  have dHome : Bp+Int.ofNat s=D0:=by rw [home]; omega
  have reachedHeader : ∀ i<s,let w:=out.tapeB (Bp+Int.ofNat i);bToken w=true∧bFirst w=decide (i=0)∧bLast w=decide (i+1=s):=by
    rw [actualB]
    exact texActualRootPositiveClosingHeaderForwardChartMaterial bToken bFirst bLast auth.tapeB D0 Bp s home header
  have headToken : bToken (out.tapeB Bp)=true:=by
    have h:=(reachedHeader 0 positive).1
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using h
  refine ⟨i1,?_,?_,?_,?_,?_,reachedHeader,?_,?_,headToken⟩
  · intro i hi
    rw [actualB,dHome]
    exact endChart i hi
  · intro i hi
    rw [actualB,dHome]
    exact leftChart i hi
  · intro z j
    rw [actualA,heldPermanent z]
    exact oldPermanent z j
  · intro z lo hi j
    rw [actualA]
    exact guide z lo hi j
  · intro i hi
    rw [actualB,dHome]
    exact master i hi
  · rw [actualB,outB,←authB]
    exact caller.1
  · rw [actualB,outB,←authB]
    exact caller.2

end TwoTapes.Physical.Preparation
