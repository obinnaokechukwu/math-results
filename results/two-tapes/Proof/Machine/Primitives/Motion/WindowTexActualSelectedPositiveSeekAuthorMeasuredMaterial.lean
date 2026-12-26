module
public import WindowTexActualRootHeaderSeekLaunchMaterial
public import WindowTexActualRootSelectedUnaryHeaderGrowthMaterial
public import WindowTexActualEpochRootCallerAuthorMaterial
public import WindowTexActualEpochRootCallerAuthorReadbackMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected positive root physical seek from stationary
D0 to the genuine first unary header cell, then actual two
caller-author writes/return at that reached Bp. The independent
positive header remains true, the caller one cell left is actual
code0 and absent token/first/last, and every other B word and
all A words literally echo. Actual local cuts have paid s+1,2;
global terminal dispatches/selector are separate real ticks. -/
theorem texActualSelectedPositiveSeekAuthorMeasuredMaterial {a p b h : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (c : Configuration 2 a (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (s : Nat) (positive : 0<s)
    (header : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i)
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))=decide (i=s) ∧
      rulerHighBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))=decide (i=1))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤s+1,ownsB (c.headB-Int.ofNat i))
    (writeCaller : writesB (c.headB-Int.ofNat (s+1))) :
    let gr:=texEpochRecordGuidePos hg
    let C:=texActualRootSelectedHeaderWriterMaterial hd hr hg
    let H:=texChildHeaderPackedWriter hd
    let seek:=texActualRootHeaderSeekLaunchTableMaterial (a:=a) C
    let seekSeed:=phaseSpliceOldCfg 2 c
    let seekPaid:=1+s
    let seekOut:=run seek seekSeed seekPaid
    let authSeed : Configuration 3 a (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b):=⟨0,seekOut.tapeA,seekOut.tapeB,seekOut.headA,seekOut.headB⟩
    let author:=texActualEpochRootCallerAuthorTableMaterial hd hr gr
    let out:=run author authSeed 2
    TexEpochMeasuredBankCut seek seekSeed seekPaid 3 ownsA ownsB ∧
    TexEpochMeasuredBankCut author authSeed 2 2 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB-Int.ofNat s ∧ out.tapeA=c.tapeA ∧
    (∀ z,z≠c.headB-Int.ofNat (s+1) → out.tapeB z=c.tapeB z) ∧
    (∀ i,0<i → i≤s → let w:=out.tapeB (c.headB-Int.ofNat i)
      texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))=decide (i=s) ∧
      rulerHighBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))=decide (i=1)) ∧
    H.token (unitRulerOld hr (stationarySlotOld gr (out.tapeB out.headB)))=true ∧
    texActualLaneGuideCallerCode gr (out.tapeB (out.headB-1))=0 ∧
    H.token (unitRulerOld hr (stationarySlotOld gr (out.tapeB (out.headB-1))))=false ∧
    H.first (unitRulerOld hr (stationarySlotOld gr (out.tapeB (out.headB-1))))=false ∧
    H.last (unitRulerOld hr (stationarySlotOld gr (out.tapeB (out.headB-1))))=false :=by
  intro gr C H seek seekSeed seekPaid seekOut authSeed author out
  have seekHeader (i : Nat) (hi : 0<i) (bound : i≤s) : let w:=c.tapeB (c.headB-Int.ofNat i);
      C.token w=true ∧ C.first w=decide (i=s) :=by
    have f:=header i hi bound
    exact ⟨f.1,f.2.1⟩
  obtain ⟨seekCut,seekA,seekB,seekTapeA,seekTapeB⟩:=
    texActualRootHeaderSeekLaunchMaterial C c entry s positive seekHeader ownsA ownsB park (fun i hi=>lease i (Nat.le_succ_of_le hi))
  have callerAt : authSeed.headB-1=c.headB-Int.ofNat (s+1) :=by
    have head : authSeed.headB=c.headB-Int.ofNat s :=seekB
    rw [head]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    omega
  have authPark : ownsA authSeed.headA :=by
    have head : authSeed.headA=c.headA :=seekA
    rw [head]
    exact park
  have authRight : ownsB authSeed.headB :=by
    have head : authSeed.headB=c.headB-Int.ofNat s :=seekB
    rw [head]
    exact lease s (Nat.le_succ _)
  have authLeft : ownsB (authSeed.headB-1) :=by
    rw [callerAt]
    exact lease (s+1) le_rfl
  have authWrite : writesB (authSeed.headB-1) :=by
    rw [callerAt]
    exact writeCaller
  obtain ⟨authCut,authA,authB,authTapeA,_code,_token,authOther,_raw,_payload,_write⟩:=
    texActualEpochRootCallerAuthorMeasuredMaterial hd hr gr authSeed rfl ownsA ownsB writesB authPark authRight authLeft authWrite
  have outA : out.headA=c.headA :=authA.trans seekA
  have outB : out.headB=c.headB-Int.ofNat s :=authB.trans seekB
  have held (z : Int) (hz : z≠c.headB-Int.ofNat (s+1)) : out.tapeB z=c.tapeB z :=by
    have off : z≠authSeed.headB-1 :=by rw [callerAt]; exact hz
    exact (authOther z off).trans (congrFun seekTapeB z)
  have positiveHeader (i : Nat) (hi : 0<i) (bound : i≤s) : let w:=out.tapeB (c.headB-Int.ofNat i)
      texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))=decide (i=s) ∧
      rulerHighBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))=decide (i=1) :=by
    have diff : c.headB-Int.ofNat i≠c.headB-Int.ofNat (s+1) :=by
      have lt : Int.ofNat i<Int.ofNat (s+1):=Int.ofNat_lt.mpr (Nat.lt_succ_of_le bound)
      omega
    change _ ∧ _ ∧ _
    rw [held _ diff]
    exact header i hi bound
  have tokenAt : H.token (unitRulerOld hr (stationarySlotOld gr (out.tapeB out.headB)))=true :=by
    rw [outB]
    exact (positiveHeader s positive le_rfl).1
  obtain ⟨_changed,code,noToken,noFirst,noLast⟩:=texActualEpochRootCallerAuthorReadbackMaterial hd hr gr authSeed rfl
  refine ⟨seekCut,authCut,outA,outB,authTapeA.trans seekTapeA,held,positiveHeader,tokenAt,?_,?_,?_,?_⟩
  · rw [authB]; exact code
  · rw [authB]; exact noToken
  · rw [authB]; exact noFirst
  · rw [authB]; exact noLast

end TwoTapes.Physical.Preparation
