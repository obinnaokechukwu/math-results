module
public import WindowTexActualRootUnaryHeaderGrowthPositiveMeasuredMaterial
public import WindowTexActualRootUnaryHeaderGrowthZeroMeasuredMaterial
public import WindowTexActualRootUnaryHeaderCodecMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual fixed selected header writer, with the real
caller and original shared word outside the two endpoint flags
and token. The finite table reads the actual physical fields. -/
def texActualRootSelectedHeaderWriterMaterial {p b h : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h) :
    TexActualRootHeaderWriterMaterial (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)
      (Fin (TexEpochRecordGuideSize h)×Fin 4×Fin (2*(p*(UnitRulerB b)))) where
  token:=texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg)
  first:=fun w=>rulerLowBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))
  last:=fun w=>rulerHighBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))
  put:=texActualRootUnaryHeaderPutMaterial hd hr hg
  keep:=texActualRootUnaryHeaderKeptMaterial hd hr hg
  exact:=texActualRootUnaryHeaderPutFieldsMaterial hd hr hg

theorem texActualRootSelectedUnaryHeaderGrowthMaterial {a p b h : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (c : Configuration 5 a (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (s : Nat)
    (oldChart : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);
      let code:=texActualRootUnaryHeaderReadMaterial hr hg w
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd code)=decide (i=s) ∧ rulerHighBit (texHeaderFlags hd code)=decide (i=1))
    (empty : s=0 → texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (c.tapeB (c.headB-1))=false)
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤s+1,ownsB (c.headB-Int.ofNat i))
    (writeOld : 0<s → writesB (c.headB-Int.ofNat s)) (writeNew : writesB (c.headB-Int.ofNat (s+1))) :
    let T:=texActualRootUnaryHeaderGrowthTableMaterial (a:=a) (texActualRootSelectedHeaderWriterMaterial hd hr hg)
    let paid:=2*s+2
    let out:=run T c paid
    TexEpochMeasuredBankCut T c paid 4 ownsA ownsB ∧ out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeA=c.tapeA ∧
    (∀ i,0<i → i≤s+1 → let w:=out.tapeB (c.headB-Int.ofNat i);
      let code:=texActualRootUnaryHeaderReadMaterial hr hg w
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd code)=decide (i=s+1) ∧ rulerHighBit (texHeaderFlags hd code)=decide (i=1)) ∧
    (∀ z,texActualRootUnaryHeaderKeptMaterial hd hr hg (out.tapeB z)=texActualRootUnaryHeaderKeptMaterial hd hr hg (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) :=by
  intro T paid out
  let C:=texActualRootSelectedHeaderWriterMaterial hd hr hg
  cases s with
  | zero =>
    exact texActualRootUnaryHeaderGrowthZeroMeasuredMaterial C c entry (empty rfl)
      ownsA ownsB writesB park lease writeNew
  | succ s =>
    exact texActualRootUnaryHeaderGrowthPositiveMeasuredMaterial C c entry (s+1) (Nat.succ_pos _) oldChart
      ownsA ownsB writesB park lease (writeOld (Nat.succ_pos _)) writeNew

end TwoTapes.Physical.Preparation
