module
public import WindowTexActualLateDirectSelectedBranchBanksMaterial
public import WindowTexActualLateBranchNineteenAllPrefixCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact physical splice preserves any selected A observer if both
real component tables do; B writes are deliberately not claimed
unchanged here. -/
theorem texActualLateDirectASpliceRowsMaterial {n m a b:Nat} {α:Type}
    (T:Table n a b) (U:Table m a b) (gate:Fin n) (entry:Fin m) (obs:Fin a→α)
    (first:∀ q x y,obs (T q x y).writeA=obs x)
    (second:∀ q x y,obs (U q x y).writeA=obs x) :
    ∀ q x y,obs (phaseSpliceTable T U gate entry q x y).writeA=obs x := by
  intro q x y
  exact (texActualLateBranchSpliceWriteCustodyMaterial T U gate entry obs (fun _=>())
    (fun q x y=>⟨first q x y,rfl⟩) (fun q x y=>⟨second q x y,rfl⟩) q x y).1

/-- The actual dual seek rewind and actual signed sweep pair only
read A. Their literal rows include terminal confirmations. -/
theorem texActualLateDirectRewindsARowsMaterial {a b:Nat} {α:Type}
    (obs:Fin a→α) (stopA:Fin a→Bool) (stopB:Fin b→Bool)
    (low high:Fin a→Bool) (b1 b2:Motion) (last1 last2:Bool) :
    (∀ q x y,obs (unaryShortTwoRewindTable stopA stopB q x y).writeA=obs x) ∧
    (∀ q x (y:Fin b),obs (signedRulerSweepPair low high b1 b2 last1 last2 q x y).writeA=obs x) := by
  have seek (side:SeekSide):∀ q (x:Fin a) (y:Fin b),obs (taggedSeekTable side .reverse stopA stopB q x y).writeA=obs x := by
    intro q x y
    have echo:(taggedSeekTable side .reverse stopA stopB q x y).writeA=x := by
      unfold taggedSeekTable
      split
      · split <;> rfl
      · rfl
    exact congrArg obs echo
  have drive (mark:Fin a→Bool) (aMove bMove:Motion) (last:Bool):
      ∀ q x (y:Fin b),obs (signedRulerDriveTable mark aMove bMove last q x y).writeA=obs x := by
    intro q x y
    have echo:(signedRulerDriveTable mark aMove bMove last q x y).writeA=x := by
      unfold signedRulerDriveTable
      split
      · split <;> rfl
      · rfl
    exact congrArg obs echo
  constructor
  · unfold unaryShortTwoRewindTable
    exact texActualLateDirectASpliceRowsMaterial _ _ _ _ obs (seek .a) (seek .b)
  · unfold signedRulerSweepPair
    exact texActualLateDirectASpliceRowsMaterial _ _ _ _ obs (drive high .right b1 last1) (drive low .left b2 last2)

/-- Actual header-eight authors only child B and reads A. This
static component property does not claim a global B header echo. -/
theorem texActualLatePositiveHeaderEightARowsMaterial {a b r:Nat} {α:Type}
    (hb:0<b) (hr:0<TexChildHeaderAlphabet b) (gr:0<r) (lo hi:Fin a→Bool) (obs:Fin a→α):
    ∀ q x y,obs (texActualLatePositiveHeaderEightTableMaterial hb hr gr lo hi q x y).writeA=obs x := by
  have copy : ∀ q (y:Fin (TexChildHeaderAlphabet b)) (x:Fin a),
      obs (texExponentDonorCopyToA hb lo hi q y x).writeB=obs x := by
    intro q y x
    have echo:(rulerSingleCopyTable (texExponentDonorCopyCodec hb lo hi) q x y).writeA=x := by
      unfold rulerSingleCopyTable
      split
      · split <;> rfl
      · rfl
    exact congrArg obs echo
  have seek (side:SeekSide):∀ q (y:Fin (TexChildHeaderAlphabet b)) (x:Fin a),
      obs (taggedSeekTable side .reverse (texChildHeaderPackedWriter hb).first lo q y x).writeB=obs x := by
    intro q y x
    have echo:(taggedSeekTable side .reverse (texChildHeaderPackedWriter hb).first lo q y x).writeB=x := by
      unfold taggedSeekTable
      split
      · split <;> rfl
      · rfl
    exact congrArg obs echo
  have rewind : ∀ q (y:Fin (TexChildHeaderAlphabet b)) (x:Fin a),
      obs (unaryShortTwoRewindTable (texChildHeaderPackedWriter hb).first lo q y x).writeB=obs x := by
    intro q y x
    unfold unaryShortTwoRewindTable
    exact (texActualLateBranchSpliceWriteCustodyMaterial _ _ _ _ (fun _=>()) obs
      (fun q y x=>⟨rfl,seek .a q y x⟩) (fun q y x=>⟨rfl,seek .b q y x⟩) q y x).2
  have six : ∀ q (x:Fin a) (y:Fin (TexChildHeaderAlphabet b)),
      obs (texActualPositiveHeaderSixMaterial hb lo hi q x y).writeA=obs x := by
    intro q x y
    change obs (phaseSpliceTable (texExponentDonorCopyToA hb lo hi)
      (unaryShortTwoRewindTable (texChildHeaderPackedWriter hb).first lo) (1:Fin 2) (0:Fin 4) q y x).writeB=obs x
    exact (texActualLateBranchSpliceWriteCustodyMaterial _ _ _ _ (fun _=>()) obs
      (fun q y x=>⟨rfl,copy q y x⟩) (fun q y x=>⟨rfl,rewind q y x⟩) q y x).2
  have lifted : ∀ q x y,obs (texOriginalFixedGuidePlaneOldTable gr
      (packedBFieldLiftTable (texActualPositiveHeaderSixMaterial hb lo hi) hr) q x y).writeA=obs x := by
    intro q x y
    exact six _ _ _
  have exit (last:Fin (r*UnitRulerB (TexChildHeaderAlphabet b))→Bool):
      ∀ q x y,obs (unaryBHeaderExitTable last q x y).writeA=obs x := by
    intro q x y
    unfold unaryBHeaderExitTable
    split <;> rfl
  unfold texActualLatePositiveHeaderEightTableMaterial
  exact texActualLateDirectASpliceRowsMaterial _ _ _ _ obs lifted (exit _)

/-- The actual endpoint-guided physical deposit is A read-only,
including the independent record-left B author. -/
theorem texActualLateDirectDepositARowsMaterial {p h b r:Nat} {α:Type}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (low:Fin (2*TexOriginalDirectDonorA p h)→Bool) (put:Fin r→Bool→Fin r)
    (obs:Fin (2*TexOriginalDirectDonorA p h)→α) :
    let view:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let copy:=texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
    let T:=texOriginalDirectDepositLeftPlane gr (texOriginalDirectAViewTable view copy) low put
    ∀ q x y,obs (T q x y).writeA=obs x := by
  intro view copy T q x y
  change obs (view.symm (view x))=obs x
  rw [Equiv.symm_apply_apply]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual 32-state positive late branch changes A only on its
corrected donor copy. That actual write holds the complete native
donor-protected tuple. All header, deposit and return rows read A. -/
theorem texActualLateDirectPositiveBranchFullARowsMaterial {p h b r:Nat}
    (hp:0<p) (hh:0<h) (hb:0<2*(p*(UnitRulerB b))) (hm:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hbHeader:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (home live low high originalLast guide:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (lowDecode:(Fin 2×Fin 2×Fin 2×Fin p×Fin h)→Bool) :
    let T:=texActualLateDirectPositiveThirtyTwoBankMaterial hp hh hb hm hbHeader hg home live low high originalLast guide lowDecode
    let obs:=texActualDonorProtectedMaterial hp hh
    ∀ q x y,obs (T q x y).writeA=obs x := by
  intro T obs
  let A:=2*TexOriginalDirectDonorA p h
  let B:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b
  have seek (stop:Fin B→Bool):∀ q (x:Fin A) y,obs (texOriginalWritebackParkedBLeftTable stop q x y).writeA=obs x := by
    intro q x y
    unfold texOriginalWritebackParkedBLeftTable
    split <;> rfl
  have copy : ∀ q (x:Fin A) (y:Fin B),obs (texOriginalCorrectedDonorCopyTable live low high
      (texOriginalActualAWriteCorrectedDonor hp hh) q x y).writeA=obs x := by
    intro q x y
    unfold texOriginalCorrectedDonorCopyTable
    split
    · exact texActualDonorProtectedWriteMaterial hp hh _ _ _
    · rfl
  have rewind (aStop:Fin A→Bool) (bStop:Fin B→Bool):
      ∀ q x y,obs (unaryShortTwoRewindTable aStop bStop q x y).writeA=obs x :=
    (texActualLateDirectRewindsARowsMaterial obs aStop bStop aStop aStop .stay .stay false false).1
  have headerExit (stop:Fin B→Bool):∀ q (x:Fin A) y,obs (unaryBHeaderExitTable stop q x y).writeA=obs x := by
    intro q x y
    unfold unaryBHeaderExitTable
    split <;> rfl
  have rightSeek : ∀ q (x:Fin A) y,obs (texOriginalRetainedSeekParentRight guide q x y).writeA=obs x := by
    intro q x y
    unfold texOriginalRetainedSeekParentRight
    split <;> rfl
  have ingress : ∀ q (x:Fin A) y,obs (texOriginalLateDirectIngressAuthor hbHeader (texEpochRecordGuidePos hg) q x y).writeA=obs x := by
    intro q x y
    unfold texOriginalLateDirectIngressAuthor
    split <;> rfl
  have homeReturn (slotLow firstExp lastExp:Fin A→Bool)(left:Fin B→Bool):
      ∀ q x y,obs (texActualCompletedDepositReturnEightMaterial slotLow left firstExp lastExp q x y).writeA=obs x := by
    unfold texActualCompletedDepositReturnEightMaterial
    exact texActualLateDirectASpliceRowsMaterial _ _ _ _ obs (rewind slotLow left)
      (texActualLateDirectRewindsARowsMaterial obs slotLow left firstExp lastExp .left .stay true false).2
  unfold T texActualLateDirectPositiveThirtyTwoBankMaterial
  apply texActualLateDirectASpliceRowsMaterial (n:=22) (m:=10) _ _ _ _ obs
  · apply texActualLateDirectASpliceRowsMaterial (n:=14) (m:=8) _ _ _ _ obs
    · apply texActualLateDirectASpliceRowsMaterial (n:=10) (m:=4) _ _ _ _ obs
      · apply texActualLateDirectASpliceRowsMaterial (n:=8) (m:=2) _ _ _ _ obs
        · apply texActualLateDirectASpliceRowsMaterial (n:=2) (m:=6) _ _ _ _ obs
          · exact seek _
          · exact texActualLateDirectASpliceRowsMaterial (n:=2) (m:=4) _ _ _ _ obs copy (rewind _ _)
        · exact headerExit _
      · exact texActualLateDirectASpliceRowsMaterial (n:=2) (m:=2) _ _ _ _ obs rightSeek ingress
    · exact texActualLatePositiveHeaderEightARowsMaterial hb hbHeader (texEpochRecordGuidePos hg) _ _ obs
  · exact texActualLateDirectASpliceRowsMaterial (n:=2) (m:=8) _ _ _ _ obs
      (texActualLateDirectDepositARowsMaterial hp hb hm hbHeader (texEpochRecordGuidePos hg) _ _ obs)
      (homeReturn _ _ _ _)

/-- Every actual zero10 branch row echoes the entire A word:
writeback-code, guided deposit, rewind, and zero-header clear
are all B authors only. -/
theorem texActualLateDirectZeroBranchFullARowsMaterial {p h b r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (guide:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (slotLow:Fin (2*TexOriginalDirectDonorA p h)→Bool) :
    let T:=texActualLateDirectZeroTenBankMaterial hp hd hh hr hg guide slotLow
    ∀ q x y,(T q x y).writeA=x := by
  intro T
  let A:=2*TexOriginalDirectDonorA p h
  let B:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b
  have seek : ∀ q (x:Fin A) y,(texOriginalRetainedSeekParentRight guide q x y).writeA=x := by
    intro q x y
    unfold texOriginalRetainedSeekParentRight
    split <;> rfl
  have ingress : ∀ q (x:Fin A) y,(texOriginalLateDirectIngressAuthor hr (texEpochRecordGuidePos hg) q x y).writeA=x := by
    intro q x y
    unfold texOriginalLateDirectIngressAuthor
    split <;> rfl
  have rewind : ∀ q x (y:Fin B),(texActualCoupledRecordRewindMaterial slotLow q x y).writeA=x := by
    intro q x y
    unfold texActualCoupledRecordRewindMaterial
    split
    · split <;> rfl
    · rfl
  have clear : ∀ q (x:Fin A) y,(texOriginalLateDirectZeroHeaderTable hd hr (texEpochRecordGuidePos hg) q x y).writeA=x := by
    intro q x y
    unfold texOriginalLateDirectZeroHeaderTable
    split <;> rfl
  unfold T texActualLateDirectZeroTenBankMaterial texActualZeroSixBankMaterial
  apply texActualLateDirectASpliceRowsMaterial (n:=4) (m:=6) _ _ _ _ id
  · exact texActualLateDirectASpliceRowsMaterial (n:=2) (m:=2) _ _ _ _ id seek ingress
  · apply texActualLateDirectASpliceRowsMaterial (n:=4) (m:=2) _ _ _ _ id
    · exact texActualLateDirectASpliceRowsMaterial (n:=2) (m:=2) _ _ _ _ id
        (texActualLateDirectDepositARowsMaterial hp hd hh hr (texEpochRecordGuidePos hg) _ _ id) rewind
    · exact clear

end TwoTapes.Physical.Preparation
