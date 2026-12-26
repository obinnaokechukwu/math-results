module
public import WindowTexActualLateDirectStageFieldRowsMaterial
public import WindowTexActualLateDirectBranchFullARowsMaterial
public import WindowTexActualCleanFirstDirectInitialStageBankMaterial
public import WindowTexActualFirstDirectPositiveThirtyFiveBankMaterial
public import WindowTexActualFirstDirectZeroThirteenBankMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual first direct stage differs from the original late
staging table by the genuine two-mode mirror consumer only.
Every paid row preserves the real compact old A and the entire
original raw B beneath that temporary outer marker. -/
theorem texActualFirstDirectInitialStagePermanentRowsMaterial {p h b k g d ar:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (E:Fin p≃TexOriginalLogicalRecord k g)
    (kp:0<k) (hg:0<d) (gr:0<TexEpochRecordGuideSize d)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b) ar)
    (D:(Fin (k+1) → Bool)≃Fin d)
    (shortLoB shortHiB:Fin ar → Bool) (shortLo shortHi slotLo:Fin (2*TexChildHeaderAlphabet h) → Bool)
    (home headerLast:Fin (TexOriginalSharedFrameB p b) → Bool) :
    let T:=texActualCleanFirstDirectInitialStageBankMaterial hp hd hh hr E kp hg gr F D shortLoB shortHiB shortLo shortHi slotLo home headerLast
    let obs:=fun w:Fin (2*TexOriginalDirectDonorA p h)=>
      stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide:0<2) w))
    ∀ q x y,obs (T q x y).writeA=obs x ∧ stationarySlotOld gr (T q x y).writeB=stationarySlotOld gr y :=by
  intro T obs
  let near:=texActualMirrorTerminalConsumeSeekMaterial (a:=2*TexOriginalDirectDonorA p h) (b:=TexOriginalSharedFrameB p b) D hg
  let V:=texActualR6LateDirectStageTableMaterial hp hd hh hr E kp gr F shortLoB shortHiB shortLo shortHi slotLo home headerLast
  have nearRows:∀ q x y,obs (near q x y).writeA=obs x ∧ stationarySlotOld gr (near q x y).writeB=stationarySlotOld gr y:=by
    intro q x y
    have oldEcho:(texOriginalRetainedSeekParentRight (texEpochMirrorHighMarker D hg) q x y).writeA=x∧
        (texOriginalRetainedSeekParentRight (texEpochMirrorHighMarker D hg) q x y).writeB=y:=by
      unfold texOriginalRetainedSeekParentRight
      split
      · split <;> exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    have actual:=texActualMirrorTerminalConsumeSeekRowMaterial D hg q x y
    exact ⟨congrArg obs (actual.2.1.trans oldEcho.1),actual.2.2.2.2.1.trans (congrArg (stationarySlotOld gr) oldEcho.2)⟩
  have vRows:∀ q x y,obs (V q x y).writeA=obs x ∧ stationarySlotOld gr (V q x y).writeB=stationarySlotOld gr y:=by
    intro q x y
    have actual:=texActualLateDirectStageFieldRowsMaterial hp hd hh hr E kp gr F shortLoB shortHiB shortLo shortHi slotLo home headerLast q x y
    exact ⟨actual.1,congrArg (stationarySlotOld gr) actual.2⟩
  have eq:T=phaseSpliceTable near V (1:Fin 2)
      (phaseSpliceOldMode (11*k+1) (phaseSpliceOldMode 5 (phaseSpliceOldMode 8 (0:Fin 2)))):=rfl
  rw [eq]
  exact texActualLateBranchSpliceWriteCustodyMaterial _ _ _ _ obs (stationarySlotOld gr) nearRows vRows

/-- The physical first arm is a real read-only right guide seek
plus the single B-right tick. All A is echoed. -/
theorem texActualFirstReadOnlyArmARowsMaterial {a b:Nat} (guide:Fin b → Bool) :
    ∀ q (x:Fin a) y,(texOriginalFirstDirectReadOnlyEnterBc guide q x y).writeA=x:=by
  unfold texOriginalFirstDirectReadOnlyEnterBc
  apply texActualLateDirectASpliceRowsMaterial (n:=2) (m:=2) _ _ _ _ id
  · intro q x y; unfold texOriginalRetainedSeekParentRight; split <;> rfl
  · intro q x y; split <;> rfl

/-- First positive35 physical branch retains the same literal
donor-protected tuple. The first code1 subbank and actual child
header writers read A; only corrected donor copies alter scratch. -/
theorem texActualFirstDirectPositiveBranchPermanentRowsMaterial {p h b r:Nat}
    (hp:0<p) (hh:0<h) (hb:0<2*(p*(UnitRulerB b))) (hm:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hbHeader:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (home live low high originalLast guide:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (lowDecode:(Fin 2×Fin 2×Fin 2×Fin p×Fin h) → Bool) :
    let T:=texActualFirstDirectPositiveThirtyFiveBankMaterial hp hh hb hm hbHeader hg home live low high originalLast guide lowDecode
    let obs:=texActualDonorProtectedMaterial hp hh
    ∀ q x y,obs (T q x y).writeA=obs x := by
  intro T obs
  let A:=2*TexOriginalDirectDonorA p h
  let B:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b
  have seek (stop:Fin B → Bool):∀ q (x:Fin A) y,obs (texOriginalWritebackParkedBLeftTable stop q x y).writeA=obs x:=by
    intro q x y; unfold texOriginalWritebackParkedBLeftTable; split <;> rfl
  have copy:∀ q (x:Fin A) (y:Fin B),obs (texOriginalCorrectedDonorCopyTable live low high
      (texOriginalActualAWriteCorrectedDonor hp hh) q x y).writeA=obs x:=by
    intro q x y
    unfold texOriginalCorrectedDonorCopyTable
    split
    · exact texActualDonorProtectedWriteMaterial hp hh _ _ _
    · rfl
  have rewind (aStop:Fin A → Bool)(bStop:Fin B → Bool):∀ q x y,obs (unaryShortTwoRewindTable aStop bStop q x y).writeA=obs x:=
    (texActualLateDirectRewindsARowsMaterial obs aStop bStop aStop aStop .stay .stay false false).1
  have headerExit (stop:Fin B → Bool):∀ q (x:Fin A) y,obs (unaryBHeaderExitTable stop q x y).writeA=obs x:=by
    intro q x y; unfold unaryBHeaderExitTable; split <;> rfl
  have arm:∀ q (x:Fin A) y,obs (texOriginalFirstDirectReadOnlyEnterBc guide q x y).writeA=obs x:=fun q x y=>
    congrArg obs (texActualFirstReadOnlyArmARowsMaterial guide q x y)
  have homeReturn (slotLow firstExp lastExp:Fin A → Bool)(left:Fin B → Bool):
      ∀ q x y,obs (texActualCompletedDepositReturnEightMaterial slotLow left firstExp lastExp q x y).writeA=obs x:=by
    unfold texActualCompletedDepositReturnEightMaterial
    exact texActualLateDirectASpliceRowsMaterial _ _ _ _ obs (rewind slotLow left)
      (texActualLateDirectRewindsARowsMaterial obs slotLow left firstExp lastExp .left .stay true false).2
  have six (lo hi:Fin A → Bool):∀ q (x:Fin A) (y:Fin (TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))),
      obs (texActualPositiveHeaderSixMaterial hb lo hi q x y).writeA=obs x:=by
    intro q x y
    change obs (phaseSpliceTable (texExponentDonorCopyToA hb lo hi)
      (unaryShortTwoRewindTable (texChildHeaderPackedWriter hb).first lo) (1:Fin 2) (0:Fin 4) q y x).writeB=obs x
    have copyB : ∀ q (y:Fin (TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))) (x:Fin A),
        obs (texExponentDonorCopyToA hb lo hi q y x).writeB=obs x := by
      intro q y x
      have same:(rulerSingleCopyTable (texExponentDonorCopyCodec hb lo hi) q x y).writeA=x:=by
        unfold rulerSingleCopyTable
        split
        · split <;> rfl
        · rfl
      exact congrArg obs same
    have seekB (side:SeekSide):∀ q (y:Fin (TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))) (x:Fin A),
        obs (taggedSeekTable side .reverse (texChildHeaderPackedWriter hb).first lo q y x).writeB=obs x:=by
      intro q y x
      have echo:(taggedSeekTable side .reverse (texChildHeaderPackedWriter hb).first lo q y x).writeB=x:=by
        unfold taggedSeekTable
        split
        · split <;> rfl
        · rfl
      exact congrArg obs echo
    have rewindB : ∀ q (y:Fin (TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))) (x:Fin A),
        obs (unaryShortTwoRewindTable (texChildHeaderPackedWriter hb).first lo q y x).writeB=obs x:=by
      intro q y x
      unfold unaryShortTwoRewindTable
      exact (texActualLateBranchSpliceWriteCustodyMaterial _ _ _ _ (fun _=>()) obs
        (fun q y x=>⟨rfl,seekB .a q y x⟩) (fun q y x=>⟨rfl,seekB .b q y x⟩) q y x).2
    exact (texActualLateBranchSpliceWriteCustodyMaterial _ _ _ _ (fun _=>()) obs
      (fun q y x=>⟨rfl,copyB q y x⟩) (fun q y x=>⟨rfl,rewindB q y x⟩) q y x).2
  have op:∀ q (x:Fin A) (y:Fin (TexOriginalSharedFrameB p b)),obs (texParentFirstDirectAuthor hbHeader q x y).writeA=obs x:=by
    intro q x y; unfold texParentFirstDirectAuthor
    split
    · rfl
    · split <;> rfl
  have hdr (lo hi:Fin A → Bool)(last:Fin B → Bool):∀ q x y,obs
      (phaseSpliceTable (texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg)
        (phaseSpliceTable (packedBFieldLiftTable (texActualPositiveHeaderSixMaterial hb lo hi) hbHeader)
          (texParentFirstDirectAuthor hbHeader) (5:Fin 6) (0:Fin 3)))
        (unaryBHeaderExitTable last) (phaseSpliceNewMode 6 (2:Fin 3)) (0:Fin 2) q x y).writeA=obs x:=by
    apply texActualLateDirectASpliceRowsMaterial _ _ _ _ obs
    · intro q x y
      change obs (phaseSpliceTable (packedBFieldLiftTable (texActualPositiveHeaderSixMaterial hb lo hi) hbHeader)
        (texParentFirstDirectAuthor hbHeader) (5:Fin 6) (0:Fin 3) q x (stationarySlotOld (texEpochRecordGuidePos hg) y)).writeA=obs x
      exact texActualLateDirectASpliceRowsMaterial _ _ _ _ obs (fun q x y=>six lo hi q x (unitRulerOld hbHeader y)) op q x _
    · exact headerExit last
  unfold T texActualFirstDirectPositiveThirtyFiveBankMaterial
  apply texActualLateDirectASpliceRowsMaterial (n:=25) (m:=10) _ _ _ _ obs
  · apply texActualLateDirectASpliceRowsMaterial (n:=14) (m:=11) _ _ _ _ obs
    · apply texActualLateDirectASpliceRowsMaterial (n:=10) (m:=4) _ _ _ _ obs
      · apply texActualLateDirectASpliceRowsMaterial (n:=8) (m:=2) _ _ _ _ obs
        · apply texActualLateDirectASpliceRowsMaterial (n:=2) (m:=6) _ _ _ _ obs
          · exact seek _
          · exact texActualLateDirectASpliceRowsMaterial (n:=2) (m:=4) _ _ _ _ obs copy (rewind _ _)
        · exact headerExit _
      · exact arm
    · exact hdr _ _ _
  · exact texActualLateDirectASpliceRowsMaterial (n:=2) (m:=8) _ _ _ _ obs
      (texActualLateDirectDepositARowsMaterial hp hb hm hbHeader (texEpochRecordGuidePos hg) _ _ obs)
      (homeReturn _ _ _ _)

/-- First zero13 branch reads A on all physical rows, including real
code1 author after the actual zero header clear. -/
theorem texActualFirstDirectZeroBranchPermanentRowsMaterial {p h b r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (guide:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (slotLow:Fin (2*TexOriginalDirectDonorA p h) → Bool) :
    let T:=texActualFirstDirectZeroThirteenBankMaterial hp hd hh hr hg guide slotLow
    ∀ q x y,(T q x y).writeA=x:=by
  intro T
  let A:=2*TexOriginalDirectDonorA p h
  let B:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b
  have rewind:∀ q x (y:Fin B),(texActualCoupledRecordRewindMaterial slotLow q x y).writeA=x:=by
    intro q x y; unfold texActualCoupledRecordRewindMaterial
    split
    · split <;> rfl
    · rfl
  have clear:∀ q (x:Fin A) y,(texOriginalLateDirectZeroHeaderTable hd hr (texEpochRecordGuidePos hg) q x y).writeA=x:=by
    intro q x y; unfold texOriginalLateDirectZeroHeaderTable; split <;> rfl
  have op:∀ q (x:Fin A) y,(texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg)
      (texParentFirstDirectAuthor hr) q x y).writeA=x:=by
    intro q x y
    change (texParentFirstDirectAuthor hr q x (stationarySlotOld (texEpochRecordGuidePos hg) y)).writeA=x
    unfold texParentFirstDirectAuthor
    split
    · rfl
    · split <;> rfl
  unfold T texActualFirstDirectZeroThirteenBankMaterial
  apply texActualLateDirectASpliceRowsMaterial (n:=10) (m:=3) _ _ _ _ id
  · apply texActualLateDirectASpliceRowsMaterial (n:=4) (m:=6) _ _ _ _ id
    · exact texActualFirstReadOnlyArmARowsMaterial guide
    · apply texActualLateDirectASpliceRowsMaterial (n:=4) (m:=2) _ _ _ _ id
      · exact texActualLateDirectASpliceRowsMaterial (n:=2) (m:=2) _ _ _ _ id
          (texActualLateDirectDepositARowsMaterial hp hd hh hr (texEpochRecordGuidePos hg) _ _ id) rewind
      · exact clear
  · exact op

end TwoTapes.Physical.Preparation
