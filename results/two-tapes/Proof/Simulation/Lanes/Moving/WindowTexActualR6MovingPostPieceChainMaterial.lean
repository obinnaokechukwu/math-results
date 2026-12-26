module
public import WindowTexActualR6EpochSentinelMovingPostPaidMaterial
public import WindowTexActualR6MovingPostExitNoneMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A genuinely measured local piece of the literal fixed post
bank family. Firstness is the actual local run's no-producing-row
before its measured cut; no global execution assertion is stored. -/
structure TexActualR6PostMeasuredPieceMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) where
  id : Fin 9
  seed : Configuration (texActualR6PostBankDescriptorMaterial (q:=q) W width C id).n a b
  paid : Nat
  first : let B:=texActualR6PostBankDescriptorMaterial (q:=q) W width C id
    ∀ t<paid,B.exit (run B.bank seed t).state=none

def texActualR6PostPieceStartMaterial {q a b k Q : Nat}
    {W : TexActualR6CoreWidthsMaterial}
    {width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C : TexActualR6MovingPostBanksMaterial k a b}
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (p : TexActualR6PostMeasuredPieceMaterial (q:=q) W width C) : Configuration Q a b :=
  let B:=texActualR6PostBankDescriptorMaterial (q:=q) W width C p.id
  texActualMovingRetagCfgMaterial (fun i=>lift (texActualR6MovingPostSubRetagMaterial q W B.off B.room B.exit i)) p.seed

def texActualR6PostPieceEndMaterial {q a b k Q : Nat}
    {W : TexActualR6CoreWidthsMaterial}
    {width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C : TexActualR6MovingPostBanksMaterial k a b}
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (p : TexActualR6PostMeasuredPieceMaterial (q:=q) W width C) : Configuration Q a b :=
  let B:=texActualR6PostBankDescriptorMaterial (q:=q) W width C p.id
  texActualMovingRetagCfgMaterial (fun i=>lift (texActualR6MovingPostSubRetagMaterial q W B.off B.room B.exit i))
    (run B.bank p.seed p.paid)

def texActualR6PostPieceSumMaterial {q a b k : Nat}
    {W : TexActualR6CoreWidthsMaterial}
    {width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C : TexActualR6MovingPostBanksMaterial k a b} :
    List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C)→Nat
  | []=>0
  | p::ps=>p.paid+texActualR6PostPieceSumMaterial ps

/-- Literal physical producing-row equality is the sole chain seam.
The chain is data about the real local measured prefixes, NOT a
certificate asserting an arbitrary full global execution. -/
inductive TexActualR6PostPieceChainMaterial {q a b k Q : Nat}
    {W : TexActualR6CoreWidthsMaterial}
    {width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C : TexActualR6MovingPostBanksMaterial k a b}
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) :
    List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C)→Configuration Q a b→Configuration Q a b→Prop
  | nil (c) : TexActualR6PostPieceChainMaterial lift [] c c
  | cons (p ps c) (tail : TexActualR6PostPieceChainMaterial lift ps (texActualR6PostPieceEndMaterial lift p) c) :
      TexActualR6PostPieceChainMaterial lift (p::ps) (texActualR6PostPieceStartMaterial lift p) c

/-- Composition of actual mounted local pieces, with no extra tick.
The individual physical run equalities and quiet mode guarantees
are obtained by the actual verified fixed-table mounting theorem. -/
theorem texActualR6PostPieceChainRunMaterial {q a b k Q : Nat}
    {W : TexActualR6CoreWidthsMaterial}
    {width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C : TexActualR6MovingPostBanksMaterial k a b}
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (S : Table Q a b) (zero : Fin Q)
    (localRun : ∀ p : TexActualR6PostMeasuredPieceMaterial (q:=q) W width C,
      run S (texActualR6PostPieceStartMaterial lift p) p.paid=texActualR6PostPieceEndMaterial lift p ∧
      ∀ t<p.paid,(run S (texActualR6PostPieceStartMaterial lift p) t).state≠zero)
    (ps : List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C))
    (c d : Configuration Q a b) (chain : TexActualR6PostPieceChainMaterial lift ps c d) :
    run S c (texActualR6PostPieceSumMaterial ps)=d ∧
      ∀ t<texActualR6PostPieceSumMaterial ps,(run S c t).state≠zero := by
  induction chain with
  | nil c =>
    refine ⟨rfl,?_⟩
    intro t ht
    change t<0 at ht
    omega
  | cons p ps c tail ih =>
    have first:=localRun p
    constructor
    · change run S (texActualR6PostPieceStartMaterial lift p) (p.paid+texActualR6PostPieceSumMaterial ps)=c
      rw [texActualMovingRunAddMaterial,first.1]
      exact ih.1
    · intro t ht
      change t<p.paid+texActualR6PostPieceSumMaterial ps at ht
      by_cases before:t<p.paid
      · exact first.2 t before
      · have add:p.paid+(t-p.paid)=t:=by omega
        have cut:t-p.paid<texActualR6PostPieceSumMaterial ps:=by omega
        rw [←add,texActualMovingRunAddMaterial,first.1]
        exact ih.2 _ cut

/-- Actual chronological collection of already measured post bank
pieces, on the exact same installed physical sentinel table. All
paid time is the sum of their real cuts, with no nonphysical seam
transition. -/
theorem texActualR6EpochSentinelMovingPostChainRunMaterial {q p a b k g r opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (ingressWidth : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (hk : 0<k) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (old : Table q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (full : Table W.startupModes (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (H : Table 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (C : TexActualR6FirstDirectFixedBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (post : TexActualR6MovingPostBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (direct rest : Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home rootLow : Fin (TexSelectedAllocatorFullA p a)→Bool) :
    let entry:=texActualR6FirstIngressEntryMaterial W ingressWidth
    let postRest:=texActualR6MovingPostSuffixMaterial W postWidth post rest
    let fitShift:=texActualR6MovingFitShiftSuffixMaterial W fitWidth shiftWidth postWidth hk hp hd hh hr hg D E
      low high slotLow parentRight highB lowB postRest
    let suffix:=texActualR6FirstIngressSuffixMaterial W ingressWidth C fitShift
    let core:=texActualR6CoreDispatchedRowsMaterial W (texEpochRecordGuidePos hg) hd hr old full allocatorStop oldA H B
      entry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize r) (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (texEpochRecordGuidePos hg)
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home rootLow
    ∀ (ps : List (TexActualR6PostMeasuredPieceMaterial (q:=q) W postWidth post))
      (c d : Configuration (q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1)
        (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)),
      TexActualR6PostPieceChainMaterial lift ps c d →
      run S c (texActualR6PostPieceSumMaterial ps)=d ∧
      ∀ t<texActualR6PostPieceSumMaterial ps,(run S c t).state≠lift zero := by
  intro entry postRest fitShift suffix core lift peek zero prod live done code S ps c d chain
  refine texActualR6PostPieceChainRunMaterial lift S (lift zero) ?_ ps c d chain
  intro piece
  have actual:=texActualR6EpochSentinelMovingPostPaidMaterial W fitWidth shiftWidth postWidth ingressWidth
    hk hp hd hh hr hg D E low high slotLow parentRight highB lowB old full allocatorStop oldA H B C post direct rest
    repaintStart movingEntry token T rootEntry home rootLow piece.id piece.seed piece.paid piece.first
  exact ⟨actual.1 piece.paid le_rfl,actual.2⟩

end TwoTapes.Physical.Preparation
