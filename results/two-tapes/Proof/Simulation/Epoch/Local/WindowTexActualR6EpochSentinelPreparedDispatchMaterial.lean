module
public import WindowTexActualR6EpochSentinelCallerMaterial
public import WindowTexActualR6StartupSentinelAddressesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual positive prepared-child dispatch on the real fixed
R6/epoch/sentinel table. The native packed positive-first decoder
is read at the attained child header. The one paid quiet row
enters literal full-startup state zero at unchanged physical
heads/tapes. Root-code-zero patch and actual startup sentinel
producer/live are disjoint from the prepared singleton. There is
no assumed prepared row or extra startup handoff; unit launch is
a different mode in the same split program. -/
theorem texActualR6EpochSentinelPreparedDispatchMaterial {q a p b r opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*a)→Fin (r*TexActualR6DecoderRawBMaterial p b)→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (token : Fin (r*TexActualR6DecoderRawBMaterial p b)→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*TexActualR6DecoderRawBMaterial p b) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (home low : Fin a→Bool)
    (wPos : 0<W.startupModes)
    (x : Fin (2*a)) (y : Fin (r*TexActualR6DecoderRawBMaterial p b))
    (positiveToken : texPositiveChildStartInReservedB hd hr (stationarySlotOld gr y)=true) :
    let _E:=texActualEpochGlobalExtraMaterial opening closing
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let prepared:=texActualR6PreparedModeMaterial q W
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    let startup:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W ⟨0,wPos⟩
    lift prepared≠lift zero ∧
    S (lift prepared) x y=⟨Fin.castSucc startup,x,y,.stay,.stay⟩ := by
  intro E core lift prepared peek zero prod live done code S startup
  have pPeek : prepared≠peek :=
    texActualR6CoreModesDisjointMaterial q W 18 20 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  have pZero : prepared≠zero :=
    texActualR6CoreModesDisjointMaterial q W 18 22 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  let ip:=texActualR6StartupSentinelProducerLocalMaterial W allocatorStop
  let il:=texActualR6StartupSentinelHomeLocalMaterial W 0
  have pp := (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 0 (by decide) ip).1
  have pl := (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 0 (by decide) il).1
  have notProd : phaseSpliceOldMode E prepared≠prod := by
    intro eq
    have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq.symm
    exact pp (Fin.ext v)
  have notLive : phaseSpliceOldMode E prepared≠live := by
    intro eq
    have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq.symm
    exact pl (Fin.ext v)
  let localZero:=texActualR6StartupSentinelProducerLocalMaterial W (⟨0,wPos⟩ : Fin W.startupModes)
  have localEq : localZero=(⟨0,by
    change 0<W.startupModes+((2+3)+(2+(4*(W.blocks+2)+16)+3))
    exact Nat.lt_of_lt_of_le wPos (Nat.le_add_right _ _)⟩ : Fin (texActualR6CoreRangeWidthMaterial W 0)) := Fin.ext rfl
  have coreRow : core prepared x y=⟨texActualR6CoreModeMaterial q W 0 localZero,x,y,.stay,.stay⟩ := by
    change texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
      (texActualR6PreparedModeMaterial q W) x y=_
    unfold texActualR6CoreDispatchedRowsMaterial
    rw [localEq]
    simp [texActualLaneGuideThreeReturnRows,positiveToken]
  have outer:=texActualEpochSentinelOldRowMaterial core code token T peek rootEntry zero prod live done home low
    prepared x y (Or.inl pPeek) notProd notLive
  change S (lift prepared) x y=
    ⟨lift (core prepared x y).state,(core prepared x y).writeA,(core prepared x y).writeB,
      (core prepared x y).moveA,(core prepared x y).moveB⟩ at outer
  rw [coreRow] at outer
  refine ⟨fun eq=>pZero (texActualEpochSentinelOldModeInjectiveMaterial opening closing eq),?_⟩
  exact outer

end TwoTapes.Physical.Preparation
