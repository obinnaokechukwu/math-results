module
public import WindowTexActualR6CoreStartupRangeRowMaterial
public import WindowTexActualR6StartupRightCornerLocalRowsMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Right-corner producer and H rows on the actual one R6 core,
epoch selector and selected startup sentinel table. The genuine
homeDone control is an old preserved row and pays H0 directly.
Its actual local/global finite mode is disjoint from the
allocator producer, sentinel scan-live, core terminal and the
root-code-zero selector. The same actual mounted H supplies
every preterminal right-corner row; no row equalities assumed. -/
theorem texActualR6EpochSentinelRightCornerRowsMaterial {q a p b r opening closing : Nat}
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
    (home low : Fin a→Bool) :
    let _E:=texActualEpochGlobalExtraMaterial opening closing
    let next:=texActualR6CoreModeMaterial q W 14 ingressEntry
    let _D:=texActualR6StartupBankMaterial W full allocatorStop oldA H B next
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let cm:=texActualR6CoreModeMaterial q W 0
    let cmode:=fun i : Fin 3=>lift (cm (texActualR6StartupRightCornerLocalModeMaterial W i))
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    (Fin.castSucc done≠lift zero) ∧ (∀ i : Fin 3,cmode i≠lift zero) ∧
    (∀ x y,let row:=H 0 x y
      S (Fin.castSucc done) x y=⟨cmode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ i : Fin 3,i≠2→∀ x y,let row:=H i x y
      S (cmode i) x y=⟨cmode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro E next D core lift cm cmode peek zero prod live done code S
  let V:=texActualR6StartupVMaterial W full allocatorStop oldA H B
  let lo:=texActualR6StartupSentinelProducerLocalMaterial W allocatorStop
  let homeLive:=texActualR6StartupSentinelHomeLocalMaterial W 0
  let homeDone:=texActualR6StartupSentinelHomeLocalMaterial W 1
  have valProd : lo.val=allocatorStop.val := (texActualR6StartupSentinelLocalValuesMaterial W allocatorStop 0).1
  have valLive : homeLive.val=W.startupModes+0 := (texActualR6StartupSentinelLocalValuesMaterial W allocatorStop 0).2
  have valDone : homeDone.val=W.startupModes+1 := (texActualR6StartupSentinelLocalValuesMaterial W allocatorStop 1).2
  have fits:=allocatorStop.isLt
  have sameMode (x : Fin (texActualR6CoreRangeWidthMaterial W 0)) :
      texActualEpochStaticBankModeMaterial D x=cm x := by
    let iD : Fin D.size:=x
    change texActualEpochStaticBankModeMaterial D iD=cm x
    apply Fin.ext
    calc
      (texActualEpochStaticBankModeMaterial D iD).val=q+D.offset+iD.val := texActualEpochStaticBankModeValMaterial D iD
      _=q+texActualR6CoreOffsetMaterial W (0:Fin 23).val+x.val := rfl
      _=(cm x).val := (texActualR6CoreModeValMaterial q W 0 x).symm
  have awayZero (i : Fin (texActualR6CoreRangeWidthMaterial W 0)) : lift (cm i)≠lift zero := by
    intro eq
    have e:=texActualEpochSentinelOldModeInjectiveMaterial opening closing eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 0 (by decide) i).2.2.2.2 e
  have preserve (i : Fin (texActualR6CoreRangeWidthMaterial W 0))
      (lower : W.startupModes<i.val) (upper : i.val≤W.startupModes+4) (x : Fin (2*a)) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
      let row:=V i x y
      S (lift (cm i)) x y=⟨lift (cm row.state),row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro row
    have avoidTerminal : i≠D.terminal := by
      intro eq
      have v:=congrArg (fun z : Fin (texActualR6CoreRangeWidthMaterial W 0)=>z.val) eq
      change i.val=(texActualR6StartupTerminalLocalMaterial W).val at v
      have cv:=(texActualR6StartupTerminalCrosswalkMaterial W).2
      change (texActualR6StartupTerminalLocalMaterial W).val+1=
        W.startupModes+((2+3)+(2+(4*(W.blocks+2)+16)+3)) at cv
      omega
    have coreExact:=texActualR6CoreStartupRangeExactRowMaterial W gr hd hr old full allocatorStop oldA H B
      ingressEntry direct suffix repaintStart movingEntry i x y
    let iD : Fin D.size:=i
    have nativeLocal:=texActualR6StartupOtherLiteralRowMaterial W full allocatorStop oldA H B next iD avoidTerminal x y
    change core (cm i) x y=texActualEpochStaticBankRowMaterial D iD x y at coreExact
    change texActualEpochStaticBankRowMaterial D iD x y=
      ⟨texActualEpochStaticBankModeMaterial D row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ at nativeLocal
    have coreRow : core (cm i) x y=⟨cm row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
      rw [coreExact,nativeLocal,sameMode]
    have notPeek : cm i≠peek := (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 0 (by decide) i).2.2.1
    have notProd : phaseSpliceOldMode E (cm i)≠prod := by
      intro eq
      have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq
      have e:cm i=cm lo:=Fin.ext v
      have locEq:=texActualR6CoreModeInjectiveMaterial q W 0 e
      have natEq:=congrArg (fun z : Fin (texActualR6CoreRangeWidthMaterial W 0)=>z.val) locEq
      omega
    have notLive : phaseSpliceOldMode E (cm i)≠live := by
      intro eq
      have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq
      have e:cm i=cm homeLive:=Fin.ext v
      have locEq:=texActualR6CoreModeInjectiveMaterial q W 0 e
      have natEq:=congrArg (fun z : Fin (texActualR6CoreRangeWidthMaterial W 0)=>z.val) locEq
      omega
    have outer:=texActualEpochSentinelOldRowMaterial core code token T peek rootEntry zero prod live done home low
      (cm i) x y (Or.inl notPeek) notProd notLive
    change S (lift (cm i)) x y=⟨lift (core (cm i) x y).state,(core (cm i) x y).writeA,
      (core (cm i) x y).writeB,(core (cm i) x y).moveA,(core (cm i) x y).moveB⟩ at outer
    rw [coreRow] at outer
    exact outer
  have localRows:=texActualR6StartupVRightCornerRowsMaterial W full allocatorStop oldA H B
  refine ⟨awayZero homeDone,fun i=>awayZero (texActualR6StartupRightCornerLocalModeMaterial W i),?_,?_⟩
  · intro x y row
    have p:=preserve homeDone (by omega) (by omega) x y
    change S (Fin.castSucc done) x y=⟨lift (cm (V homeDone x y).state),(V homeDone x y).writeA,
      (V homeDone x y).writeB,(V homeDone x y).moveA,(V homeDone x y).moveB⟩ at p
    have eq : V homeDone x y=⟨texActualR6StartupRightCornerLocalModeMaterial W row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := localRows.1 x y
    rw [eq] at p
    exact p
  · intro i other x y row
    let hmode:=texActualR6StartupRightCornerLocalModeMaterial W i
    have hv : hmode.val=W.startupModes+2+i.val := texActualR6StartupRightCornerLocalModeValMaterial W i
    have iFit:=i.isLt
    have p:=preserve hmode (by omega) (by omega) x y
    change S (cmode i) x y=⟨lift (cm (V hmode x y).state),(V hmode x y).writeA,
      (V hmode x y).writeB,(V hmode x y).moveA,(V hmode x y).moveB⟩ at p
    have eq : V hmode x y=⟨texActualR6StartupRightCornerLocalModeMaterial W row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := localRows.2 i other x y
    rw [eq] at p
    exact p

end TwoTapes.Physical.Preparation
