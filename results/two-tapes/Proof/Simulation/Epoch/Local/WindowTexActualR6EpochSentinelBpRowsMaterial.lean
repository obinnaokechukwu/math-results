module
public import WindowTexActualR6CoreStartupRangeRowMaterial
public import WindowTexActualR6StartupBpLocalRowsMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact Bp local suffix rows on the same actual R6/epoch/sentinel S.
H2 pays B0 itself, actual B nonterminal rows lift, and the genuine
native startup terminal alone pays the stationary transition into
the chosen actual ingress bank. None of these modes can be unit zero.
No Bp measured path or historical mode number is postulated. -/
theorem texActualR6EpochSentinelBpRowsMaterial {q a p b r opening closing : Nat}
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
    let _width:=2+(4*(W.blocks+2)+16)+3
    let terminal:=phaseSpliceNewMode (2+(4*(W.blocks+2)+16)) (2:Fin 3)
    let hmode:=lift (cm (texActualR6StartupRightCornerLocalModeMaterial W 2))
    let bmode:=fun i : Fin (2+(4*(W.blocks+2)+16)+3)=>lift (cm (texActualR6StartupBpLocalModeMaterial W i))
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    hmode≠lift zero ∧ (∀ i,bmode i≠lift zero) ∧ lift next≠lift zero ∧
    (∀ x y,let row:=B 0 x y
      S hmode x y=⟨bmode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ i,i≠terminal→∀ x y,let row:=B i x y
      S (bmode i) x y=⟨bmode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ x y,S (bmode terminal) x y=⟨lift next,x,y,.stay,.stay⟩) := by
  intro E next D core lift cm width terminal hmode bmode peek zero prod live done code S
  let V:=texActualR6StartupVMaterial W full allocatorStop oldA H B
  let lo:=texActualR6StartupSentinelProducerLocalMaterial W allocatorStop
  let homeLive:=texActualR6StartupSentinelHomeLocalMaterial W 0
  let localH:=texActualR6StartupRightCornerLocalModeMaterial W 2
  let localB:=texActualR6StartupBpLocalModeMaterial W
  have valProd : lo.val=allocatorStop.val := (texActualR6StartupSentinelLocalValuesMaterial W allocatorStop 0).1
  have valLive : homeLive.val=W.startupModes+0 := (texActualR6StartupSentinelLocalValuesMaterial W allocatorStop 0).2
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
  have nextAway : lift next≠lift zero := by
    intro eq
    have e:=texActualEpochSentinelOldModeInjectiveMaterial opening closing eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 14 (by decide) ingressEntry).2.2.2.2 e
  have outerLift (i : Fin (texActualR6CoreRangeWidthMaterial W 0))
      (lower : W.startupModes<i.val) (x : Fin (2*a)) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
      let row:=core (cm i) x y
      S (lift (cm i)) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro row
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
    exact outer
  have preserve (i : Fin (texActualR6CoreRangeWidthMaterial W 0))
      (lower : W.startupModes<i.val) (avoidTerminal : i≠D.terminal)
      (x : Fin (2*a)) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
      let row:=V i x y
      S (lift (cm i)) x y=⟨lift (cm row.state),row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro row
    have coreExact:=texActualR6CoreStartupRangeExactRowMaterial W gr hd hr old full allocatorStop oldA H B
      ingressEntry direct suffix repaintStart movingEntry i x y
    let iD : Fin D.size:=i
    have nativeLocal:=texActualR6StartupOtherLiteralRowMaterial W full allocatorStop oldA H B next iD avoidTerminal x y
    change core (cm i) x y=texActualEpochStaticBankRowMaterial D iD x y at coreExact
    change texActualEpochStaticBankRowMaterial D iD x y=
      ⟨texActualEpochStaticBankModeMaterial D row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ at nativeLocal
    have coreRow : core (cm i) x y=⟨cm row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
      rw [coreExact,nativeLocal,sameMode]
    have outer:=outerLift i lower x y
    change S (lift (cm i)) x y=⟨lift (core (cm i) x y).state,(core (cm i) x y).writeA,
      (core (cm i) x y).writeB,(core (cm i) x y).moveA,(core (cm i) x y).moveB⟩ at outer
    rw [coreRow] at outer
    exact outer
  have hval : localH.val=W.startupModes+2+2 := texActualR6StartupRightCornerLocalModeValMaterial W 2
  have bval (i : Fin width) : (localB i).val=W.startupModes+5+i.val :=
    texActualR6StartupBpLocalModeValMaterial W i
  have termEq : localB terminal=D.terminal := texActualR6StartupBpLocalTerminalMaterial W
  have hOther : localH≠D.terminal := by
    intro eq
    have eq2:=eq.trans termEq.symm
    have v:=congrArg (fun z : Fin (texActualR6CoreRangeWidthMaterial W 0)=>z.val) eq2
    change localH.val=(localB terminal).val at v
    have bv:=bval terminal
    omega
  have bOther (i : Fin width) (other : i≠terminal) : localB i≠D.terminal := by
    intro eq
    have v:=congrArg (fun z : Fin (texActualR6CoreRangeWidthMaterial W 0)=>z.val) (eq.trans termEq.symm)
    change (localB i).val=(localB terminal).val at v
    rw [bval i,bval terminal] at v
    exact other (Fin.ext (Nat.add_left_cancel v))
  have localRows:=texActualR6StartupVBpRowsMaterial W full allocatorStop oldA H B
  refine ⟨awayZero localH,fun i=>awayZero (localB i),nextAway,?_,?_,?_⟩
  · intro x y row
    have p:=preserve localH (by omega) hOther x y
    change S hmode x y=⟨lift (cm (V localH x y).state),(V localH x y).writeA,
      (V localH x y).writeB,(V localH x y).moveA,(V localH x y).moveB⟩ at p
    have eq : V localH x y=⟨localB row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := localRows.1 x y
    rw [eq] at p
    exact p
  · intro i other x y row
    have bv:=bval i
    have p:=preserve (localB i) (by omega) (bOther i other) x y
    change S (bmode i) x y=⟨lift (cm (V (localB i) x y).state),(V (localB i) x y).writeA,
      (V (localB i) x y).writeB,(V (localB i) x y).moveA,(V (localB i) x y).moveB⟩ at p
    have eq : V (localB i) x y=⟨localB row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := localRows.2 i x y
    rw [eq] at p
    exact p
  · intro x y
    have bv:=bval terminal
    have coreExact:=texActualR6CoreStartupRangeExactRowMaterial W gr hd hr old full allocatorStop oldA H B
      ingressEntry direct suffix repaintStart movingEntry (localB terminal) x y
    change core (cm (localB terminal)) x y=texActualEpochStaticBankRowMaterial D (localB terminal) x y at coreExact
    rw [termEq] at coreExact
    have nativeTerminal : texActualEpochStaticBankRowMaterial D D.terminal x y=⟨next,x,y,.stay,.stay⟩ :=
      texActualR6StartupTerminalPaidRowMaterial W full allocatorStop oldA H B next x y
    have coreRow : core (cm (localB terminal)) x y=⟨next,x,y,.stay,.stay⟩ :=
      coreExact.trans nativeTerminal
    have outer:=outerLift (localB terminal) (by omega) x y
    change S (bmode terminal) x y=⟨lift (core (cm (localB terminal)) x y).state,
      (core (cm (localB terminal)) x y).writeA,(core (cm (localB terminal)) x y).writeB,
      (core (cm (localB terminal)) x y).moveA,(core (cm (localB terminal)) x y).moveB⟩ at outer
    rw [coreRow] at outer
    exact outer

end TwoTapes.Physical.Preparation
