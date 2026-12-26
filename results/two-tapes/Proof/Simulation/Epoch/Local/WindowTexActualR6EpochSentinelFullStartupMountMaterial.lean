module
public import WindowTexActualR6CoreStartupRangeRowMaterial
public import WindowTexActualR6SelectedStartupLocalMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real selected full-startup trace, through its first allocator
terminal, inside one actual R6 core + root epoch selector + actual
producer-aware sentinel table. The literal local V prefix rows,
actual static range, actual core singleton separation and actual
outer/sentinel row preservation construct the mount. No mounted-row
hypothesis or presumed reached global configuration. The exact
allocator producer at the output is the same actual sentinel
producer, not a fresh handoff or an extra paid tick. -/
theorem texActualR6EpochSentinelFullStartupMountMaterial {q a p b r opening closing : Nat}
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
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let next:=texActualR6CoreModeMaterial q W 14 ingressEntry
    let _D:=texActualR6StartupBankMaterial W full allocatorStop oldA H B next
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let loc:=texActualR6StartupSentinelProducerLocalMaterial W
    let cm:=fun i : Fin W.startupModes=>texActualR6CoreModeMaterial q W 0 (loc i)
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let mode:=fun i : Fin W.startupModes=>lift (cm i)
    let cfg:=fun c : Configuration W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b)=>
      (⟨mode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration Q (2*a) (r*TexActualR6DecoderRawBMaterial p b))
    let _ret:=texActualR6ReturnedModeMaterial q W
    let peek:=texActualR6PeekModeMaterial q W
    let zero:=texActualR6ZeroModeMaterial q W
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let code:=@texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let S:=texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    (∀ i : Fin W.startupModes, i≠allocatorStop → ∀ x y,
      let row:=full i x y
      S (mode i) x y=⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ i : Fin W.startupModes, mode i≠lift zero) ∧
    (∀ seed : Configuration W.startupModes (2*a) (r*TexActualR6DecoderRawBMaterial p b),
      ∀ cut : Nat, (∀ t<cut,(run full seed t).state≠allocatorStop) →
      (run full seed cut).state=allocatorStop →
      (∀ t≤cut,run S (cfg seed) t=cfg (run full seed t)) ∧
      (∀ t<cut,(run S (cfg seed) t).state≠Fin.castSucc prod) ∧
      (run S (cfg seed) cut).state=Fin.castSucc prod) := by
  intro E Q next D core loc cm lift mode cfg ret peek zero prod live done code S
  have locInj : Function.Injective loc := by
    intro i j eq
    have v:=congrArg (fun z : Fin (texActualR6CoreRangeWidthMaterial W 0)=>z.val) eq
    change i.val=j.val at v
    exact Fin.ext v
  have cmInj : Function.Injective cm := by
    intro i j eq
    exact locInj (texActualR6CoreModeInjectiveMaterial q W 0 eq)
  have modeInj : Function.Injective mode := by
    intro i j eq
    exact cmInj (texActualEpochSentinelOldModeInjectiveMaterial opening closing eq)
  have sameMode (x : Fin (texActualR6CoreRangeWidthMaterial W 0)) :
      texActualEpochStaticBankModeMaterial D x=texActualR6CoreModeMaterial q W 0 x := by
    let iD : Fin D.size:=x
    change texActualEpochStaticBankModeMaterial D iD=texActualR6CoreModeMaterial q W 0 x
    apply Fin.ext
    calc
      (texActualEpochStaticBankModeMaterial D iD).val=q+D.offset+iD.val := texActualEpochStaticBankModeValMaterial D iD
      _=q+texActualR6CoreOffsetMaterial W (0:Fin 23).val+x.val := rfl
      _=(texActualR6CoreModeMaterial q W 0 x).val := (texActualR6CoreModeValMaterial q W 0 x).symm
  have rows : ∀ i : Fin W.startupModes, i≠allocatorStop → ∀ x y,
      let row:=full i x y
      S (mode i) x y=⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro i other x y row
    have avoidTerminal : loc i≠D.terminal := by
      intro eq
      have v:=congrArg (fun z : Fin (texActualR6CoreRangeWidthMaterial W 0)=>z.val) eq
      have iv : (loc i).val=i.val := (texActualR6StartupSentinelLocalValuesMaterial W i 0).1
      have cv := (texActualR6StartupTerminalCrosswalkMaterial W).2
      change (texActualR6StartupTerminalLocalMaterial W).val+1=
        W.startupModes+((2+3)+(2+(4*(W.blocks+2)+16)+3)) at cv
      change (loc i).val=(texActualR6StartupTerminalLocalMaterial W).val at v
      have fit:=i.isLt
      omega
    have rawCore:=texActualR6CoreStartupRangeExactRowMaterial W gr hd hr old full allocatorStop oldA H B
      ingressEntry direct suffix repaintStart movingEntry (loc i) x y
    let iD : Fin D.size:=loc i
    have nativeLocal:=texActualR6StartupOtherLiteralRowMaterial W full allocatorStop oldA H B next iD avoidTerminal x y
    have actualLocal:=texActualR6StartupFullLocalRowMaterial W full allocatorStop oldA H B i other x y
    have coreRow : core (cm i) x y=⟨cm row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
      change core (cm i) x y=texActualEpochStaticBankRowMaterial D (loc i) x y at rawCore
      change texActualEpochStaticBankRowMaterial D (loc i) x y=
        ⟨texActualEpochStaticBankModeMaterial D (texActualR6StartupVMaterial W full allocatorStop oldA H B (loc i) x y).state,
          (texActualR6StartupVMaterial W full allocatorStop oldA H B (loc i) x y).writeA,
          (texActualR6StartupVMaterial W full allocatorStop oldA H B (loc i) x y).writeB,
          (texActualR6StartupVMaterial W full allocatorStop oldA H B (loc i) x y).moveA,
          (texActualR6StartupVMaterial W full allocatorStop oldA H B (loc i) x y).moveB⟩ at nativeLocal
      rw [rawCore,nativeLocal,actualLocal]
      change (⟨texActualEpochStaticBankModeMaterial D (loc row.state),row.writeA,row.writeB,row.moveA,row.moveB⟩ :
        Instruction (q+texActualR6CoreExtraMaterial W) (2*a) (r*TexActualR6DecoderRawBMaterial p b))=_
      rw [sameMode]
    have notPeek : cm i≠peek :=
      (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 0 (by decide) (loc i)).2.2.1
    have notProducer : phaseSpliceOldMode E (cm i)≠prod := by
      intro eq
      have v:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq
      have cc : cm i=cm allocatorStop := Fin.ext v
      exact other (cmInj cc)
    have notLive : phaseSpliceOldMode E (cm i)≠live :=
      (texActualR6StartupSentinelEpochDistinctMaterial q opening closing W i).1
    have outer:=texActualEpochSentinelOldRowMaterial core code token T peek rootEntry zero prod live done home low
      (cm i) x y (Or.inl notPeek) notProducer notLive
    change S (mode i) x y=⟨lift (core (cm i) x y).state,(core (cm i) x y).writeA,
      (core (cm i) x y).writeB,(core (cm i) x y).moveA,(core (cm i) x y).moveB⟩ at outer
    rw [coreRow] at outer
    exact outer
  have away : ∀ i : Fin W.startupModes,mode i≠lift zero := by
    intro i eq
    have cc:=texActualEpochSentinelOldModeInjectiveMaterial opening closing eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 0 (by decide) (loc i)).2.2.2.2 cc
  refine ⟨rows,away,?_⟩
  intro seed cut earlier hit
  have same : ∀ t≤cut,run S (cfg seed) t=cfg (run full seed t) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro cap
      have pre:=ih (by omega)
      change step S (run S (cfg seed) t)=cfg (step full (run full seed t))
      rw [pre]
      let x:=run full seed t
      have row:=rows x.state (earlier t (by omega)) (x.tapeA x.headA) (x.tapeB x.headB)
      change step S (cfg x)=cfg (step full x)
      unfold step
      change (⟨(S (mode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).state,
        overwrite x.tapeA x.headA (S (mode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).writeA,
        overwrite x.tapeB x.headB (S (mode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).writeB,
        x.headA+(S (mode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).moveA.delta,
        x.headB+(S (mode x.state) (x.tapeA x.headA) (x.tapeB x.headB)).moveB.delta⟩ :
        Configuration Q (2*a) (r*TexActualR6DecoderRawBMaterial p b))=_
      rw [row]
  refine ⟨same,?_,?_⟩
  · intro t ht eq
    rw [same t (by omega)] at eq
    change mode (run full seed t).state=mode allocatorStop at eq
    exact earlier t ht (modeInj eq)
  · rw [same cut (Nat.le_refl _)]
    change mode (run full seed cut).state=mode allocatorStop
    rw [hit]

end TwoTapes.Physical.Preparation
