module
public import WindowTexActualR6EpochSentinelCallerMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The two actual epoch selectors are beyond every old core
mode, hence unchanged by the appended producer/home sentinel.
The actual root code-zero peek row is likewise preserved when
its concrete old index is distinct from those two old startup
rows. Every displayed row is a real paid instruction. -/
theorem texActualEpochSentinelRootSelectorsMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (peek rootEntry zero producerOld liveOld doneOld : Fin q)
    (home low : Fin a → Bool)
    (peekProd : peek≠producerOld) (peekLive : peek≠liveOld)
    (x : Fin (2*a)) (y : Fin b) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let prod:=phaseSpliceOldMode E producerOld
    let live:=phaseSpliceOldMode E liveOld
    let done:=phaseSpliceOldMode E doneOld
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero prod live done home low
    let close:=texActualEpochGlobalCloseModeMaterial q opening closing
    let launch:=texActualEpochGlobalLaunchModeMaterial q opening closing
    S (Fin.castSucc close) x y=⟨if token y then Fin.castSucc (texActualEpochGlobalHeaderForwardModeMaterial q opening closing)
      else Fin.castSucc (texActualEpochGlobalUnitCloseModeMaterial q opening closing),x,y,.stay,.stay⟩ ∧
    S (Fin.castSucc launch) x y=⟨if token y then texActualEpochSentinelOldModeMaterial opening closing rootEntry
      else texActualEpochSentinelOldModeMaterial opening closing zero,x,y,.stay,.stay⟩ ∧
    (caller y=0 → S (texActualEpochSentinelOldModeMaterial opening closing peek) x y=⟨Fin.castSucc close,x,y,.stay,.right⟩) :=by
  intro E prod live done S close launch
  let raw:=texActualEpochGlobalCallerTableMaterial core caller token T peek rootEntry zero
  obtain ⟨closeRow,launchRow⟩:=texActualEpochGlobalCallerActualSelectorRowsMaterial core caller token T peek rootEntry zero x y
  have apart (n : Fin E) (old : Fin q) : phaseSpliceNewMode q n≠phaseSpliceOldMode E old :=by
    intro eq
    have value:=congrArg Fin.val eq
    change q+n.val=old.val at value
    have bound:=old.isLt
    omega
  have closeProd : close≠prod :=apart _ producerOld
  have closeLive : close≠live :=apart _ liveOld
  have launchProd : launch≠prod :=apart _ producerOld
  have launchLive : launch≠live :=apart _ liveOld
  have rawClose : raw close x y=⟨if token y then texActualEpochGlobalHeaderForwardModeMaterial q opening closing
      else texActualEpochGlobalUnitCloseModeMaterial q opening closing,x,y,.stay,.stay⟩ :=closeRow
  have rawLaunch : raw launch x y=⟨if token y then phaseSpliceOldMode E rootEntry else phaseSpliceOldMode E zero,x,y,.stay,.stay⟩ :=launchRow
  refine ⟨?_,?_,?_⟩
  · have step:=texActualProducerAwareAppendOtherRow raw prod live done home low close x y closeProd closeLive
    change S (Fin.castSucc close) x y=⟨Fin.castSucc (raw close x y).state,(raw close x y).writeA,(raw close x y).writeB,(raw close x y).moveA,(raw close x y).moveB⟩ at step
    rw [rawClose] at step
    cases h:token y <;> simpa only [h,Bool.false_eq_true,ite_false,ite_true] using step
  · have step:=texActualProducerAwareAppendOtherRow raw prod live done home low launch x y launchProd launchLive
    change S (Fin.castSucc launch) x y=⟨Fin.castSucc (raw launch x y).state,(raw launch x y).writeA,(raw launch x y).writeB,(raw launch x y).moveA,(raw launch x y).moveB⟩ at step
    rw [rawLaunch] at step
    cases h:token y <;> simpa only [h,Bool.false_eq_true,ite_false,ite_true,texActualEpochSentinelOldModeMaterial] using step
  · intro code
    have p : phaseSpliceOldMode E peek≠prod :=by
      intro eq
      apply peekProd
      exact Fin.ext (congrArg (fun v : Fin (q+E)=>v.val) eq)
    have l : phaseSpliceOldMode E peek≠live :=by
      intro eq
      apply peekLive
      exact Fin.ext (congrArg (fun v : Fin (q+E)=>v.val) eq)
    have step:=texActualProducerAwareAppendOtherRow raw prod live done home low (phaseSpliceOldMode E peek) x y p l
    change S (texActualEpochSentinelOldModeMaterial opening closing peek) x y=
      ⟨Fin.castSucc (raw (phaseSpliceOldMode E peek) x y).state,(raw (phaseSpliceOldMode E peek) x y).writeA,
        (raw (phaseSpliceOldMode E peek) x y).writeB,(raw (phaseSpliceOldMode E peek) x y).moveA,(raw (phaseSpliceOldMode E peek) x y).moveB⟩ at step
    have exactRow : raw (phaseSpliceOldMode E peek) x y=⟨close,x,y,.stay,.right⟩ :=
      texActualEpochGlobalCallerRootCodeZeroRowMaterial core caller token T peek rootEntry zero x y code
    rw [exactRow] at step
    exact step

end TwoTapes.Physical.Preparation
