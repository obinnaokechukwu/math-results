module
public import WindowTexActualR6CoreDispatchedRowsMaterial
public import WindowTexActualEpochGlobalCallerRowsMaterial
public import WindowTexActualProducerAwareAppendSentinelMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The two literal finite-table extensions are applied in their
actual order: outer epoch root-code-zero intercept, then the
producer-aware one-state sentinel. Here the nonroot code is the
actual fixed decoder of the saved caller, and only the actual
sentinel producer/live modes can replace old rows. -/
def texActualEpochSentinelOldModeMaterial {q : Nat} (opening closing : Nat)
    (i : Fin q) : Fin (q+texActualEpochGlobalExtraMaterial opening closing+1) :=
  Fin.castSucc (phaseSpliceOldMode (texActualEpochGlobalExtraMaterial opening closing) i)

theorem texActualEpochSentinelOldModeInjectiveMaterial {q : Nat} (opening closing : Nat) :
    Function.Injective (@texActualEpochSentinelOldModeMaterial q opening closing) := by
  intro i j eq
  have h:=congrArg (fun z : Fin (q+texActualEpochGlobalExtraMaterial opening closing+1)=>z.val) eq
  exact Fin.ext h

def texActualEpochSentinelTableMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b→Fin 4) (token : Fin b→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (peek rootEntry zero : Fin q)
    (producer homeLive homeDone : Fin (q+texActualEpochGlobalExtraMaterial opening closing))
    (home low : Fin a→Bool) :
    Table (q+texActualEpochGlobalExtraMaterial opening closing+1) (2*a) b :=
  texActualProducerAwareAppendSentinelTable
    (texActualEpochGlobalCallerTableMaterial core caller token T peek rootEntry zero)
    producer homeLive homeDone home low

/-- Exact old row, not a hypothetical continuation: use the native
epoch old-row theorem and then the native sentinel other-row
theorem, so all non-mode instruction fields are unchanged. -/
theorem texActualEpochSentinelOldRowMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b→Fin 4) (token : Fin b→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (peek rootEntry zero : Fin q)
    (producer homeLive homeDone : Fin (q+texActualEpochGlobalExtraMaterial opening closing))
    (home low : Fin a→Bool) (i : Fin q) (x : Fin (2*a)) (y : Fin b)
    (safe : i≠peek ∨ caller y≠0)
    (notProducer : phaseSpliceOldMode (texActualEpochGlobalExtraMaterial opening closing) i≠producer)
    (notLive : phaseSpliceOldMode (texActualEpochGlobalExtraMaterial opening closing) i≠homeLive) :
    let row := core i x y
    texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero producer homeLive homeDone home low
      (texActualEpochSentinelOldModeMaterial opening closing i) x y =
        ⟨texActualEpochSentinelOldModeMaterial opening closing row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro row
  let E := texActualEpochGlobalExtraMaterial opening closing
  let S := texActualEpochGlobalCallerTableMaterial core caller token T peek rootEntry zero
  have step := texActualEpochGlobalCallerOldRowMaterial core caller token T peek rootEntry zero i x y safe
  have lifted := texActualProducerAwareAppendOtherRow S producer homeLive homeDone home low
    (phaseSpliceOldMode E i) x y notProducer notLive
  change texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero producer homeLive homeDone home low
      (texActualEpochSentinelOldModeMaterial opening closing i) x y =
    ⟨texActualEpochSentinelOldModeMaterial opening closing row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
  unfold texActualEpochSentinelTableMaterial texActualEpochSentinelOldModeMaterial
  change texActualProducerAwareAppendSentinelTable S producer homeLive homeDone home low (Fin.castSucc (phaseSpliceOldMode E i)) x y = _
  change texActualProducerAwareAppendSentinelTable S producer homeLive homeDone home low (Fin.castSucc (phaseSpliceOldMode E i)) x y =
    ⟨Fin.castSucc (S (phaseSpliceOldMode E i) x y).state,(S (phaseSpliceOldMode E i) x y).writeA,
      (S (phaseSpliceOldMode E i) x y).writeB,(S (phaseSpliceOldMode E i) x y).moveA,
      (S (phaseSpliceOldMode E i) x y).moveB⟩ at lifted
  rw [lifted]
  change S (phaseSpliceOldMode E i) x y =
    ⟨phaseSpliceOldMode E row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ at step
  rw [step]

/-- A physical core bank address does not alias a returned/peek
singleton after the actual outer epoch embedding. This is proved
from the literal range separation, not a guessed absolute mode. -/
theorem texActualR6EpochPhysicalNotCallerMaterial (q opening closing : Nat)
    (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (physical : i.val<18) (idx : Fin (texActualR6CoreRangeWidthMaterial W i.val)) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    phaseSpliceOldMode E (texActualR6ReturnedModeMaterial q W)≠
      phaseSpliceOldMode E (texActualR6CoreModeMaterial q W i idx) ∧
    phaseSpliceOldMode E (texActualR6PeekModeMaterial q W)≠
      phaseSpliceOldMode E (texActualR6CoreModeMaterial q W i idx) := by
  intro E
  obtain ⟨_,notRet,notPeek,_,_⟩:=texActualR6CorePhysicalBankOutsideDispatchMaterial q W i physical idx
  constructor
  · intro eq
    have h:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq.symm
    exact notRet (Fin.ext h)
  · intro eq
    have h:=congrArg (fun z : Fin ((q+texActualR6CoreExtraMaterial W)+E)=>z.val) eq.symm
    exact notPeek (Fin.ext h)

/-- The actual R6 core's two nonroot caller rows survive the fixed
outer root selector and single appended sentinel. The producer and
live sentinel are selected from physical core ranges, never the
reserved caller modes. No ret/peek rules are supplied as hypotheses.
The finite direct/suffix/epoch tables remain explicit fixed factory
inputs; this theorem is not an existence claim for the full P. -/
theorem texActualR6EpochSentinelNonrootRowsMaterial {q a p b r opening closing : Nat}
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
    (ip il : Fin 23) (physicalP : ip.val<18) (physicalL : il.val<18)
    (pidx : Fin (texActualR6CoreRangeWidthMaterial W ip.val))
    (lidx : Fin (texActualR6CoreRangeWidthMaterial W il.val))
    (done : Fin ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing))
    (home low : Fin a→Bool) :
    let E := texActualEpochGlobalExtraMaterial opening closing
    let core := texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift := @texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let ret := texActualR6ReturnedModeMaterial q W
    let peek := texActualR6PeekModeMaterial q W
    let zero := texActualR6ZeroModeMaterial q W
    let prod := phaseSpliceOldMode E (texActualR6CoreModeMaterial q W ip pidx)
    let live := phaseSpliceOldMode E (texActualR6CoreModeMaterial q W il lidx)
    let code := @texActualLaneGuideCallerCode r (TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) gr
    let resumeFor := fun c => lift (texActualThreeReturnResume (texActualR6CoreModeMaterial q W 5 repaintStart)
      (texActualR6CoreModeMaterial q W 10 movingEntry) (texActualR6CoreModeMaterial q W 3 repaintStart)
      (texActualR6RejectModeMaterial q W) c)
    let S := texActualEpochSentinelTableMaterial core code token T peek rootEntry zero prod live done home low
    lift ret≠lift zero ∧ lift peek≠lift zero ∧
      (∀ x y,S (lift ret) x y=⟨lift peek,x,y,.stay,.left⟩) ∧
      (∀ x y,code y≠0→S (lift peek) x y=⟨resumeFor (code y),x,y,.stay,.right⟩) := by
  intro E core lift ret peek zero prod live code resumeFor S
  have retPeek : ret≠peek := texActualR6CoreModesDisjointMaterial q W 19 20 (by decide) ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  have retZero : ret≠zero := texActualR6CoreModesDisjointMaterial q W 19 22 (by decide) ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  have peekZero : peek≠zero := texActualR6CoreModesDisjointMaterial q W 20 22 (by decide) ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  have injective := @texActualEpochSentinelOldModeInjectiveMaterial (q+texActualR6CoreExtraMaterial W) opening closing
  obtain ⟨retP,peekP⟩:=texActualR6EpochPhysicalNotCallerMaterial q opening closing W ip physicalP pidx
  obtain ⟨retL,peekL⟩:=texActualR6EpochPhysicalNotCallerMaterial q opening closing W il physicalL lidx
  refine ⟨fun e=>retZero (injective e),fun e=>peekZero (injective e),?_,?_⟩
  · intro x y
    have h := texActualEpochSentinelOldRowMaterial core code token T peek rootEntry zero prod live done home low
      ret x y (Or.inl retPeek) retP retL
    have row := (texActualR6CoreActualNonrootRowsMaterial W gr hd hr old full allocatorStop oldA H B
      ingressEntry direct suffix repaintStart movingEntry x y).1
    change core ret x y=⟨peek,x,y,.stay,.left⟩ at row
    change S (lift ret) x y = ⟨lift (core ret x y).state,(core ret x y).writeA,(core ret x y).writeB,
      (core ret x y).moveA,(core ret x y).moveB⟩ at h
    rw [row] at h
    exact h
  · intro x y nonroot
    have h := texActualEpochSentinelOldRowMaterial core code token T peek rootEntry zero prod live done home low
      peek x y (Or.inr nonroot) peekP peekL
    have row := (texActualR6CoreActualNonrootRowsMaterial W gr hd hr old full allocatorStop oldA H B
      ingressEntry direct suffix repaintStart movingEntry x y).2
    change core peek x y = ⟨texActualThreeReturnResume (texActualR6CoreModeMaterial q W 5 repaintStart)
      (texActualR6CoreModeMaterial q W 10 movingEntry) (texActualR6CoreModeMaterial q W 3 repaintStart)
      (texActualR6RejectModeMaterial q W) (code y),x,y,.stay,.right⟩ at row
    change S (lift peek) x y = ⟨lift (core peek x y).state,(core peek x y).writeA,(core peek x y).writeB,
      (core peek x y).moveA,(core peek x y).moveB⟩ at h
    rw [row] at h
    exact h

end TwoTapes.Physical.Preparation
