module
public import SharpSparseBases.AlgorithmMachineDirectPivotHostPrep
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectPivotHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotAttemptCycle

def rad (R N:ℕ):Fin 2→ℕ:=![R,N]
theorem rad_raw (R N:ℕ):rad R N=PivotRawAttemptMachine.forwardRad R N twoB:=by funext i;fin_cases i <;> rfl
theorem rad_params (R N:ℕ):rad R N=PivotRawParams.forwardRad twoB R N:=by funext i;fin_cases i <;> rfl

def afterTarget (tab:List Bool) (R N r w:ℕ):Store:=
 Function.update (afterTokens tab R N r w) (forwardDst .target) (List.replicate r false)
def afterResidual (tab:List Bool) (R N r w:ℕ):Store:=
 Function.update (afterTarget tab R N r w) (forwardDst .residual) (List.replicate r true)
def afterSeed (tab:List Bool) (R N r w:ℕ):Store:=
 Function.update (Function.update (afterResidual tab R N r w) (raw .zero) (bits w 0)) (raw .unit) (bits w 1)
def afterWeight (tab:List Bool) (R N r w:ℕ):Store:=
 Function.update (afterSeed tab R N r w) (forwardDst .weight) (bits w 1)
def afterOneRev (tab:List Bool) (R N r w:ℕ):Store:=
 Function.update (afterWeight tab R N r w) (reverseDst .oneRev) (bits w 1).reverse
def weightWord (R N w:ℕ):List Bool:=WeightScan.rawWeights w (List.replicate (R+N) 1)
theorem costs_unit (R N:ℕ):AuxiliaryCostWire.costs (rad R N) 1=List.replicate (R+N) 1:=by
 simp [AuxiliaryCostWire.costs,AuxiliaryCostWire.valueAt,rad,List.ofFn_succ]
def afterWeights (tab:List Bool) (R N r w:ℕ):Store:=
 Function.update (afterOneRev tab R N r w) (raw .weights) (weightWord R N w)
def ready (tab:List Bool) (R N r w:ℕ):Store:=marked (afterWeights tab R N r w)
def prepClock (R N r w:ℕ):ℕ:=
 PivotTokenFields.cost (dimensions R N r) 0+1+(3*r+4)+(3*r+4)+(2*w+5)+(3*w+4)+(2*w+3)+
 (AuxiliaryCostWire.price (rad R N) (bits w 1) (bits w 1))+1

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem readyRun (tab:List Bool) (R N r w:ℕ) (hw:0<w):
 Ticks (TM2.step machine) (prepClock R N r w) (input tab R N r w)
   (cfg (some (.request .nextTarget)) none (ready tab R N r w)):=by
 have h1:=tokensRun tab R N r w
 have h2:=copyForward .target (afterTokens tab R N r w) (List.replicate r false)
   (by simp [afterTokens,copySlot,source,PivotTokenFields.owners,InitialMaskField.owners,dimensions])
   (by rfl) (by rfl) (by rfl)
 have h3:=copyForward .residual (afterTarget tab R N r w) (List.replicate r true)
   (by simp [afterTarget,afterTokens,copySlot,forwardDst,count,PivotTokenFields.owners,InitialMaskField.owners,dimensions,Function.update])
   (by rfl) (by rfl) (by rfl)
 have h4:=seedRun (afterResidual tab R N r w) w hw (by rfl) (by rfl) (by rfl) (by rfl)
 have h5:=copyForward .weight (afterSeed tab R N r w) (bits w 1)
   (by rfl) (by rfl) (by rfl) (by rfl)
 have h6:=copyReverse .oneRev (afterWeight tab R N r w) (bits w 1)
   (by rfl) (by rfl) (by rfl) (by rfl)
 have h7:=weightsRun (afterOneRev tab R N r w) (rad R N) w (by
   intro j
   cases j with
   | axis i=>fin_cases i <;> simp [afterOneRev,afterWeight,afterSeed,afterResidual,afterTarget,afterTokens,reverseDst,forwardDst,copySlot,weightsSlot,count,raw,owners,PivotTokenFields.owners,InitialMaskField.owners,dimensions,AuxiliaryCostWire.input,AuxiliaryCostWire.cfg,AuxiliaryCostWire.owners,rad,Function.update]
   | unit=>rfl
   | weight=>rfl
   | out=>rfl
   | temp k=>rfl)
 rw [costs_unit] at h7
 have h8:=markersRun (afterWeights tab R N r w) (by rfl) (by rfl) (by rfl)
 have H:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7) h8
 simpa only [prepClock,List.length_replicate,bits_length,ready,afterWeights,afterOneRev,afterWeight,afterSeed,afterResidual,afterTarget,weightWord] using H

end SharpSparseBases.Algorithm.Binary.DirectPivotHost
