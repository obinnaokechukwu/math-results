module
public import SharpSparseBases.AlgorithmMachineAuxiliaryIngress
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryIngress
open SharpSparseBases.Algorithm AdaptiveRationalHost
theorem padded_mono (d:ℕ) {S T:ℕ} (h:S≤T):paddedBound d S≤paddedBound d T:=by
  unfold paddedBound
  have H:=AuxiliaryHeader.upper_mono d h
  gcongr
theorem ambient_mono (d:ℕ) {S T:ℕ} (h:S≤T):ambientBound d S≤ambientBound d T:=by
  unfold ambientBound
  gcongr
theorem round_mono (d:ℕ) {S T:ℕ} (h:S≤T):roundBound d S≤roundBound d T:=by
  unfold roundBound
  have hu:=AuxiliaryHeader.upper_mono d h
  have ha:=ambient_mono d h
  have hp:=padded_mono d h
  apply bound_mono <;> gcongr
theorem singleton_mono (d:ℕ) {S T:ℕ} (h:S≤T):singletonParkBound d S≤singletonParkBound d T:=by
  have hu:=AuxiliaryHeader.upper_mono d h
  have ha:=ambient_mono d h
  have hp:=padded_mono d h
  have hs:singletonAmbient d S≤singletonAmbient d T:=by
    unfold singletonAmbient
    gcongr
  unfold singletonParkBound singletonParkPrice singletonBound RawSingleton.clockP RawSingleton.positiveP
    GridRawClassProvisionLink.rawClassPrepP GridClassProvisionLink.trialP SingleMaskEnum.oneClock
    CandidateBuild.totalClock CandidateBuild.clock CandidateBuild.zeroClock WeightScan.clock MaskCount.clock RecordEmit.clock
  gcongr
theorem all_clock_mono (d Tp Ts:ℕ) {S T:ℕ} (h:S≤T):
    AdaptiveFamilyCompose.allInputRawClock d S Tp Ts≤AdaptiveFamilyCompose.allInputRawClock d T Tp Ts:=by
  have ha:=ambient_mono d h
  have hp:=padded_mono d h
  have hs:=singleton_mono d h
  have hr:=round_mono d h
  have hh:=RawRationalGlobal.polyPrice_mono (d:=d) hp
  unfold AdaptiveFamilyCompose.allInputRawClock totalBound AdaptiveScheduler.loopClock
    AdaptiveFamilyCompose.generatorBound AdaptiveFamilyCompose.familyJoinBound AdaptiveFamilyCompose.price
    RawGuard.price FixedPower.clock FixedPower.roundClock
  gcongr
theorem ingress_mono (d:ℕ) {L L' w w':ℕ} (hL:L≤L') (hw:w≤w'):
    ingressPrice d L w ≤ ingressPrice d L' w':=by
  unfold ingressPrice FramedPark.price AuxiliaryHeader.price RawWeight.price AuxiliaryWeightBinary.price
    AuxiliaryWeightMachine.polyClock FixedPower.clock FixedPower.roundClock RatioLog.hitClock
  gcongr
end SharpSparseBases.Algorithm.Binary.AuxiliaryIngress
