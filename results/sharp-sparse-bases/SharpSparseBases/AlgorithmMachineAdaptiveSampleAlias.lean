module
public import SharpSparseBases.AlgorithmMachineSampleOuterGroup
public import SharpSparseBases.AlgorithmMachineSampleMainFrame
public import SharpSparseBases.AlgorithmMachineAdaptiveActualPivot
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
variable {d:ℕ} {X:Type} [DecidableEq X]
abbrev SampleBank d:=SampleOuterLoop.Bank d (SampleOuterLoop.GBank d)
def sampleProtected (side:Bool):SampleBank d→Option (Bank d X)
 | .params .res=>some (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))
 | .group (.source (.axis i))=>some (.inl (.ready (.raw (RawRationalInput.maskSlot (.axis i)))))
 | .group (.source (.radix i))=>some (.inl (.ready (.raw (RawRationalInput.maskSlot (.radix i)))))
 | .group (.source .C)=>some (.inl (.ready (.raw (RawRationalInput.maskSlot .targets))))
 | .group (.source .A)=>some (.inl (RawRationalGlobal.AKey d))
 | .group (.source .Nbits)=>some (.inl (.ready (RawRationalReady.costSlot .seedWord)))
 | .group (.source .unit)=>some (.inl (.ready (RawRationalReady.costSlot .unit)))
 | .group (.source .zero)=>some (.inl (.ready (RawRationalReady.costSlot .zeroNum)))
 | .group (.source .zeroCount)=>some (.inl (.ready (RawRationalReady.costSlot .zeroCount)))
 | .group (.source .incidence)=>some (.inl (RawRationalGlobal.trialSlot true .incidence))
 | .group .queue=>some (AdaptiveFamilyCompose.candidateKey d X)
 | _=>none
def sampleAlias (j:SampleBank d↪X) (side:Bool) (k:SampleBank d):Bank d X:=
  (sampleProtected side k).getD (.inr (.inr (j k)))
def sampleKeep (k:SampleBank d):Bool:=(sampleProtected (X:=Unit) false k).isSome
omit [DecidableEq X] in
theorem sampleProt_disjoint (side:Bool) (k:SampleBank d) (x:X):
    sampleProtected side k≠some (.inr (.inr x)):=by
  cases side <;> cases k with
  | params k=>cases k <;> simp [sampleProtected,roundSlot,RoundRawHandoff.slot,DynamicLoop.swap,DynamicRound.residualBank]
  | decode k=>simp [sampleProtected]
  | group k=>cases k with
    | source k=>cases k <;> simp [sampleProtected]
    | _=>simp [sampleProtected,AdaptiveFamilyCompose.candidateKey,roundSlot,RoundRawHandoff.slot]
set_option linter.unusedSimpArgs false in
omit [DecidableEq X] in
theorem sampleProt_inj (side:Bool) (a b:SampleBank d)
    (h:sampleProtected (X:=X) side a=sampleProtected side b)
    (ha:(sampleProtected (X:=X) side a).isSome=true):a=b:=by
  cases a with
  | decode _=>simp [sampleProtected] at ha
  | params p=>
    cases p <;> simp [sampleProtected] at ha
    case res=>
      cases b with
      | params p=>cases p <;> simp_all [sampleProtected]
      | decode _=>simp [sampleProtected] at h
      | group p=>cases p with
        | source p=>cases p <;> cases side <;> simp_all [sampleProtected,roundSlot,RoundRawHandoff.slot,DynamicLoop.swap,DynamicRound.residualBank,
            RawRationalInput.maskSlot,RawRationalReady.costSlot,RawRationalGlobal.trialSlot,RawRationalReady.trialSlot,
            RawRationalGlobal.AKey,RawRationalGlobal.retainedKey,RawRationalInput.incidenceSlot,RawRationalReady.rawHeader]
        | _=>cases side <;> simp_all [sampleProtected,AdaptiveFamilyCompose.candidateKey,roundSlot,RoundRawHandoff.slot,DynamicLoop.swap,DynamicRound.residualBank]
  | group p=>
    cases b with
    | decode _=>simp_all [sampleProtected]
    | params b=>cases b <;> cases p with
      | source p=>cases p <;> cases side <;> simp_all [sampleProtected,roundSlot,RoundRawHandoff.slot,DynamicLoop.swap,DynamicRound.residualBank,
            RawRationalInput.maskSlot,RawRationalReady.costSlot,RawRationalGlobal.trialSlot,RawRationalReady.trialSlot,
            RawRationalGlobal.AKey,RawRationalGlobal.retainedKey,RawRationalInput.incidenceSlot,RawRationalReady.rawHeader]
      | _=>cases side <;> simp_all [sampleProtected,AdaptiveFamilyCompose.candidateKey,roundSlot,RoundRawHandoff.slot,DynamicLoop.swap,DynamicRound.residualBank]
    | group q=>
      cases p with
      | source p=>
        cases q with
        | source q=>
          cases p <;> cases q <;> simp_all [sampleProtected,RawRationalInput.maskSlot,RawRationalReady.costSlot,
            RawRationalGlobal.trialSlot,RawRationalReady.trialSlot,RawRationalGlobal.AKey,
            RawRationalInput.axisIndex_injective.eq_iff,RawRationalInput.axis_target_ne,RawRationalGlobal.retainedKey,
            RawRationalInput.incidenceSlot,RawRationalReady.rawHeader]
          exact RawRationalInput.axis_target_ne _ h.symm
        | _=>cases p <;> simp_all [sampleProtected,AdaptiveFamilyCompose.candidateKey,roundSlot,RoundRawHandoff.slot]
      | queue=>
        cases q with
        | source q=>cases q <;> simp_all [sampleProtected,AdaptiveFamilyCompose.candidateKey,roundSlot,RoundRawHandoff.slot]
        | _=>simp_all [sampleProtected]
      | _=>simp [sampleProtected] at ha
omit [DecidableEq X] in
theorem sampleAlias_inj (j:SampleBank d↪X) (side:Bool):Function.Injective (sampleAlias j side):=by
  intro a b h
  unfold sampleAlias at h
  cases ha:sampleProtected (X:=X) side a <;> cases hb:sampleProtected (X:=X) side b
  · rw [ha,hb] at h
    exact j.injective (Sum.inr.inj (Sum.inr.inj h))
  · rename_i v
    have he:(.inr (.inr (j a)):Bank d X)=v:=by simpa [ha,hb] using h
    exact False.elim (sampleProt_disjoint side b (j a) (hb.trans (congrArg some he.symm)))
  · rename_i v
    have he:v=(.inr (.inr (j b)):Bank d X):=by simpa [ha,hb] using h
    exact False.elim (sampleProt_disjoint side a (j b) (ha.trans (congrArg some he)))
  · have he:sampleProtected (X:=X) side a=sampleProtected side b:=by
      rw [ha,hb];exact congrArg some (by simpa [ha,hb] using h)
    exact sampleProt_inj side a b he (by simp [ha])
def sampleLayout (j:SampleBank d↪X) (side:Bool):Layout (SampleOuterLoop.Alphabet d (SampleOuterLoop.GBank d)) (Alphabet d X):=
 ⟨⟨sampleAlias j side,sampleAlias_inj j side⟩,fun _=>Equiv.refl Bool⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
