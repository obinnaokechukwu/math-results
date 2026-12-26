module
public import SharpSparseBases.AlgorithmMachinePivotRawPreparedSource
public import SharpSparseBases.AlgorithmMachineFramedPark
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilyClean
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotRawAttemptRoute
variable {d:ℕ} {X:Type} [DecidableEq X]
def pivotProtected (side:Bool):PivotRawPrepared.Bank d→Option (Bank d X)
 | .raw (.axis i)=>some (.inl (.ready (.raw (RawRationalInput.maskSlot (.axis i)))))
 | .raw (.cap i)=>some (.inl (.ready (.raw (RawRationalInput.maskSlot (.radix i)))))
 | .raw .count=>some (.inl (.ready (.raw (RawRationalInput.maskSlot .targets))))
 | .raw .unit=>some (.inl (.ready (RawRationalReady.costSlot .unit)))
 | .raw .zero=>some (.inl (.ready (RawRationalReady.costSlot .zeroCount)))
 | .raw .weight=>some (.inl (.ready (RawRationalReady.costSlot (.cleared (lastAxis d)))))
 | .raw .weights=>some (.inl (RawRationalGlobal.trialSlot true .weights))
 | .raw .incidence=>some (.inl (RawRationalGlobal.trialSlot true .incidence))
 | .raw .residual=>some (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))
 | _=>none
def pivotAlias (j:PivotRawPrepared.Bank d↪X) (side:Bool) (k:PivotRawPrepared.Bank d):Bank d X:=
  (pivotProtected side k).getD (.inr (.inr (j k)))
def pivotKeep (k:PivotRawPrepared.Bank d):Bool:=
  match k with
  | .raw (.axis _) | .raw (.cap _) | .raw .count | .raw .unit | .raw .zero |
    .raw .weight | .raw .weights | .raw .incidence | .raw .residual=>true
  | _=>decide (k=PivotRawPrepared.outKey d)
omit [DecidableEq X] in
theorem pivotProt_disjoint (side:Bool) (k:PivotRawPrepared.Bank d) (x:X):
    pivotProtected side k≠some (.inr (.inr x)):=by
  cases side <;> cases k with
  | raw k=>cases k <;> simp [pivotProtected,roundSlot,RoundRawHandoff.slot,DynamicLoop.swap,DynamicRound.residualBank]
  | _=>simp [pivotProtected]
omit [DecidableEq X] in
theorem pivotProt_inj (side:Bool) (a b:PivotRawPrepared.Bank d) (h:pivotProtected (X:=X) side a=pivotProtected side b)
    (ha:(pivotProtected (X:=X) side a).isSome=true):a=b:=by
  cases a with
  | raw a=>
    cases b with
    | raw b=>
      cases side <;> cases a <;> cases b <;>
        simp_all [pivotProtected,roundSlot,RoundRawHandoff.slot,DynamicLoop.swap,DynamicRound.residualBank,
          RawRationalInput.maskSlot,RawRationalReady.costSlot,RawRationalGlobal.trialSlot,
          RawRationalInput.axisIndex_injective.eq_iff,RawRationalInput.axis_target_ne,RawRationalGlobal.retainedKey,RawRationalInput.incidenceSlot]
      all_goals exact RawRationalInput.axis_target_ne _ h.symm
    | _=>cases a <;> simp_all [pivotProtected]
  | _=>simp [pivotProtected] at ha
omit [DecidableEq X] in
theorem pivotAlias_inj (j:PivotRawPrepared.Bank d↪X) (side:Bool):Function.Injective (pivotAlias j side):=by
  intro a b h
  unfold pivotAlias at h
  cases ha:pivotProtected (X:=X) side a <;> cases hb:pivotProtected (X:=X) side b
  · rw [ha,hb] at h
    exact j.injective (Sum.inr.inj (Sum.inr.inj h))
  · rename_i v
    have he:(.inr (.inr (j a)):Bank d X)=v:=by simpa [ha,hb] using h
    exact False.elim (pivotProt_disjoint side b (j a) (hb.trans (congrArg some he.symm)))
  · rename_i v
    have he:v=(.inr (.inr (j b)):Bank d X):=by simpa [ha,hb] using h
    exact False.elim (pivotProt_disjoint side a (j b) (ha.trans (congrArg some he)))
  · have he:pivotProtected (X:=X) side a=pivotProtected side b:=by
      rw [ha,hb];exact congrArg some (by simpa [ha,hb] using h)
    exact pivotProt_inj side a b he (by simp [ha])
def pivotLayout (j:PivotRawPrepared.Bank d↪X) (side:Bool):Layout (PivotRawPrepared.Alphabet d) (Alphabet d X):=
  ⟨⟨pivotAlias j side,pivotAlias_inj j side⟩,fun _=>Equiv.refl Bool⟩
omit [DecidableEq X] in
theorem pivot_key (j:PivotRawPrepared.Bank d↪X) (side:Bool):
    (pivotLayout j side).slot (PivotRawPrepared.outKey d)=AdaptiveFamilyCompose.pivotKey (j (PivotRawPrepared.outKey d)):=rfl
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
