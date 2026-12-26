module
public import SharpSparseBases.AlgorithmMachineClassRawQuery
public import SharpSparseBases.AlgorithmMachineRawRationalGlobal
import Mathlib.Tactic
/-! Static physical aliases from the actual raw global owner maps.
Class radix and size slots use reversed finite axis names. Actual
source incidence/residual and zero seeds are shared; cleared source
trial cost words are never aliases of the class-only D/weights. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassRawHandoff
open Turing StackLinker
variable {d:ℕ}
abbrev H (d:ℕ):=d+2
abbrev AuxBank (d:ℕ):=RawGlobalReady.Bank d ⊕ ClassRawQuery.Bank (H d)
abbrev RatBank (d:ℕ):=RawRationalGlobal.Bank d ⊕ ClassRawQuery.Bank (H d)
def auxSlot:ClassRawQuery.Bank (H d)→AuxBank d
  | .axis i=>.inl (.ready (.raw (RawSmallPrep.maskSlot (.axis i.rev))))
  | .radix i=>.inl (.ready (.raw (RawSmallPrep.maskSlot (.radix i.rev))))
  | .unit=>.inl (.ready (RawAuxiliaryReady.costSlot .unit))
  | .static .incidence=>.inl (RawGlobalReady.trialSlot true .incidence)
  | .static .residual=>.inl (RawGlobalReady.trialSlot true .residual)
  | .static .zeroNum=>.inl (RawGlobalReady.trialSlot true .zeroNum)
  | .static .zeroCount=>.inl (RawGlobalReady.trialSlot true .zeroCount)
  | k=>.inr k
def ratSlot:ClassRawQuery.Bank (H d)→RatBank d
  | .axis i=>.inl (.ready (.raw (RawRationalInput.maskSlot (.axis i.rev))))
  | .radix i=>.inl (.ready (.raw (RawRationalInput.maskSlot (.radix i.rev))))
  | .unit=>.inl (.ready (RawRationalReady.costSlot .unit))
  | .static .incidence=>.inl (RawRationalGlobal.trialSlot true .incidence)
  | .static .residual=>.inl (RawRationalGlobal.trialSlot true .residual)
  | .static .zeroNum=>.inl (RawRationalGlobal.trialSlot true .zeroNum)
  | .static .zeroCount=>.inl (RawRationalGlobal.trialSlot true .zeroCount)
  | k=>.inr k
def auxBack:AuxBank d→ClassRawQuery.Bank (H d)
  | .inr k=>k
  | .inl (.ready (.raw (.expand (.unary j))))=>if hj:0<j.val then .axis (Fin.rev ⟨j.val-1,by unfold H; have hj2:=j.isLt; change j.val<d+3 at hj2; omega⟩) else .unit
  | .inl (.ready (.raw (.masks (.radix j))))=>.radix j.rev
  | .inl (.ready (.raw (.masks .residual)))=>.static .residual
  | .inl (.ready (.raw (.incidence (.thin .output))))=>.static .incidence
  | .inl (.ready (.cost .zeroNum))=>.static .zeroNum
  | .inl (.ready (.cost .zeroCount))=>.static .zeroCount
  | _=>.unit
def ratBack:RatBank d→ClassRawQuery.Bank (H d)
  | .inr k=>k
  | .inl (.ready (.raw (.expand (.unary j))))=>if hj:0<j.val then .axis (Fin.rev ⟨j.val-1,by unfold H; have hj2:=j.isLt; change j.val<d+3 at hj2; omega⟩) else .unit
  | .inl (.ready (.raw (.masks (.radix j))))=>.radix j.rev
  | .inl (.ready (.raw (.masks .residual)))=>.static .residual
  | .inl (.ready (.raw (.incidence (.thin .output))))=>.static .incidence
  | .inl (.ready (.cost .zeroNum))=>.static .zeroNum
  | .inl (.ready (.cost .zeroCount))=>.static .zeroCount
  | _=>.unit
theorem aux_inverse:Function.LeftInverse (auxBack (d:=d)) auxSlot:=by
  intro k;cases k with
  | axis i=>simp [auxSlot,auxBack,RawSmallPrep.maskSlot,RawSmallPrep.axisIndex]; apply Fin.ext; simp [Fin.val_rev,H]; omega
  | radix i=>simp [auxSlot,auxBack,RawSmallPrep.maskSlot]
  | static f=>cases f <;> rfl
  | _=>rfl
theorem rat_inverse:Function.LeftInverse (ratBack (d:=d)) ratSlot:=by
  intro k;cases k with
  | axis i=>simp [ratSlot,ratBack,RawRationalInput.maskSlot,RawRationalInput.axisIndex]; apply Fin.ext; simp [Fin.val_rev,H,RawRationalReady.h]; omega
  | radix i=>simp [ratSlot,ratBack,RawRationalInput.maskSlot]
  | static f=>cases f <;> rfl
  | _=>rfl
def auxLayout (d:ℕ):Layout (ClassRawQuery.Alphabet (H d)) (fun _:AuxBank d=>Bool):=
  ⟨⟨auxSlot,aux_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def ratLayout (d:ℕ):Layout (ClassRawQuery.Alphabet (H d)) (fun _:RatBank d=>Bool):=
  ⟨⟨ratSlot,rat_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
theorem aux_trial_cost_distinct (f:TrialEvaluate.Field) (h:f=.weights∨f=.D) (k:ClassRawQuery.Bank (H d)):
    auxSlot k≠.inl (RawGlobalReady.trialSlot true f):=by
  rcases h with rfl|rfl <;> cases k <;> try (intro e;cases e)
  all_goals rename_i f;cases f <;> intro e <;> cases e
theorem rat_trial_cost_distinct (f:TrialEvaluate.Field) (h:f=.weights∨f=.D) (k:ClassRawQuery.Bank (H d)):
    ratSlot k≠.inl (RawRationalGlobal.trialSlot true f):=by
  rcases h with rfl|rfl <;> cases k <;> try (intro e;cases e)
  all_goals rename_i f;cases f <;> intro e <;> cases e
end SharpSparseBases.Algorithm.Binary.ClassRawHandoff
