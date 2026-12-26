module
public import SharpSparseBases.AlgorithmMachineTwoFramePlanTrial
public import SharpSparseBases.AlgorithmMachineFiniteFanout

/-! A fixed finite routing map, independent of the source dimensions,
copies actual retained physical template words to the sample trial.
The target-bank enumeration is finite machine control, not a supplied
dynamic table. No source sample or row mask enters the frame. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFrameFanout
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open TwoFramePlanTrial TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
abbrev Child:=TwoSampleTrialMachine.Bank
abbrev S:=Fintype.card Key
abbrev D:=Fintype.card Child
noncomputable def keyEquiv:Key≃Fin S:=Fintype.equivFin Key
noncomputable def bankEquiv:Child≃Fin D:=Fintype.equivFin Child
noncomputable def slots:Fin D→Child:=bankEquiv.symm
theorem slot_injective:Function.Injective slots:=bankEquiv.symm.injective
noncomputable def route (j:Fin D):Fin S:=keyEquiv (plan (slots j))
abbrev Bank:=FiniteFanout.Bank Child S
abbrev Phase:=FiniteFanout.Phase D
abbrev Cfg:=FiniteFanout.Cfg Child S D
noncomputable def machine:=FiniteFanout.machine slots slot_injective route
noncomputable def src (N R r B k t:ℕ) (tab I M out:List Bool):Fin S→List Bool:=
  fun j=>TwoFramePlanTrial.value N R r B k t tab I M out (keyEquiv.symm j)
noncomputable def input (words:Fin S→List Bool):Cfg:=
  FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase D))) none (fun _=>[]) words
theorem pos:0<D:=Fintype.card_pos_iff.mpr ⟨.inr (.inr .out)⟩
theorem calls (p:Phase):stackCalls (machine p)≤3:=FiniteFanout.calls slots slot_injective route p
noncomputable def price (words:Fin S→List Bool):ℕ:=LocalRouteCopy.priceFrom route ⟨0,pos⟩ words
theorem encoded (words:Fin S→List Bool):
    ∃ z,Ticks (TM2.step machine) (price words) (input words) z ∧
      z.l=some .done ∧ z.var=none ∧
      (∀ j,z.stk (.child j)=words (keyEquiv (plan j))) ∧
      (∀ j,z.stk (.source j)=words j) ∧ z.stk .work=[]:=by
  obtain ⟨z,h,hz,hv,hchild,_,hsrc,hw⟩:=FiniteFanout.encoded_active slots slot_injective route (fun _=>[]) words pos (fun _=>rfl)
  refine ⟨z,h,hz,hv,?_,hsrc,hw⟩
  intro j
  have hj:=hchild (bankEquiv j)
  change z.stk (.child (bankEquiv.symm (bankEquiv j)))=words (keyEquiv (plan (bankEquiv.symm (bankEquiv j)))) at hj
  rw [bankEquiv.symm_apply_apply] at hj
  exact hj
variable {N R r:ℕ}
theorem encoded_source (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (out:List Bool):
    let words:=src N R r B k t (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
        (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) out
    ∃ z,Ticks (TM2.step machine) (price words) (input words) z ∧
      z.l=some .done ∧ z.var=none ∧
      (∀ j,z.stk (.child j)=(TwoSampleTrialMachine.input T k B t hR hr out).stk j) ∧
      (∀ j,z.stk (.source j)=words j) ∧ z.stk .work=[]:=by
  intro words
  obtain ⟨z,h,hz,hv,hchild,hsrc,hw⟩:=encoded words
  refine ⟨z,h,hz,hv,?_,hsrc,hw⟩
  intro j
  rw [hchild j]
  change _=(TwoSampleTrialMachine.input T k B t hR hr out).stk j
  rw [TwoFramePlanTrial.exact_input]
  simp [words,src]
end SharpSparseBases.Algorithm.Binary.TwoFrameFanout
