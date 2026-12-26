module
public import SharpSparseBases.AlgorithmMachineSampleGroupActual
public import SharpSparseBases.AlgorithmMachineAdaptiveSampleFinite
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d:ℕ} {X:Type} [DecidableEq X] {R N C:ℕ} {Z:Fin d→Type}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
noncomputable def sampleParkP (d S:ℕ):ℕ:=sampleParkBudget d S (sampleGroupTime d S) (sampleCalls d)
theorem sample_branch_ready (j:SampleBank d↪X) (g:SingletonGenerator.Bank (d+2)↪X) (p:X)
    (hDisjoint:∀k,j k≠g (.scan .out)) (hDisjointP:∀k,j k≠p)
    (save:X) (hSave:g (.scan .out)≠save) (hpSave:p≠save) (side:Bool)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup) (seed:∀i,Z i)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2)))
    (hC:0<C) (hN:0<N) (hE:∀c,inc c≠[])
    (current:GridBox R N Z) (r:Finset (Fin C)) (hr:r.Nonempty) (s:Bank d X→List Bool):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=weightedWidth N sizes qs fr
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let E:=orderedThin inc
    let A:=actualA (sourceVolume (R:=R) (Z:=Z)) E
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let singles:=TrialList.sourceBoxes O (allSingleTrials order E r mid last)
    let pivots:=TrialList.sourceBoxes O (allPivotTrials order E r mid last)
    let samples:=TrialList.sourceBoxes O (allSampleTrials order ho seed E N A r hN mid last)
    let s1:=Function.update s (AdaptiveFamilyCompose.singleKey g) (TrialList.queueWire singles)
    let s2:=Function.update s1 (AdaptiveFamilyCompose.pivotKey p) (TrialList.queueWire pivots)
    let s3:=Function.update s2 (AdaptiveFamilyCompose.candidateKey d X) (TrialList.queueWire samples)
    ready save (cleanInvariant (X:=X) order inc fr (2*u+1)) O u
      (common fr) (RawRationalCosts.values sizes fr) req side current r s→
    ∃t≤sampleParkP d S,Ticks (TM2.step (sampleMachine j side)) t
      ⟨some (sampleStart d),none,s2⟩ ⟨none,none,s3⟩:=by
  intro sizes qs S u O req E A mid last singles pivots samples s1 s2 s3 h
  have hReady:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) O u
    (common fr) (RawRationalCosts.values sizes fr) req side current r s:=⟨h.1.1,h.2⟩
  have hReady':ready save (literalInvariant (X:=X) order inc fr (2*u+1)) O u
    (common fr) (RawRationalCosts.values sizes fr) req side current r s1:=
    AdaptiveFamilyCompose.ready_scratch_update save (g (.scan .out)) hSave order inc fr u side current r s hReady
      (TrialList.queueWire singles)
  have hReady'':ready save (literalInvariant (X:=X) order inc fr (2*u+1)) O u
    (common fr) (RawRationalCosts.values sizes fr) req side current r s2:=
    AdaptiveFamilyCompose.ready_scratch_update save p hpSave order inc fr u side current r s1 hReady'
      (TrialList.queueWire pivots)
  have hScratch:∀k,s2 (.inr (.inr (j k)))=[]:=by
    intro k
    change Function.update (Function.update s (AdaptiveFamilyCompose.singleKey g) (TrialList.queueWire singles))
      (AdaptiveFamilyCompose.pivotKey p) (TrialList.queueWire pivots) (.inr (.inr (j k)))=[]
    unfold AdaptiveFamilyCompose.singleKey AdaptiveFamilyCompose.pivotKey
    rw [Function.update_of_ne (fun e=>hDisjointP k (Sum.inr.inj (Sum.inr.inj e))),
      Function.update_of_ne (fun e=>hDisjoint k (Sum.inr.inj (Sum.inr.inj e)))]
    exact h.1.2 (j k)
  have hPos:=AdaptiveFamilyCompose.source_axis_pos order ho seed hC hN inc hE
  exact sample_dynamic_parked j save side order ho hnd seed inc fr hR hZ hCN hsmall hPos hC hN hE
    current r hr s2 (sampleGroupTime d S) (sampleCalls d) (sample_main_calls d) hReady'' hScratch
    (sample_group_actual order ho hnd seed inc fr hR hZ hCN hsmall hPos hC hN hE r hr)
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
