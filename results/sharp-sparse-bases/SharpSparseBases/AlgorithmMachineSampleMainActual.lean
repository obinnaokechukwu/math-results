module
public import SharpSparseBases.AlgorithmMachineAdaptiveSamplePark
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource AxisClearedWeights
open SampleOuterLoop
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem sample_main_actual (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A w:ℕ) (r:Finset (Fin C))
    (hr:r.Nonempty) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) (P Tg:ℕ) (hP:r.card≤P)
    (req:List Recount.Request):
    let rad:=axisSizes R N order
    let res:=Bitmap.mask r
    let jobs:=SampleParameterOrder.jobs d r.card
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let group:=fun v b=>TrialList.sourceBoxes O (sampledLengthsTrial order ho seed E globalN A v r b hN costMid costLast)
    let static:=sampleStatic rad w globalN A C req
    (∀q∈jobs,∀old:List (List Bool),∃n≤Tg,
       let src:=SampleGroupAttempt.rawWords rad q.2 w globalN A q.1 C r.card req res
       Ticks (TM2.step (SampleGroupAttempt.machine d)) n
         (SampleGroupAttempt.input src (TrialList.queueWire old))
         ⟨none,none,SampleGroupAttempt.owners src (TrialList.queueWire (group q.1 q.2++old))⟩)→
    ∃t≤(2*res.length+3)+(r.card+2)+SampleRawParams.copyPrice d r.card+d+2+
      (r.card+1)*r.card^d*LengthOdometerLoop.stageClock (d+1) (r.card+1)+2+
      jobs.length*(decodeP d P+(Tg+DecoderScratch d*(P+1)+3))+3,∃z,
      Ticks (TM2.step (sampleMain d)) t ⟨some .seed,none,initialOwners res static⟩ ⟨none,none,z⟩ ∧
      z (.params .res)=res ∧
      z (.group .queue)=TrialList.queueWire (TrialList.sourceBoxes O (allSampleTrials order ho seed E globalN A r hN costMid costLast)) ∧
      ∀x,x≠SampleGroupAttempt.Bank.queue→z (.group x)=static x:=by
  intro rad res jobs O group static hGroup
  apply main_source_frame (rearmMachine (liftedGroup d)) (.run (.run (SampleGroupAttempt.start d))) .queue static rfl
    order ho seed E globalN A r hr hN costMid costLast P (Tg+DecoderScratch d*(P+1)+3) hP
  intro base hRes hR hStatic q hq tail old
  have hBlank:∀k:GBank d,SampleGroupAttempt.keep k=false→base (.group k)=[]:=by
    intro k hk
    have hn:k≠SampleGroupAttempt.Bank.queue:=by intro e;subst k;cases hk
    exact (hStatic k hn).trans (sample_static_blank rad w globalN A C req k hk)
  have hSrc:=sample_group_source rad w A req res r.card q.1 q.2 base hRes hR hStatic
  obtain ⟨n,hn,hRun⟩:=hGroup q hq old
  dsimp at hRun
  rw [←hSrc] at hRun
  have hv: q.1≤P := (jobs_valid d r.card q hq).1.trans hP
  have hb:∀i,q.2 i≤P:=fun i=>((jobs_valid d r.card q hq).2 i).2.trans hP
  obtain ⟨t,ht,H⟩:=lifted_group_rearm base tail (TrialList.queueWire old)
    (TrialList.queueWire (group q.1 q.2++old)) q.1 q.2 hBlank P n hv hb hRun
  exact ⟨t,by omega,H⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
