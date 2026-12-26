module
public import SharpSparseBases.AlgorithmMachineSampleOuterSource
public import SharpSparseBases.AlgorithmMachineGreedyBoxSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleOuterLoop
open Turing StackLinker CountedStackCompiler ConditionalTM2 SharpSparseBases.Algorithm
variable {d:ℕ} {X Q:Type} [DecidableEq X]
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem source_flatMap (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ) (r:Finset (Fin C))
    (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ):
    allSampleTrials order ho seed E globalN A r hN costMid costLast=
      (SampleParameterOrder.jobs d r.card).flatMap (fun q=>
       sampledLengthsTrial order ho seed E globalN A q.1 r q.2 hN costMid costLast):=by
  unfold allSampleTrials SampleParameterOrder.jobs
  rw [List.flatMap_assoc]
  apply GridChosenSource.flatMap_congr
  intro v hv
  simp [List.flatMap_map]
omit [∀i,Fintype (Z i)] in
theorem boxLoop_source (order:List (Recount.Label R N Z)) (group:ℕ→(Fin d→ℕ)→List (Trial (Fin C) (GridBox R N Z)))
    (jobs:List (ℕ×(Fin d→ℕ))) (acc:List (List Bool)):
    boxLoop (fun v b=>TrialList.sourceBoxes order (group v b)) jobs acc=
      TrialList.sourceBoxes order (jobs.flatMap (fun q=>group q.1 q.2))++acc:=by
  induction jobs generalizing acc with
  | nil=>rfl
  | cons q jobs ih=>
    change boxLoop (fun v b=>TrialList.sourceBoxes order (group v b)) jobs
      (TrialList.sourceBoxes order (group q.1 q.2)++acc)=_
    rw [ih,List.flatMap_cons]
    simp [TrialList.sourceBoxes,List.reverse_append,List.map_append,List.append_assoc]

theorem main_source (child:Child d X Q) (start:Q) (queue:X) (static:X→List Bool) (hBlank:static queue=[])
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ) (r:Finset (Fin C))
    (hr:r.Nonempty) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) (P Tg:ℕ) (hP:r.card≤P):
    let res:=Bitmap.mask r
    let jobs:=SampleParameterOrder.jobs d r.card
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let group:=fun v b=>TrialList.sourceBoxes O (sampledLengthsTrial order ho seed E globalN A v r b hN costMid costLast)
    let out:=TrialList.queueWire (TrialList.sourceBoxes O (allSampleTrials order ho seed E globalN A r hN costMid costLast))
    (∀base:Bank d X→List Bool,base (.params .res)=res→base (.params .unary)=List.replicate r.card false→
      (∀x,x≠queue→base (.group x)=static x)→
      ∀q∈jobs,∀tail old,∃t≤Tg,Ticks (TM2.step child) t
      ⟨some start,none,decoded base tail queue (TrialList.queueWire old) q.1 q.2⟩
      ⟨none,none,state base tail queue (TrialList.queueWire (group q.1 q.2++old))⟩)→
    ∃t≤(2*res.length+3)+(r.card+2)+SampleRawParams.copyPrice d r.card+d+2+
      (r.card+1)*r.card^d*LengthOdometerLoop.stageClock (d+1) (r.card+1)+2+
      jobs.length*(decodeP d P+Tg)+3,∃z,
      Ticks (TM2.step (main child start queue)) t (input res static) ⟨none,none,z⟩ ∧
      z (.group queue)=out ∧ ∀x,x≠queue→z (.group x)=static x:=by
  intro res jobs O group out hGroup
  have hcount:ResidualUnary.ones res=r.card:=MaskCount.ones_mask r
  have hr':0<ResidualUnary.ones res:=by rw [hcount];exact Finset.card_pos.mpr hr
  obtain ⟨n,hn,base,hPrep,hRes,hR,hStatic⟩:=source_params child start queue res static hr' hBlank
  rw [hcount] at hn hPrep hR
  obtain ⟨m,hm,hLoop⟩:=encoded_box_jobs child start base queue group jobs []
    (fun q hq i=>(jobs_valid d r.card q hq).2 i |>.1)
    Tg (decodeP d P) (fun q hq=>decode_bound d r.card P hP q hq)
    (hGroup base hRes hR hStatic)
  obtain ⟨z,hZ,hZP,_⟩:=halt_to_next (idLayout d X) MainPhase.run (fun _=>.done)
    (machine child start) (main child start queue) (fun _=>rfl) hLoop
    (b:=⟨some (.run .next),none,state base (paramWire jobs) queue [false]⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have hStop:Ticks (TM2.step (main child start queue)) 1 (⟨some .done,none,z⟩:MainCfg d X Q) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨n+m+1,?_,z,ticks_join (ticks_join hPrep hZ) hStop,?_,?_⟩
  · omega
  · have H:=congrFun hZP (.group queue)
    change List.map id _=_ at H;rw [List.map_id] at H
    change z (.group queue)=state base [false] queue (TrialList.queueWire (boxLoop group jobs [])) (.group queue) at H
    rw [H]
    simp only [state,ite_true]
    unfold group
    rw [boxLoop_source,List.append_nil,←source_flatMap order ho seed E globalN A r hN costMid costLast]
  · intro x hx
    have H:=congrFun hZP (.group x);change List.map id _=_ at H;rw [List.map_id] at H
    change z (.group x)=state base [false] queue _ (.group x) at H
    rw [H]
    simpa [state,hx] using hStatic x hx
end SharpSparseBases.Algorithm.Binary.SampleOuterLoop
