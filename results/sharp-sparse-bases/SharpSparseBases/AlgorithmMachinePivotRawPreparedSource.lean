module
public import SharpSparseBases.AlgorithmMachinePivotRawPrepared
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRawPrepared
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotRawAttemptRoute PivotRawAttemptMachine
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem rad_eq (b:Fin d→ℕ) (R N:ℕ):
  PivotRawParams.forwardRad b R N=forwardRad R N b:=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact (rad_row R N b).symm
  · refine Fin.lastCases ?_ (fun j=>?_) j
    · simpa [PivotRawParams.forwardRad,lastAxis] using (rad_last R N b).symm
    · simpa [PivotRawParams.forwardRad,middleAxis] using (rad_middle R N b j).symm
theorem dims_positive (b:Fin d→ℕ) (R r:ℕ) (hR:2≤R) (hb:∀i,0<b i):
    ∀i,0 < PivotParameterOrder.physicalRad b R r i:=by
  intro i
  have h:(PivotParameterOrder.physicalRad b R r i)∈(List.ofFn fun j=>(PivotParameterOrder.physicalRad b R r) j.rev):=
    List.mem_ofFn.mpr ⟨i.rev,by simp⟩
  rw [PivotParameterOrder.physical_list] at h
  simp only [List.mem_append,List.mem_cons] at h
  rcases h with (h|h)|h
  · omega
  · obtain ⟨j,e⟩:=List.mem_ofFn.mp h
    rw [←e];exact hb j
  · simp at h;omega
theorem dims_bound (b:Fin d→ℕ) (R r P:ℕ) (hR:R≤P) (hr:r≤P) (hb:∀i,b i≤P):
    ∀i,PivotParameterOrder.physicalRad b R r i≤P+1:=by
  intro i
  have h:(PivotParameterOrder.physicalRad b R r i)∈(List.ofFn fun j=>(PivotParameterOrder.physicalRad b R r) j.rev):=
    List.mem_ofFn.mpr ⟨i.rev,by simp⟩
  rw [PivotParameterOrder.physical_list] at h
  simp only [List.mem_append,List.mem_cons] at h
  rcases h with (h|h)|h
  · omega
  · obtain ⟨j,e⟩:=List.mem_ofFn.mp h
    rw [←e];exact (hb j).trans (Nat.le_succ _)
  · simp at h;omega
def paramBudget (d P:ℕ):ℕ:=
 (d+2)*(2*P+4)+1+1+(2*P+3)+(P+2)+1+
 (P+1)^(d+3)*LengthOdometerLoop.stageClock (d+3) (P+1)+2
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem parameter_source (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (remaining:Finset (Fin C))
    (P:ℕ) (hR:0<R) (hRP:R≤P) (hNP:N≤P) (hCP:C≤P) (hb:∀i,b i≤P) (hbp:∀i,0<b i):
    let rad:=forwardRad R N b
    let jobs:=PivotParameterOrder.attempts R remaining.card (canonical b rz)
    let res:=Bitmap.mask remaining
    ∃t≤paramBudget d P,∃a,Ticks (TM2.step PivotRawParams.machine) t (PivotRawParams.input rad res)
      ⟨none,none,a⟩ ∧ a (PivotRawParams.outKey d)=PivotAttemptCycle.paramWire rz jobs ∧
      (∀i,a (.radix i)=List.replicate (rad i-1) false) ∧ a .residual=res:=by
  intro rad jobs res
  have hrad:=rad_eq b R N
  have hr:remaining.card≤P:=(by simpa using Finset.card_le_univ remaining : remaining.card≤C).trans hCP
  have hcount:ResidualUnary.ones res=remaining.card:=MaskCount.ones_mask remaining
  have hres:res.length=C:=by simp [res,Bitmap.mask]
  have hp:=PivotRawParams.copy_price_bound rad P (rad_upper b P hRP hNP hb)
  by_cases h:R=1
  · subst R
    obtain ⟨a,hRun,hOut,hRad,hRes⟩:=PivotRawParams.encoded_empty b N res
    rw [hrad] at hRun hRad
    have hj:jobs=[]:=by simp [jobs,PivotParameterOrder.attempts]
    refine ⟨_,?_,a,hRun,?_,hRad,hRes⟩
    · unfold paramBudget
      change PivotRawParams.copyPrice rad+3≤_
      omega
    · rw [hj];exact hOut
  · have hR2:2≤R:=by omega
    obtain ⟨t,ht,a,hRun,hOut,hRad,hRes⟩:=PivotRawParams.encoded_source rz R N (P+1) res hR2
      (dims_positive b R _ hR2 hbp) (dims_bound b R _ P hRP (by rw [hcount];exact hr) hb)
    rw [hrad] at ht hRun hRad
    have hJobs:(PivotParameterOrder.attempts R (ResidualUnary.ones res) (fun i=>List.ofFn (rz i).symm))=jobs:=by rw [hcount];rfl
    rw [hJobs] at ht hOut
    have hj:jobs.length≤(P+1)^(d+3):=by
      change (PivotParameterOrder.attempts R remaining.card (fun i=>List.ofFn (rz i).symm)).length≤_
      rw [PivotParameterOrder.attempts_length]
      have hprod:(∏i,b i)≤(P+1)^d:=by
        exact (Finset.prod_le_prod (fun i _=>(hb i).trans (Nat.le_succ _))).trans_eq (by simp)
      calc
        (remaining.card+1)*(∏i,b i)*R*(R-1)≤(P+1)*(P+1)^d*(P+1)*(P+1):=by gcongr <;> omega
        _=(P+1)^(d+3):=by rw [pow_add,pow_succ,pow_succ,pow_succ,pow_zero];ring
    refine ⟨t,ht.trans ?_,a,hRun,hOut,hRad,hRes⟩
    unfold paramBudget
    rw [hcount,hres]
    gcongr
theorem encoded_source (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)) (S P D W w:ℕ) (midWeights:Fin d→ℕ)
 (hw:AxisCompactWidth.pivotWidth d S P≤w) (hwpos:0<w) (hP:P<2^w)
 (hD:0<D) (hRpos:0<R) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
 (hb:∀j,b j≤P) (hbp:∀j,0<b j) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
 (hW:W≤2^AxisSelectedWeight.sourceWidth d S) (hmids:∀i,midWeights i≤2^AxisSelectedWeight.sourceWidth d S):
 let order:=canonical b rz
 let jobs:=PivotParameterOrder.attempts R remaining.card order
 let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
 let req:=Recount.sourceRequests labels incidence
 let res:=Bitmap.mask remaining
 let rad:=forwardRad R N b
 let weights:=WeightScan.rawWeights w (labels.map (PivotBaseDot.axisWeight D midWeights W))
 let tailLimit:=1+jobs.length*PivotAttemptCycle.stepSize labels.length
 let paramLimit:=jobs.length*PivotAttemptCycle.recordBudget d P+1
 let L:=PivotAttemptCycle.wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let U:=L+paramLimit
 let M:=PivotAttemptCycle.rawBudget (fun i=>rad i.rev) R N C P w L req res
 let cost:=PivotAttemptCycle.cycleBudget d P L U tailLimit M
 let raw:=PivotRawStatic.inputWords rad C w W weights (Recount.recountWire req) res
 let ready:=PivotRawStatic.seedWords raw
 let expected:=TrialList.queueWire ((allPivotTrials order E remaining (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D)).reverse.map
   (fun t=>Recount.sourceRow labels t.box))
 ∃t≤paramBudget d P+(2*w+5+PivotAllFanout.price PivotRawStatic.route ready)+jobs.length*cost+3,∃z,
   Ticks (TM2.step machine) t (input raw) ⟨none,none,z⟩ ∧ z (outKey d)=expected ∧
   (∀k,k≠.oneRev→k≠.sentinel→z (.raw k)=raw k):=by
  intro order jobs labels req res rad weights tailLimit paramLimit L U M cost raw ready expected
  obtain ⟨t,ht,a,hPRun,hStream,hRad,hRes⟩:=parameter_source b rz remaining P hRpos hR hN hC hb hbp
  obtain ⟨n,hn,hLoop⟩:=PivotAttemptCycle.encoded_all b rz E incidence hinc remaining S P D W w midWeights
    hw hwpos hP hD hR hC hN hNpos hb hDsize hW hmids
  obtain ⟨z,hZ,hOut,hFrame⟩:=encoded_attach rad C w W weights (Recount.recountWire req) res
    (PivotAttemptCycle.paramWire rz jobs) expected t n a hPRun hStream hRad hRes hLoop
  refine ⟨_,?_,z,hZ,hOut,hFrame⟩
  change n≤jobs.length*cost+2 at hn
  change t+(2*w+5+PivotAllFanout.price PivotRawStatic.route ready)+n+1≤_
  omega
end SharpSparseBases.Algorithm.Binary.PivotRawPrepared
