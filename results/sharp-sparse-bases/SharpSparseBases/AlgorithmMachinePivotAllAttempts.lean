module
public import SharpSparseBases.AlgorithmMachinePivotAttemptUniform
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy
open PivotRawAttemptRoute PivotRawAttemptMachine LocalOdometer
open Turing ConditionalTM2
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
abbrev Job (R:ℕ) (Z:Fin d→Type):=ℕ×GridTuple Z×Fin R×ℕ
def paramWire {b:Fin d→ℕ} (rz:∀i,Z i≃Fin (b i)) (jobs:List (Job R Z)):List Bool:=
 jobs.flatMap (fun q=>PivotParameterOrder.keyRecord (PivotParameterOrder.attemptKey rz q))++[false]
def runTail (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
 (costMid:Fin d→ℚ) (costLast:ℚ) (jobs:List (Job R Z)) (tail:List Bool):List Bool:=
 jobs.foldl (fun acc q=>attemptNext order E remaining q.1 q.2.1 q.2.2.1 q.2.2.2 costMid costLast acc) tail
def resultTrial (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
 (costMid:Fin d→ℚ) (costLast:ℚ) (q:Job R Z):Option (Trial (Fin C) (GridBox R N Z)):=
 pivotCandidate (restrictRemaining E remaining) (dyadicClass (restrictRemaining E remaining) q.1)
  q.2.1 q.2.2.1 q.2.2.2 costMid costLast
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem param_cons {b:Fin d→ℕ} (rz:∀i,Z i≃Fin (b i)) (q:Job R Z) (jobs:List (Job R Z)):
 paramWire rz (q::jobs)=PivotParameterOrder.keyRecord (PivotParameterOrder.attemptKey rz q)++paramWire rz jobs:=by simp [paramWire,List.append_assoc]
omit [∀i,Fintype (Z i)] in
theorem result_exact (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
 (costMid:Fin d→ℚ) (costLast:ℚ):
 (PivotParameterOrder.attempts R remaining.card order).filterMap (resultTrial E remaining costMid costLast)=allPivotTrials order E remaining costMid costLast:=by
 unfold PivotParameterOrder.attempts allPivotTrials
 simp [List.filterMap_flatMap,List.filterMap_map,Function.comp_def,resultTrial]
set_option linter.unusedSectionVars false in
theorem runTail_exact (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
 (costMid:Fin d→ℚ) (costLast:ℚ) (jobs:List (Job R Z)) (tail:List Bool):
 runTail order E remaining costMid costLast jobs tail=
  ((jobs.filterMap (resultTrial E remaining costMid costLast)).reverse).flatMap
   (fun t=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) t.box))++tail:=by
 induction jobs generalizing tail with
 | nil=>rfl
 | cons q qs ih=>
   have h:runTail order E remaining costMid costLast (q::qs) tail=
     runTail order E remaining costMid costLast qs (attemptNext order E remaining q.1 q.2.1 q.2.2.1 q.2.2.2 costMid costLast tail):=rfl
   rw [h,ih]
   cases he:resultTrial E remaining costMid costLast q with
   | none=>have H:=he;unfold resultTrial at H;simp [he,attemptNext,H]
   | some t=>have H:=he;unfold resultTrial at H;simp [he,attemptNext,H,List.reverse_cons,List.flatMap_append,List.append_assoc]
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem queueWire_exact (xs:List (List Bool)):
 TrialList.queueWire xs=xs.flatMap (fun x=>true::FieldParse.wire x)++[false]:=by
 induction xs <;> simp_all [TrialList.queueWire,List.append_assoc]
theorem runTail_all (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
 (costMid:Fin d→ℚ) (costLast:ℚ):
 runTail order E remaining costMid costLast (PivotParameterOrder.attempts R remaining.card order) [false]=
 TrialList.queueWire ((allPivotTrials order E remaining costMid costLast).reverse.map
   (fun t=>Recount.sourceRow (GreedyBox.canonicalOrder order) t.box)):=by
 rw [runTail_exact,result_exact,queueWire_exact,List.flatMap_map]
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem jobs_valid (order:∀i,List (Z i)) (r:ℕ) (q:Job R Z)
 (hq:q∈PivotParameterOrder.attempts R r order):q.1≤r ∧ 0<q.2.2.2 ∧ q.2.2.2≤R-1:=by
 unfold PivotParameterOrder.attempts at hq
 obtain ⟨v,hv,qh⟩:=List.mem_flatMap.mp hq
 obtain ⟨z,hz,qh⟩:=List.mem_flatMap.mp qh
 obtain ⟨p,hp,qh⟩:=List.mem_flatMap.mp qh
 obtain ⟨s,hs,rfl⟩:=List.mem_map.mp qh
 have hv':=List.mem_range.mp hv
 have hs':=List.mem_range.mp hs
 change v≤r ∧ 0<s+1 ∧ s+1≤R-1;omega
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem param_length {b:Fin d→ℕ} (rz:∀i,Z i≃Fin (b i)) (P:ℕ) (jobs:List (Job R Z)) (hR:R≤P) (hb:∀i,b i≤P)
 (h:∀q∈jobs,q.1≤P∧q.2.2.2≤P):
 (paramWire rz jobs).length≤jobs.length*recordBudget d P+1:=by
 induction jobs with
 | nil=>simp [paramWire]
 | cons q qs ih=>
   have H:=h q (by simp)
   have ht:=record_budget (fields rz q.1 q.2.1 q.2.2.1 q.2.2.2) P (fields_bound b rz _ _ _ _ _ H.1 H.2 hR hb)
   rw [field_record] at ht
   have he:(q.1,q.2.1,q.2.2.1,q.2.2.2)=q:=by rcases q with ⟨_,_,_,_⟩;rfl
   rw [he] at ht
   have hq:=ih (fun a ha=>h a (by simp [ha]))
   rw [param_cons,List.length_append]
   rw [List.length_cons,Nat.add_mul];omega
set_option maxHeartbeats 4000000 in
theorem encoded_jobs (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)) (jobs:List (Job R Z))
 (S P D W w tailLimit paramLimit:ℕ) (midWeights:Fin d→ℕ) (tail:List Bool)
 (hw:AxisCompactWidth.pivotWidth d S P≤w) (hwpos:0<w) (hP:P<2^w)
 (hD:0<D) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
 (hb:∀j,b j≤P) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
 (hW:W≤2^AxisSelectedWeight.sourceWidth d S) (hmids:∀i,midWeights i≤2^AxisSelectedWeight.sourceWidth d S)
 (hValid:∀q∈jobs,q.1≤P∧0<q.2.2.2∧q.2.2.2≤R-1):
 let order:=canonical b rz
 let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
 let req:=Recount.sourceRequests labels incidence
 let res:=Bitmap.mask remaining
 let rad:=forwardRad R N b
 let weights:=WeightScan.rawWeights w (labels.map (PivotBaseDot.axisWeight D midWeights W))
 let L:=wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let U:=L+paramLimit
 let M:=rawBudget (fun i=>rad i.rev) R N C P w L req res
 let cost:=cycleBudget d P L U tailLimit M
 tail.length+jobs.length*stepSize labels.length≤tailLimit→(paramWire rz jobs).length≤paramLimit→
 ∃t≤jobs.length*cost+2,Ticks (TM2.step machine) t
 (input (staticWords rad C w W weights (Recount.recountWire req) res tail) (paramWire rz jobs))
 (cfg none none (state (staticWords rad C w W weights (Recount.recountWire req) res
   (runTail order E remaining (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D) jobs tail)) [false])):=by
 intro order labels req res rad weights L U M cost hTail hParam
 induction jobs generalizing tail with
 | nil=>
   let st:=staticWords rad C w W weights (Recount.recountWire req) res tail
   have h1:TM2.step machine (input st [false])=some (cfg (some .done) (some false) (state st [false])):=rfl
   have h2:TM2.step machine (cfg (some .done) (some false) (state st [false]))=some (cfg none none (state st [false])):=rfl
   exact ⟨2,by simp,ticks_join (ticks_one h1) (ticks_one h2)⟩
 | cons q qs ih=>
   obtain ⟨hv,hs,hquota⟩:=hValid q (by simp)
   let next:=attemptNext order E remaining q.1 q.2.1 q.2.2.1 q.2.2.2 (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D) tail
   have hNext:next.length≤tail.length+stepSize labels.length:=next_length order E remaining q.1 q.2.1 q.2.2.1 q.2.2.2 _ _ tail
   have hT:tail.length+stepSize labels.length≤tailLimit:=by
     simp only [List.length_cons,Nat.add_mul] at hTail;omega
   have hP':(paramWire rz qs).length≤paramLimit:=by rw [param_cons,List.length_append] at hParam;omega
   obtain ⟨n,hn,hstep⟩:=encoded_uniform b rz E incidence hinc remaining q.1 q.2.1 q.2.2.1
     S P q.2.2.2 D W w tailLimit paramLimit midWeights tail (paramWire rz qs)
     hw hwpos (by omega) (by omega) hs hquota hD hR hC hN hNpos hb hDsize hW hmids hv hT (by rwa [←param_cons])
   have hT':next.length+qs.length*stepSize labels.length≤tailLimit:=by
     simp only [List.length_cons,Nat.add_mul] at hTail;omega
   obtain ⟨m,hm,hrest⟩:=ih next (fun a ha=>hValid a (by simp [ha])) hT' hP'
   rw [param_cons]
   refine ⟨n+m,?_,ticks_join hstep hrest⟩
   change n≤cost at hn
   rw [List.length_cons,Nat.add_mul];omega
theorem encoded_all (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)) (S P D W w:ℕ) (midWeights:Fin d→ℕ)
 (hw:AxisCompactWidth.pivotWidth d S P≤w) (hwpos:0<w) (hP:P<2^w)
 (hD:0<D) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
 (hb:∀j,b j≤P) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
 (hW:W≤2^AxisSelectedWeight.sourceWidth d S) (hmids:∀i,midWeights i≤2^AxisSelectedWeight.sourceWidth d S):
 let order:=canonical b rz
 let jobs:=PivotParameterOrder.attempts R remaining.card order
 let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
 let req:=Recount.sourceRequests labels incidence
 let res:=Bitmap.mask remaining
 let rad:=forwardRad R N b
 let weights:=WeightScan.rawWeights w (labels.map (PivotBaseDot.axisWeight D midWeights W))
 let tailLimit:=1+jobs.length*stepSize labels.length
 let paramLimit:=jobs.length*recordBudget d P+1
 let L:=wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let U:=L+paramLimit
 let M:=rawBudget (fun i=>rad i.rev) R N C P w L req res
 let cost:=cycleBudget d P L U tailLimit M
 let expected:=TrialList.queueWire ((allPivotTrials order E remaining (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D)).reverse.map
   (fun t=>Recount.sourceRow labels t.box))
 ∃t≤jobs.length*cost+2,Ticks (TM2.step machine) t
  (input (staticWords rad C w W weights (Recount.recountWire req) res [false]) (paramWire rz jobs))
  (cfg none none (state (staticWords rad C w W weights (Recount.recountWire req) res expected) [false])):=by
 intro order jobs labels req res rad weights tailLimit paramLimit L U M cost expected
 have hrem:remaining.card≤P:=(by simpa using Finset.card_le_univ remaining : remaining.card≤C).trans hC
 have hValid:∀q∈jobs,q.1≤P∧0<q.2.2.2∧q.2.2.2≤R-1:=by
   intro q hq;obtain ⟨hv,hs,hq'⟩:=jobs_valid order remaining.card q hq
   exact ⟨hv.trans hrem,hs,hq'⟩
 obtain ⟨t,ht,hRun⟩:=encoded_jobs b rz E incidence hinc remaining jobs S P D W w tailLimit paramLimit
   midWeights [false] hw hwpos hP hD hR hC hN hNpos hb hDsize hW hmids hValid (by rfl)
   (param_length rz P jobs hR hb (fun q hq=>⟨(hValid q hq).1,by have :=(hValid q hq).2.2;omega⟩))
 rw [runTail_all] at hRun
 exact ⟨t,ht,hRun⟩
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
