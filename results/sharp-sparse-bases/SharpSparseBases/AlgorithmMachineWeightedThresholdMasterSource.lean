module
public import SharpSparseBases.AlgorithmMachineWeightedThresholdMaster
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedThresholdMaster
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open SharpSparseBases.Algorithm WeightedGreedy
open WeightedAttemptCycle (allChecked recBound cycleP)
theorem pushed_append (xs acc:List (List Bool)):
    ReverseFieldQueue.pushed xs (TrialList.queueWire acc)=TrialList.queueWire (xs.reverse++acc):=by
  unfold ReverseFieldQueue.pushed
  generalize xs.reverse=ys
  induction ys with
  | nil=>rfl
  | cons y ys ih=>simp [TrialList.queueWire,List.append_assoc,ih]
theorem convert_exact (R C N g:ℕ) (I M Y mid streamWord:List Bool):
    Function.update (Function.update (cycleInput R C N I M Y mid) gOwner (List.replicate g false)) stream streamWord=
      WeightedAttemptCycle.owners (WeightedRawAttemptRearm.parked [false])
        (WeightedAttemptCopy.raw R C N g I M Y mid) streamWord (fun _=>[]):=by
  funext b
  cases b with
  | inl b=>cases b with
    | child b=>rfl
    | work=>rfl
    | source i=>fin_cases i <;> rfl
  | inr b=>cases b <;> rfl
variable {R C N d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
variable {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {draw:GridDraw Z b}
theorem encoded_source (X:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (hR:0<R) (hC:0<C) (hN:0<N) (r g:ℕ) (hg:0<g) (hgr:g≤r)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X)
    (hScalar:∀ l k,0<l→l≤r→0<k→k≤r→RawArgmax.integerScalar R C N l g k≤X)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ) (acc:List (List Bool)):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))
    let L:=1+2*r^4*recBound R N mid.length
    let masks:=(allChecked E G hN r g costMid costLast).map (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    let clock:=r*ThresholdTriples.lClock (r+1) g+2+(g+2)+(2*r^4*cycleP X (2*r*g) mid.length L+2)+
      2*r^4*(7*(R+mid.length+N)+11)+3
    ∃ n≤clock,∃ s:Bank→List Bool,Ticks (TM2.step machine) n
      (input R C N r g (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid (TrialList.queueWire acc))
      (cfg none none s) ∧ s .out=TrialList.queueWire (masks.reverse++acc):=by
  intro I marks mid L masks clock
  let di:=DenseRowRead.dense I
  let dm:=DenseRowRead.markedDense I marks
  let dy:=CellMarkPenalty.table marks
  let cs:=cycleInput R C N di dm dy mid
  let ts:=(tripleOutput r g).stk
  let out:=TrialList.queueWire acc
  obtain ⟨p,hp,h1⟩:=triples_run r g cs out
  have h2:=convert_run ts cs out g rfl rfl
  let ts':=Function.update ts .mult []
  let cs':=Function.update cs gOwner (List.replicate g false)
  let src:=WeightedAttemptCopy.raw R C N g di dm dy mid
  obtain ⟨q,hq,hLoop⟩:=WeightedAttemptCycle.encoded_thresholds X E G hR hC hN r g hg hgr hRX hCX hNX hScalar order costMid costLast
  have hT:ts' .out=(thresholdAttempts r g).reverse.flatMap ThresholdTriples.tripleRecord++[false]:=rfl
  have he:Function.update cs' stream (ts' .out)=
      WeightedAttemptCycle.owners (WeightedRawAttemptRearm.parked [false]) src
        ((thresholdAttempts r g).reverse.flatMap ThresholdTriples.tripleRecord++[false]) (fun _=>[]):=by
    rw [hT];exact convert_exact R C N g di dm dy mid _
  let z:=WeightedAttemptCycle.owners (WeightedRawAttemptRearm.parked (TrialList.queueWire masks)) src [] (fun _=>[])
  have h':Ticks (TM2.step WeightedAttemptCycle.machine) q
      (WeightedAttemptCycle.cfg (some .next) none (Function.update cs' stream (ts' .out))) (WeightedAttemptCycle.cfg none none z):=by
    rw [he];exact hLoop
  obtain ⟨u,h3,hProj,hTemp,hOut⟩:=cycle_run ts' cs' z out q h'
  have hQ:u (.cycle queueOwner)=TrialList.queueWire masks:=by
    have e:=congrFun hProj queueOwner
    change (u (.cycle queueOwner)).map id=TrialList.queueWire masks at e
    simpa using e
  obtain ⟨s,h4,hResult⟩:=reverse_run u masks out hQ hTemp hOut
  have hLen:∀ x∈masks,x.length=R+mid.length+N:=by
    intro x hx
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
    unfold Recount.sourceRow
    rw [List.length_map,WeightedTrialQueue.label_length order (fun i=>Finset.univ.image (draw i))]
  have hCount:masks.length≤2*r^4:=by
    have h:=thresholdAttempts_length r g hgr
    unfold masks
    rw [List.length_map]
    exact (List.length_filterMap_le _ _).trans h
  have hSumAux (xs:List (List Bool)) (hLen':∀ x∈xs,x.length=R+mid.length+N):
      (xs.map (fun x=>7*x.length+11)).sum≤xs.length*(7*(R+mid.length+N)+11):=by
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      have h:=hLen' x (by simp)
      have hrest:=ih (fun x hx=>hLen' x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,h,Nat.add_mul,one_mul]
      omega
  have hSum:=hSumAux masks hLen
  have hRev: (masks.map (fun x=>7*x.length+11)).sum≤2*r^4*(7*(R+mid.length+N)+11):=
    hSum.trans (Nat.mul_le_mul_right _ hCount)
  change q≤2*r^4*cycleP X (2*r*g) mid.length L+2 at hq
  refine ⟨p+(g+2)+q+((masks.map (fun x=>7*x.length+11)).sum+3),?_,s,?_,?_⟩
  · unfold clock;omega
  · exact ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  · rw [hResult];exact pushed_append masks acc
end SharpSparseBases.Algorithm.Binary.WeightedThresholdMaster
