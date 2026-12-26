module
public import SharpSparseBases.AlgorithmMachineWeightedAttemptCycleSource
public import SharpSparseBases.AlgorithmMachineTrialList
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm WeightedGreedy
abbrev Triple:=ℕ×ℕ×ℕ
def wire (xs:List Triple):List Bool:=xs.flatMap (fun q=>ThresholdTriples.record q.1 q.2.1 q.2.2)++[false]
theorem stop (src:Fin 8→List Bool) (out:List Bool):
    Ticks (TM2.step machine) 2 (state (some .next) none (WeightedRawAttemptRearm.parked out) src [false] (fun _=>[]))
      (state none none (WeightedRawAttemptRearm.parked out) src [] (fun _=>[])):=by
  have h:TM2.step machine (state (some .next) none (WeightedRawAttemptRearm.parked out) src [false] (fun _=>[]))=
    some (state (some .done) (some false) (WeightedRawAttemptRearm.parked out) src [] (fun _=>[])):=by
    simp [machine,state,cfg,owners,RawHeader.output,RawHeader.clean,RawHeader.cfg,RawHeader.owners,TM2.step,TM2.stepAux]
    funext b;cases b <;> first | rfl | (rename_i a;cases a <;> rfl)
  exact ticks_join (ticks_one h) (ticks_one (by rfl))
theorem cycle_mono (X t T M L L':ℕ) (ht:t≤T) (hL:L≤L'):
    cycleP X t M L≤cycleP X T M L':=by
  unfold cycleP WeightedRawAttemptRearm.price WeightedRawAttempt.inputP WeightedRawAttempt.priceP
    WeightedGreedyRoute.greedyBound WeightedGreedyRoute.sourceBound GreedyBox.uniformPrice
    GreedyRows.polynomial GreedyRows.headBound RowCoverRow.priceHead RowCoverSite.readPrice
  gcongr
def recBound (R N M:ℕ):ℕ:=2*(R+M+N)+2
variable {R C N d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
variable {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {draw:GridDraw Z b}
noncomputable def attemptMask (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (hN:0<N) (g:ℕ) (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ) (a:Triple):Option (List Bool):=
  (checkedCandidate E G hN a.1 g a.2.1 a.2.2 costMid costLast).map
    (fun trial=>Recount.sourceRow (GreedyBox.canonicalOrder order) trial.box)
theorem attemptMask_length (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (hN:0<N) (g:ℕ) (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ) (a:Triple) (word:List Bool)
    (h:attemptMask E G hN g order costMid costLast a=some word):
    word.length=R+(GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))).length+N:=by
  unfold attemptMask at h
  obtain ⟨trial,htrial,hword⟩:=Option.map_eq_some_iff.mp h
  subst word
  unfold Recount.sourceRow
  rw [List.length_map,WeightedTrialQueue.label_length order (fun i=>Finset.univ.image (draw i))]
def valid (R C N g X T:ℕ) (q:Triple):Prop:=
  0<q.1 ∧ 0<q.2.1 ∧ q.2.2≤T ∧ RawArgmax.integerScalar R C N q.1 g q.2.1≤X
theorem loop (X T L:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (hR:0<R) (hC:0<C) (hN:0<N) (g:ℕ) (hg:0<g)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ)
    (xs:List Triple) (acc:List (List Bool)) (hxs:∀q∈xs,valid R C N g X T q)
    (hL:(TrialList.queueWire acc).length+xs.length*recBound R N (GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))).length≤L):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))
    let src:=WeightedAttemptCopy.raw R C N g (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid
    let result:=TrialList.queueWire ((xs.reverse.filterMap (attemptMask E G hN g order costMid costLast))++acc)
    ∃ n≤xs.length*cycleP X T mid.length L+2,Ticks (TM2.step machine) n
      (state (some .next) none (WeightedRawAttemptRearm.parked (TrialList.queueWire acc)) src (wire xs) (fun _=>[]))
      (state none none (WeightedRawAttemptRearm.parked result) src [] (fun _=>[])):=by
  intro I marks mid src result
  induction xs generalizing acc with
  | nil=>exact ⟨2,by simp,stop src (TrialList.queueWire acc)⟩
  | cons q xs ih=>
    obtain ⟨l,k,t⟩:=q
    have hq:=hxs (l,k,t) (by simp)
    obtain ⟨hl,hk,ht,hX⟩:=hq
    let y:Fin R:=⟨0,hR⟩;let c:Fin C:=⟨0,hC⟩;let a:Fin N:=⟨0,hN⟩;let i:Fin l:=⟨0,hl⟩
    have hB:l≤X:=by unfold RawArgmax.integerScalar at hX;omega
    obtain ⟨hHit,hPair,hPen,_,_,_⟩:=DescriptorFamilies.rank_bounds R C N l X hR hC hN hl hRX hCX hNX hB
    let out:=TrialList.queueWire acc
    let f:=attemptMask E G hN g order costMid costLast
    let acc':=match f (l,k,t) with | none=>acc | some word=>word::acc
    let out':=TrialList.queueWire acc'
    obtain ⟨n,hn,hstep⟩:=source_cycle X E G y c i i a a g k t hg hk rfl rfl rfl rfl rfl rfl
      hHit hPen hPair hRX hCX hNX hX order costMid costLast out (wire xs)
    have he:(match checkedCandidate E G hN l g k t costMid costLast with
        | none=>out | some a=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)++out)=out':=by
      unfold out' acc' f attemptMask
      cases checkedCandidate E G hN l g k t costMid costLast <;> rfl
    change Ticks (TM2.step machine) n
      (state (some .next) none (WeightedRawAttemptRearm.parked out) src (ThresholdTriples.record l k t++wire xs) (fun _=>[]))
      (state (some .next) none (WeightedRawAttemptRearm.parked (match checkedCandidate E G hN l g k t costMid costLast with
          | none=>out | some a=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)++out)) src (wire xs) (fun _=>[])) at hstep
    rw [he] at hstep
    have hLen:out'.length≤out.length+recBound R N mid.length:=by
      unfold out' acc'
      cases h:f (l,k,t) with
      | none=>exact Nat.le_add_right _ _
      | some word=>
        have hw:=attemptMask_length E G hN g order costMid costLast (l,k,t) word h
        change (true::FieldParse.wire word++out).length≤out.length+_
        simp [FieldParse.wire,List.length_replicate,hw,recBound,mid]
        omega
    have hNext:out'.length+xs.length*recBound R N mid.length≤L:=by
      change out.length+(xs.length+1)*recBound R N mid.length≤L at hL
      rw [Nat.add_mul,one_mul] at hL
      omega
    have hNextValid:∀q∈xs,valid R C N g X T q:=fun q h=>hxs q (by simp [h])
    obtain ⟨m,hm,hrest⟩:=ih acc' hNextValid hNext
    have hOutL:out.length≤L:=by
      change out.length+(xs.length+1)*recBound R N mid.length≤L at hL
      omega
    have hN':n≤cycleP X T mid.length L:=hn.trans (cycle_mono X t T mid.length out.length L ht hOutL)
    have hresult:(xs.reverse.filterMap f)++acc'=((l,k,t)::xs).reverse.filterMap f++acc:=by
      unfold acc'
      rw [List.reverse_cons,List.filterMap_append]
      cases h:f (l,k,t) <;> simp [h,List.append_assoc]
    change Ticks (TM2.step machine) m (state (some .next) none (WeightedRawAttemptRearm.parked out') src (wire xs) (fun _=>[]))
      (state none none (WeightedRawAttemptRearm.parked (TrialList.queueWire (xs.reverse.filterMap f++acc'))) src [] (fun _=>[])) at hrest
    rw [hresult] at hrest
    have hwire:wire ((l,k,t)::xs)=ThresholdTriples.record l k t++wire xs:=by simp [wire,List.append_assoc]
    refine ⟨n+m,?_,?_⟩
    · rw [List.length_cons,Nat.add_mul,one_mul];omega
    · rw [hwire]
      exact ticks_join hstep hrest
end SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
