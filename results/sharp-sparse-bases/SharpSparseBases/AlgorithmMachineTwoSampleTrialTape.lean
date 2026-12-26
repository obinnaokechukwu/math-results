module
public import SharpSparseBases.AlgorithmMachineTwoSampleTrialMachine
public import SharpSparseBases.AlgorithmMachineTwoInitializedPrefixPolynomial

/-! Actual complete direct H2 trial source (weight computation,
selected sample, threshold row selection, and physical trial record)
with explicit charged bounds and genuine ordinary compiler. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option synthInstance.maxHeartbeats 0
noncomputable section
namespace TwoSampleRowJoin
deriving instance Fintype for Phase
end TwoSampleRowJoin
namespace TwoSampleTrialMachine
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open CountedTapeShuttle (TapeCfg)
open TwoSampleRowSource
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
variable {N R r:ℕ}

theorem prefix_price (B:ℕ) (w:Fin B→Fin N):
    ((((List.ofFn w).map Fin.val).map (fun j=>4*j+6)).sum)≤B*(4*N+6):=by
  have h:=List.sum_le_sum
    (l:=(List.ofFn w).map Fin.val) (f:=fun j=>4*j+6) (g:=fun _=>4*N+6)
    (by intro j hj;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hj;have h:=i.isLt;omega)
  have he:((List.ofFn w).map Fin.val).map (fun _=>4*N+6)=List.replicate B (4*N+6):=by
    apply List.ext_getElem
    · simp
    · intro i hi hj;simp
  rw [he,List.sum_replicate] at h
  simpa [Nat.mul_comm] using h

def trialClock (X B t:ℕ) (T:TwoTable R r N):ℕ:=
  TwoInitializedPrefix.sourceClock X B T+B*(4*N+6)+GreedyRows.polynomial R r N t+5*(R+N)+18

theorem actual_trial_bounded (X:ℕ) (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (hN:0<N)
    (hk:0<k) (hkb:k≤B) (hbr:B≤r) (tail:List Bool)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X):
    ∃ trial:TwoTrial R r N,directSampleTrial T k B t=some trial ∧
      ∃ n≤trialClock X B t T,∃ u,Ticks (TM2.step machine) n (input T k B t hR hr tail) ⟨none,none,u⟩ ∧
      u (emitSlot .out)=true::FieldParse.wire (Bitmap.mask trial.box.rows++Bitmap.mask trial.box.last)++tail:=by
  obtain ⟨w,hw,n,hn,u,h1,hu⟩:=TwoInitializedPrefix.actual_sample_bounded X T k B hR hr hN hk hkb hbr hNX hRX hrX hBX
  let pre:List ℕ:=(List.ofFn w).map Fin.val
  let I:=DenseRowRead.dense (available T)
  let M:=DenseRowRead.markedDense (available T) (marks T)
  let sel:=Bitmap.mask (Finset.univ.image w)
  let U:=selectRows (twoRowCover T w) (t:ℚ)
  let trial:TwoTrial R r N:=⟨twoBox U (Finset.univ.image w),coveredRows (twoRowCover T w) U,gridBoxCost (fun _=>1) 1 (twoBox U (Finset.univ.image w))⟩
  have htrial:directSampleTrial T k B t=some trial:=by simp [directSampleTrial,hw,trial,U]
  have hp:u prefixOut=PrefixRankAppend.wire pre:=by simpa [prefixOut,pre,TwoColumnSource.ranks,List.map_ofFn] using hu
  have hA:=sample_stage T k B t hR hr tail n u h1
  obtain ⟨m,hm,s,h2,hs⟩:=TwoSampleRowJoin.actual_sample_rows T w t
  obtain ⟨v,hB,hproj,hf⟩:=row_stage pre R r N t I M tail m u s hp h2
  have hrow:v (emitSlot .row)=Bitmap.mask U:=by
    have e:=congrFun hproj rowOut
    change (v (rowSlot rowOut)).map id=_ at e
    rw [List.map_id] at e
    change v (rowSlot rowOut)=_
    rw [e]
    have g:=congrFun hs GreedyRows.Bank.selected
    change (s (TwoSampleRowJoin.scanSlot .selected)).map id=_ at g
    rw [List.map_id] at g
    exact g
  have hcol:v (emitSlot .col)=sel:=by
    have e:=congrFun hproj colOut
    change (v (rowSlot colOut)).map id=_ at e
    rw [List.map_id] at e
    change v (rowSlot colOut)=_
    rw [e]
    have g:=congrFun hs TwoSampleRowJoin.selectedOwner
    change (s (TwoSampleRowJoin.scanSlot TwoSampleRowJoin.selectedOwner)).map id=_ at g
    rw [List.map_id] at g
    exact g
  obtain ⟨z,hC,hout⟩:=emit_stage (Bitmap.mask U) sel tail v hrow hcol hf
  refine ⟨trial,htrial,_,?_,z,ticks_join (ticks_join hA hB) hC,hout⟩
  have hh:=prefix_price B w
  have he:(Bitmap.mask U).length=R:=Bitmap.mask_length _
  have hf':sel.length=N:=Bitmap.mask_length _
  rw [he,hf']
  unfold trialClock
  omega

def frameBound (X N R r B t:ℕ) (I M tail:List Bool):ℕ:=
  TwoInitializedPrefix.inputMax X N R r B+GreedyRows.inputLength R r N t I M []+N+tail.length+2
theorem source_bound (X:ℕ) (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (hN:0<N)
    (hk:k≤B+1) (tail:List Bool) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X):
    Bounded (input T k B t hR hr tail).stk
      (frameBound X N R r B t (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) tail):=by
  let I:=DenseRowRead.dense (available T)
  let M:=DenseRowRead.markedDense (available T) (marks T)
  have hI:=TwoInitializedPrefix.source_bound X T k B hR hr hN hk hNX hRX hrX hBX
  have hG:=GreedyRows.input_bound R r N t I M []
  intro j
  cases j with
  | inl j=>exact (hI j).trans (by unfold frameBound;omega)
  | inr j=>cases j with
    | inl j=>
      change (if j=rowPrefix then [] else sourceRows R r N t I M j).length≤_
      split
      · simp
      · cases j with
        | inl j=>cases j with
          | prefixWire=>simp [sourceRows,TwoSampleRowJoin.input,TwoSampleRowJoin.owners,PrefixMask.input,PrefixMask.cfg,PrefixMask.owners,PrefixRankAppend.wire,frameBound]
          | set j=>cases j <;> simp [sourceRows,TwoSampleRowJoin.input,TwoSampleRowJoin.owners,PrefixMask.input,PrefixMask.cfg,PrefixMask.owners,MaskRankSet.owners,frameBound] <;> omega
        | inr j=>
          change (if j=TwoSampleRowJoin.selectedOwner then [] else (GreedyRows.input R r N t I M []).stk j).length≤_
          split
          · simp
          · exact (hG j).trans (by unfold frameBound;dsimp [I,M];omega)
    | inr j=>
      change (if j=.row ∨ j=.col then [] else parkedEmit tail j).length≤_
      split
      · simp
      · cases j <;> simp [parkedEmit,TwoTrialEmit.input,TwoTrialEmit.cfg,TwoTrialEmit.owners,frameBound] <;> omega

theorem actual_trial_one_tape (X:ℕ) (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (hN:0<N)
    (hk:0<k) (hkb:k≤B) (hbr:B≤r) (tail:List Bool)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X):
    let L:=frameBound X N R r B t (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) tail
    ∃ trial:TwoTrial R r N,directSampleTrial T k B t=some trial ∧
      ∃ u,∃ z:TapeCfg Alphabet Phase Reg,∃ n≤TwoAllCandidates.tapeClock (trialClock X B t T) L,
      TrCfg ⟨none,none,u⟩ z ∧ Ticks (TM1.step (tr machine)) n (packedTape L (input T k B t hR hr tail)) z ∧
      u (emitSlot .out)=true::FieldParse.wire (Bitmap.mask trial.box.rows++Bitmap.mask trial.box.last)++tail:=by
  intro L
  obtain ⟨trial,htrial,n,hn,u,h,hout⟩:=actual_trial_bounded X T k B t hR hr hN hk hkb hbr tail hNX hRX hrX hBX
  have hF:=source_bound X T k B t hR hr hN (by omega) tail hNX hRX hrX hBX
  obtain ⟨z,m,hm,htr,hRun⟩:=translate_run machine h (packedTape_related _ _ hF) _ 5 hF stack_calls
  refine ⟨trial,htrial,u,z,m,hm.trans ?_,htr,hRun,hout⟩
  unfold TwoAllCandidates.tapeClock
  change n*(1+5*(2*(L+n*5)+3))≤_
  exact Nat.mul_le_mul hn (by omega)
end TwoSampleTrialMachine
end
end SharpSparseBases.Algorithm.Binary
