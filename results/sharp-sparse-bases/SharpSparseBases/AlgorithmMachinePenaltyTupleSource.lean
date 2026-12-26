module
public import SharpSparseBases.AlgorithmMachinePenaltyTupleCore
public import SharpSparseBases.AlgorithmMachineDescriptorAfterParse
import Mathlib.Tactic

/-! One complete original source penalty descriptor physical cycle.
The condition and numerator are not supplied. The tuple parser writes
indices, the actual original y-major mark table computes the condition,
the retained common magnitude is selected/negated in finite control,
the actual source coefficient job is emitted, and ranks, numerator and
scratch are physically cleared. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PenaltyTupleCore
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorTupleLoad (penaltyMap penalty_inj penalty_not_index)
theorem source_one {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (x y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k common:ℕ) (J:ℤ)
    (pre:List (ColumnToken B N)) (hp:∀ j (hj:j<pre.length),pre[j].1.val=j)
    (V idx U L L0 Q:ℕ) (wire tail:List Bool):
    let flag:=decide (i.val<j.val ∧ ¬Disjoint (marks x a) (marks x d))
    let m:=DescriptorWeight.weight .penalty flag common J
    let u:ℚ:=m
    let term:=WeightedTagSource.term (⟨TokenTagStream.descriptorKind .pair I marks x y c i j a d,k,u⟩:WeightedTagSource.Descr B N)
    let job:=RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) term idx
    let ranks:=pre.map (fun t=>t.2.val)
    let src:=DescriptorContext.context false (B-pre.length) N C x.val y.val c.val i.val j.val a.val d.val k (k+2) job.width V term.multiplier.num.natAbs idx
    let blank:=Function.update src 18 []
    let child:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire
    let s:=FiniteFanout.owners child blank
    let full:=FiniteFanout.owners child src
    let weights:=fun o=>(bits V (DescriptorWeight.mag common J o)).reverse
    let data:=CellMarkPenalty.table marks
    let tuple:Fin 5→ℕ:=![x.val,i.val,j.val,a.val,d.val]
    let cfgIn:=DescriptorJob.input .pair I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width job.fields wire
    let T:=DescriptorFactor.price .pair I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width+FieldPacketWriter.size job.fields 12+3
    let price:=LocalRouteCopy.priceFrom DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src+DescriptorRetire.price T L+2
    let wprice:=LocalRouteCopy.priceFrom PenaltyContext.routes ⟨0,PenaltyContext.Kpos⟩ (PenaltyContext.src x.val N a.val C d.val i.val j.val)+
      MarkedRowRead.price x.val N a.val C+MarkedRowRead.price x.val N d.val C+i.val+j.val+2*C+6+PenaltyContext.K*(Q+1)+3+1+2*V+5
    (∀ q,tuple q≤U)→job.width≤V→Bounded cfgIn.stk L→Bounded full L0→
    (∀ b,(FiniteFanout.owners (CellMarkPenalty.output x.val N a.val d.val C data flag).stk
      (PenaltyContext.src x.val N a.val C d.val i.val j.val) b).length≤Q)→
    let childOut:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (job.wire++wire)
    let nextBase:=Function.update (DescriptorTupleEmit.emptyRanks penaltyMap (FiniteFanout.owners childOut src)) (.source 19) (List.replicate (idx-1) false)
    ∃ n≤5*(U+2)+2+wprice+1+price+5*(L0+price*6+tail.length+1)+3+V+2,
      Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)))) n
        (cfg (some (.parse (.read (UnaryTupleRead.start 5)))) none
          (DescriptorTupleLoad.owners (DescriptorTupleEmit.emptyRanks penaltyMap s) (UnaryTupleRead.wire tuple++tail)) data weights)
        (cfg none none (DescriptorTupleLoad.owners (Function.update nextBase (.source 18) []) tail) data weights):=by
  intro flag m u term job ranks src blank child s full weights data tuple cfgIn T price wprice hU hw hL hL0 hQ childOut nextBase
  let nz:=decide (0<common)
  let jp:=decide (0≤J)
  let jnz:=decide (0<J.natAbs)
  let sg:=decide (0≤m)
  have hnum:term.multiplier.num=m:=by
    change (u.num)=m
    exact DescriptorWeight.intRat_num m
  have srcnum:src 18=(bits V m.natAbs).reverse:=by
    change (bits V term.multiplier.num.natAbs).reverse=_
    rw [hnum]
  have hsign:job.sign=sg:=by change decide (0≤term.multiplier.num)=_;rw [hnum]
  have htuple:∀ q:Fin 5,s (.source (penaltyMap q))=List.replicate (tuple q) false:=by
    intro q;fin_cases q <;> rfl
  obtain ⟨t,ht,hparse⟩:=parse_run nz jp jnz tuple s tail data weights U hU htuple
  have hctx:∀ q,(fun r=>s (.source r)) (DescriptorDynamicWeight.sourceMap q)=PenaltyContext.src x.val N a.val C d.val i.val j.val q:=by
    intro q;fin_cases q <;> rfl
  have hblank:s (.source 18)=[]:=rfl
  obtain ⟨v,hv,hweight⟩:=DescriptorDynamicWeight.encoded_source marks x a d i.val j.val Q V common J
    (fun r=>s (.source r)) hctx hblank hQ
  change v≤wprice at hv
  have hweight':Ticks (TM2.step (DescriptorDynamicWeight.machine nz jp jnz)) v
      (DescriptorDynamicWeight.cfg (.penalty DescriptorDynamicWeight.pstart) none (fun r=>s (.source r)) data weights)
      (DescriptorDynamicWeight.cfg (.done sg) none (Function.update (fun r=>s (.source r)) 18 (bits V m.natAbs).reverse) data weights):=hweight
  have hW:=weight_run nz jp jnz s tail data weights (bits V m.natAbs).reverse sg v hweight'
  have he:Function.update s (.source 18) (bits V m.natAbs).reverse=full:=by
    funext b
    cases b with
    | child b=>rfl
    | work=>rfl
    | source q=>by_cases h:q=18
                · subst q;rw [Function.update_self];exact srcnum.symm
                · rw [Function.update_of_ne (fun e=>h (FiniteFanout.Bank.source.inj e))]
                  change Function.update src 18 [] q=src q
                  simp [Function.update_of_ne h]
  rw [he] at hW
  obtain ⟨z,hz,hjob⟩:=DescriptorTupleEmit.source_after_parse (K:=5) (by decide) penaltyMap penalty_inj penalty_not_index .pair
    I marks x y c i j a d k u pre hp V idx wire tail L L0 hw hL hL0
  change z≤price+5*(L0+price*6+tail.length+1)+3 at hz
  change Ticks (TM2.step (DescriptorTupleEmit.machine penaltyMap penalty_inj .pair job.sign)) z
    (DescriptorTupleEmit.cfg (some (.emit DescriptorTupleEmit.emitStart)) full tail) (DescriptorTupleEmit.cfg none nextBase tail) at hjob
  rw [hsign] at hjob
  have hJ:=job_run nz jp jnz sg full nextBase tail data weights z hjob
  have h18:nextBase (.source 18)=(bits V m.natAbs).reverse:=by
    have hn:¬∃ q:Fin 5,(FiniteFanout.Bank.source 18:DescriptorEmitJob.Bank)=.source (penaltyMap q):=by rintro ⟨q,e⟩;fin_cases q <;> cases e
    unfold nextBase
    rw [Function.update_of_ne (by decide : (FiniteFanout.Bank.source 18:DescriptorEmitJob.Bank)≠.source 19),DescriptorTupleEmit.emptyRanks,ite_eq_right hn]
    exact srcnum
  have hC:=clear_word nz jp jnz nextBase tail data weights (bits V m.natAbs).reverse none h18
  rw [List.length_reverse,bits_length] at hC
  exact ⟨t+(v+1)+z+(V+2),by omega,ticks_join (ticks_join (ticks_join hparse hW) hJ) hC⟩
end SharpSparseBases.Algorithm.Binary.PenaltyTupleCore
