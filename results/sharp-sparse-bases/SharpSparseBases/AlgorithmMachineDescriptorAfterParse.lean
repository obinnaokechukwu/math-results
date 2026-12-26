module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleExact
import Mathlib.Tactic

/-! Exact source descriptor child continuation when the actual rank
tuple has already been parsed and its source multiplier physically
computed by preceding machine phases. No free replay of the parser. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
theorem source_after_parse {K R C N B:ℕ} (_hK:0<K) (rank:Fin K→Fin 20) (hinj:Function.Injective rank)
    (hidx:∀ i,rank i≠19) (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (x y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ)
    (pre:List (ColumnToken B N)) (hp:∀ j (hj:j<pre.length),pre[j].1.val=j)
    (V idx:ℕ) (wire tail:List Bool) (L L0:ℕ):
    let ss:=(columnSupports B N).drop pre.length
    let term:=WeightedTagSource.term (⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩ : WeightedTagSource.Descr B N)
    let job:=RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ss term idx
    let ranks:=pre.map (fun t=>t.2.val)
    let cfgIn:=DescriptorJob.input m I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width job.fields wire
    let T:=DescriptorFactor.price m I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width+FieldPacketWriter.size job.fields 12+3
    let child:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire
    let src:=DescriptorContext.context (DescriptorContext.paired m) (B-pre.length) N C x.val y.val c.val i.val j.val a.val d.val k (k+2) job.width V term.multiplier.num.natAbs idx
    let s:=FiniteFanout.owners child src
    let price:=LocalRouteCopy.priceFrom DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src+DescriptorRetire.price T L+2
    job.width≤V→Bounded cfgIn.stk L→Bounded s L0→
    let childOut:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (job.wire++wire)
    ∃ t≤price+K*(L0+price*6+tail.length+1)+3,
      Ticks (TM2.step (machine rank hinj m job.sign)) t
        (cfg (some (.emit emitStart)) s tail)
        (cfg none (Function.update (emptyRanks rank (FiniteFanout.owners childOut src)) (.source 19) (List.replicate (idx-1) false)) tail):=by
  intro ss term job ranks cfgIn T child src s price hw hL hL0 childOut
  obtain ⟨n,hn,w,h,hl,hv,hpre,hI,hM,hwire,hclean,hsrc,hwork⟩:=
    DescriptorEmitJob.encoded_source m I marks x y c i j a d k u pre hp V idx wire L hw hL
  change n≤price at hn
  have hStart:DescriptorEmitJob.cfg (some (.setup (.run (LocalRouteCopy.firstPhase DescriptorContext.K)))) none child src=
      (⟨some emitStart,none,s⟩:DescriptorEmitJob.Cfg):=rfl
  rw [hStart] at h
  have hb:=CountedStackCompiler.run_bound (DescriptorEmitJob.machine m job.sign) h L0 6 hL0 (DescriptorEmitJob.stack_calls m job.sign)
  have hV:∀ q,(DescriptorTupleLoad.owners w.stk tail q).length≤L0+price*6+tail.length:=by
    intro q
    cases q with
    | none=>simp [DescriptorTupleLoad.owners]
    | some q=>
      have hq:=hb q
      change (w.stk q).length≤_
      have h':=Nat.mul_le_mul_right 6 hn
      omega
  have hidxw:w.stk (.source 19)=List.replicate idx false:=(hsrc 19).trans rfl
  have hemit:=emit_run rank hinj m job.sign s tail w n h hl hv
  obtain ⟨t,ht,hclear⟩:=clear_run rank hinj m job.sign w.stk tail (L0+price*6+tail.length) hV
  have hnidx:emptyRanks rank w.stk (.source 19)=List.replicate idx false:=by
    have hno:¬∃ i:Fin K,(FiniteFanout.Bank.source 19:DescriptorEmitJob.Bank)=.source (rank i):=by
      rintro ⟨i,e⟩;exact hidx i (FiniteFanout.Bank.source.inj e).symm
    rw [emptyRanks,ite_eq_right hno,hidxw]
  have hdec:=dec_run_nat rank hinj m job.sign (emptyRanks rank w.stk) tail idx hnidx
  have hr:=ticks_join (ticks_join hemit hclear) hdec
  have hchild:∀ b,w.stk (.child b)=childOut b:=by
    intro b
    by_cases hb:DescriptorRetire.keep b=false
    · rw [hclean b hb]
      exact (DescriptorContext.persistent_empty ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (job.wire++wire) b hb).symm
    · cases b with
      | writer q=>cases q with
        | none=>exact hwire
        | some q=>exact False.elim (hb rfl)
      | core q=>cases q with
        | raw q=>cases q <;> first | exact hpre | exact False.elim (hb rfl)
        | desc q=>cases q <;> first | exact hI | exact hM | exact False.elim (hb rfl)
        | _=>exact False.elim (hb rfl)
  have he:w.stk=FiniteFanout.owners childOut src:=by
    funext q;cases q with
    | child b=>exact hchild b
    | source i=>exact hsrc i
    | work=>exact hwork
  rw [he] at hr
  exact ⟨n+t+2,by omega,hr⟩
end SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
