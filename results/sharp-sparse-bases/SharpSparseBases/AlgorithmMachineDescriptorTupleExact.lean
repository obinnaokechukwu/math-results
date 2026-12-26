module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleSource
import Mathlib.Tactic

/-! Full exact bank-array terminal of the actual source tuple cycle.
The retained context and cumulative job output are available for the
next source tuple with only the rank owners emptied and index decremented. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
theorem source_cycle_exact {K R C N B:ℕ} (hK:0<K) (rank:Fin K→Fin 20) (hinj:Function.Injective rank)
    (hidx:∀ i,rank i≠19) (tuple:Fin K→ℕ) (U:ℕ) (hU:∀ i,tuple i≤U)
    (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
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
    (∀ z,src (rank z)=List.replicate (tuple z) false)→
    let childOut:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (job.wire++wire)
    ∃ t≤K*(U+2)+2+price+K*(L0+price*6+tail.length+1)+3,
      Ticks (TM2.step (machine rank hinj m job.sign)) t
        (cfg (some (.load (.read (UnaryTupleRead.start K)))) (emptyRanks rank s) (UnaryTupleRead.wire tuple++tail))
        (cfg none (Function.update (emptyRanks rank (FiniteFanout.owners childOut src)) (.source 19) (List.replicate (idx-1) false)) tail):=by
  intro ss term job ranks cfgIn T child src s price hw hL hL0 htuple childOut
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
  obtain ⟨t,ht,hr⟩:=encoded_cycle hK rank hinj hidx m job.sign tuple s tail U hU
    (fun q=>htuple q) w n idx (L0+price*6+tail.length) h hl hv hidxw hV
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
  exact ⟨t,by omega,hr⟩
end SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
