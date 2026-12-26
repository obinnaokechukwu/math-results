module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleOrder
import Mathlib.Tactic

/-! Actual descriptor tuple to source job, including physical
parsing, parameter fanout, source factor generation, packet emission,
all child scratch retirement, literal rank cleanup and actual index
decrement. Each input context bank is owned physically. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorEmitJob
open Turing StackLinker CountedStackCompiler
theorem stack_calls (m:TokenTagStream.Mode) (sgn:Bool) (p:Phase):stackCalls (machine m sgn p)≤6:=by
  cases p with
  | setup p=>
    rw [machine,relocate_calls]
    exact (FiniteFanout.calls DescriptorRetire.slots (FiniteDrain.scratchSlots_inj DescriptorRetire.keep) DescriptorContext.routes p).trans (by decide)
  | child p=>rw [machine,relocate_calls];exact DescriptorRetire.calls m sgn p
  | done=>simp [machine,stackCalls]
end SharpSparseBases.Algorithm.Binary.DescriptorEmitJob

namespace SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
theorem source_cycle {K R C N B:ℕ} (hK:0<K) (rank:Fin K→Fin 20) (hinj:Function.Injective rank)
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
    ∃ t≤K*(U+2)+2+price+K*(L0+price*6+tail.length+1)+3,∃ z,
      Ticks (TM2.step (machine rank hinj m job.sign)) t
        (cfg (some (.load (.read (UnaryTupleRead.start K)))) (emptyRanks rank s) (UnaryTupleRead.wire tuple++tail)) z ∧
      z.l=none ∧ z.var=none ∧ z.stk none=tail ∧
      z.stk (some (.child (.core (.raw .prefix))))=RawTokenStream.prefixWire ranks ∧
      z.stk (some (.child (.core (.desc .tableI))))=DenseRowRead.dense I ∧
      z.stk (some (.child (.core (.desc .tableM))))=DenseRowRead.markedDense I marks ∧
      z.stk (some (.child (.writer none)))=job.wire++wire ∧
      (∀ q,DescriptorRetire.keep q=false→z.stk (some (.child q))=[]) ∧
      (∀ q,z.stk (some (.source (rank q)))=[]) ∧
      z.stk (some (.source 19))=List.replicate (idx-1) false ∧
      (∀ q,q≠19→(∀ i,q≠rank i)→z.stk (some (.source q))=src q) :=by
  intro ss term job ranks cfgIn T child src s price hw hL hL0 htuple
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
  refine ⟨t,by omega,_,hr,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [cfg,DescriptorTupleLoad.owners,emptyRanks] using hpre
  · simpa [cfg,DescriptorTupleLoad.owners,emptyRanks] using hI
  · simpa [cfg,DescriptorTupleLoad.owners,emptyRanks] using hM
  · simpa [cfg,DescriptorTupleLoad.owners,emptyRanks] using hwire
  · intro q hq
    simpa [cfg,DescriptorTupleLoad.owners,emptyRanks] using hclean q hq
  · intro q
    have hn':rank q≠19:=hidx q
    simp [cfg,DescriptorTupleLoad.owners,emptyRanks,hn']
  · simp [cfg,DescriptorTupleLoad.owners]
  · intro q hq hrank
    have hno:¬∃ i:Fin K,(FiniteFanout.Bank.source q:DescriptorEmitJob.Bank)=.source (rank i):=by
      rintro ⟨i,e⟩;exact hrank i (FiniteFanout.Bank.source.inj e)
    change Function.update (emptyRanks rank w.stk) (.source 19) (List.replicate (idx-1) false) (.source q)=src q
    rw [Function.update_of_ne (fun e=>hq (FiniteFanout.Bank.source.inj e)),emptyRanks,ite_eq_right hno,hsrc]
end SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
