module
public import SharpSparseBases.AlgorithmMachineDescriptorCycleClock
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
theorem source_cycle_uniform {K R C N B:ℕ} (hK:0<K) (rank:Fin K→Fin 20) (hinj:Function.Injective rank)
    (hidx:∀ i,rank i≠19) (tuple:Fin K→ℕ) (P:ℕ) (hU:∀ i,tuple i≤P)
    (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (x y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ)
    (pre:List (ColumnToken B N)) (hp:∀ j (hj:j<pre.length),pre[j].1.val=j)
    (V idx:ℕ) (wire tail:List Bool) :
    let ss:=(columnSupports B N).drop pre.length
    let term:=WeightedTagSource.term (⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩ : WeightedTagSource.Descr B N)
    let job:=RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ss term idx
    let ranks:=pre.map (fun t=>t.2.val)
    let cfgIn:=DescriptorJob.input m I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width job.fields wire
    let child:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire
    let src:=DescriptorContext.context (DescriptorContext.paired m) (B-pre.length) N C x.val y.val c.val i.val j.val a.val d.val k (k+2) job.width V term.multiplier.num.natAbs idx
    let s:=FiniteFanout.owners child src
    job.width≤V→Bounded cfgIn.stk P→Bounded s P→
    (∀ z,src (rank z)=List.replicate (tuple z) false)→
    DescriptorFactor.inputLen I marks i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width≤P→
    k+2≤P→job.width≤P→(∀ q,(job.fields q).length≤P)→(∀ q,(src q).length≤P)→tail.length≤P→
    let childOut:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (job.wire++wire)
    ∃ t≤cycleClock K P,
      Ticks (TM2.step (machine rank hinj m job.sign)) t
        (cfg (some (.load (.read (UnaryTupleRead.start K)))) (emptyRanks rank s) (UnaryTupleRead.wire tuple++tail))
        (cfg none (Function.update (emptyRanks rank (FiniteFanout.owners childOut src)) (.source 19) (List.replicate (idx-1) false)) tail):=by
  intro ss term job ranks cfgIn child src s hw hL hL0 htuple hinput hb hwidth hf hs htail childOut
  obtain ⟨t,ht,hr⟩:=source_cycle_exact hK rank hinj hidx tuple P hU m I marks x y c i j a d k u pre hp V idx wire tail P P hw hL hL0 htuple
  have hprefix:∀ z∈ranks,z<N:=by
    intro z hz
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hz
    exact q.2.isLt
  have hm:=cycle_price_bound (K:=K) P m I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width job.fields src hprefix hinput hb hwidth hf hs
  dsimp only at hm ht
  refine ⟨t,?_,hr⟩
  apply le_trans ht
  apply le_trans _ hm
  gcongr
end SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
