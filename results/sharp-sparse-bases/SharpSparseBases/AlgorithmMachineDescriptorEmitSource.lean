module
public import SharpSparseBases.AlgorithmMachineDescriptorEmitJob
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorEmitJob
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open SharpSparseBases.Algorithm
theorem term_shape {R C N B:ℕ} (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (x y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ):
    let t:=WeightedTagSource.term (⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩ : WeightedTagSource.Descr B N)
    t.caps=DescriptorFields.shape (DescriptorContext.paired m) k ∧ t.query=t.caps :=by
  cases m <;> exact ⟨rfl,rfl⟩
theorem exact_fields {R C N B:ℕ} (m:TokenTagStream.Mode) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (x y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ)
    (pre:List (ColumnToken B N)) (V idx:ℕ):
    let ss:=(columnSupports B N).drop pre.length
    let t:=WeightedTagSource.term (⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩ : WeightedTagSource.Descr B N)
    let job:=RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ss t idx
    job.width≤V→DescriptorContext.fields m k (k+2) job.width V t.multiplier.num.natAbs idx=Function.update job.fields 4 [] :=by
  intro ss t job h
  obtain ⟨hcap,hq⟩:=term_shape m I marks x y c i j a d k u
  exact DescriptorFields.source_fields t k (k+2) (N+4) 0 (9*(N+1)) V (DescriptorContext.paired m) pre ss idx hcap hq h
theorem encoded_source {R C N B:ℕ} (m:TokenTagStream.Mode)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (x y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ)
    (pre:List (ColumnToken B N)) (hp:∀ j (hj:j<pre.length),pre[j].1.val=j)
    (V idx:ℕ) (wire:List Bool) (L:ℕ):
    let ss:=(columnSupports B N).drop pre.length
    let term:=WeightedTagSource.term (⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩ : WeightedTagSource.Descr B N)
    let job:=RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ss term idx
    let ranks:=pre.map (fun t=>t.2.val)
    let cfgIn:=DescriptorJob.input m I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width job.fields wire
    let T:=DescriptorFactor.price m I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width+FieldPacketWriter.size job.fields 12+3
    let child:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire
    let src:=DescriptorContext.context (DescriptorContext.paired m) (B-pre.length) N C x.val y.val c.val i.val j.val a.val d.val k (k+2) job.width V term.multiplier.num.natAbs idx
    job.width≤V→Bounded cfgIn.stk L→
    ∃ steps≤LocalRouteCopy.priceFrom DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src+DescriptorRetire.price T L+2,∃ z,
      Ticks (TM2.step (machine m job.sign)) steps
        (cfg (some (.setup (.run (LocalRouteCopy.firstPhase K)))) none child src) z ∧
      z.l=none ∧ z.var=none ∧
      z.stk (.child (.core (.raw .prefix)))=RawTokenStream.prefixWire ranks ∧
      z.stk (.child (.core (.desc .tableI)))=DenseRowRead.dense I ∧
      z.stk (.child (.core (.desc .tableM)))=DenseRowRead.markedDense I marks ∧
      z.stk (.child (.writer none))=job.wire++wire ∧
      (∀ q,DescriptorRetire.keep q=false→z.stk (.child q)=[]) ∧
      (∀ i,z.stk (.source i)=src i) ∧ z.stk .work=[] :=by
  intro ss term job ranks cfgIn T child src hw hL
  have hfields:=exact_fields m I marks x y c i j a d k u pre V idx hw
  obtain ⟨s,hs,hq,hv,hchild,hsrc,hwork⟩:=DescriptorContext.encoded_setup m I marks x y c i.val j.val a.val d.val ranks
    (B-pre.length) k (k+2) job.width V term.multiplier.num.natAbs idx wire
  have hsetup:=setup_run m job.sign child src s hs hq hv
  have hproject:∀ q,s.stk (.child q)=cfgIn.stk q:=by
    intro q;rw [hchild]
    unfold DescriptorContext.prepared
    rw [hfields]
    unfold cfgIn DescriptorJob.input DescriptorJob.ready
    simp [Function.update_idem]
    rfl
  obtain ⟨n,hn,z,h,hl,hv',hpre,hI,hM,hwire,hclean⟩:=
    DescriptorRetire.source_job m I marks x y c i j a d k u pre hp V idx wire L hL
  change n≤DescriptorRetire.price T L at hn
  obtain ⟨u,hu,hchild',hsrc',hwork'⟩:=child_run m job.sign s.stk (DescriptorRetire.entry cfgIn) z n rfl rfl hproject h hl hv'
  refine ⟨LocalRouteCopy.priceFrom DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src+1+(n+1),by omega,_,ticks_join hsetup hu,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · change u _ = _; rw [hchild'];exact hpre
  · change u _ = _; rw [hchild'];exact hI
  · change u _ = _; rw [hchild'];exact hM
  · change u _ = _; rw [hchild'];exact hwire
  · intro q hq;change u _ = _;rw [hchild'];exact hclean q hq
  · intro i;change u _ = _;rw [hsrc'];exact hsrc i
  · exact hwork'.trans hwork
end SharpSparseBases.Algorithm.Binary.DescriptorEmitJob
