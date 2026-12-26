module
public import SharpSparseBases.AlgorithmMachineDescriptorRetire
public import SharpSparseBases.AlgorithmMachineDescriptorFieldsSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorRetire
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open SharpSparseBases.Algorithm

theorem source_job {R C N B:ℕ} (m:TokenTagStream.Mode)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (x y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ)
    (pre:List (ColumnToken B N)) (hp:∀ j (hj:j<pre.length),pre[j].1.val=j)
    (V idx:ℕ) (wire:List Bool) (L:ℕ):
    let ss:=(columnSupports B N).drop pre.length
    let descr:WeightedTagSource.Descr B N:=⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩
    let term:=WeightedTagSource.term descr
    let job:=RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ss term idx
    let ranks:=pre.map (fun t=>t.2.val)
    let cfgIn:=DescriptorJob.input m I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width job.fields wire
    let T:=DescriptorFactor.price m I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width+FieldPacketWriter.size job.fields 12+3
    Bounded cfgIn.stk L→
    ∃ n≤price T L,∃ z,
      Ticks (TM2.step (machine m job.sign)) n (entry cfgIn) z ∧ z.l=none ∧ z.var=none ∧
      z.stk (.core (.raw .prefix))=RawTokenStream.prefixWire ranks ∧
      z.stk (.core (.desc .tableI))=DenseRowRead.dense I ∧
      z.stk (.core (.desc .tableM))=DenseRowRead.markedDense I marks ∧
      z.stk (.writer none)=job.wire++wire ∧ ∀ k,keep k=false→z.stk k=[] :=by
  intro ss descr term job ranks a' T hL
  have hw:0<job.width:=by
    unfold job RawScoreLoop.sourceJob RawScoreLoop.Job.width FactorLoop.commonWidth
    omega
  obtain ⟨n,hn,z,h,hl,hv,hpre,hI,hM,hwire,hfact⟩:=
    DescriptorJob.encoded_source m job.sign I marks x y c i j a d k u pre hp (k+2) job.width (by omega) hw job.fields wire
  have he:Function.update job.fields 4
      (CompactFactor.factorsWire (k+2) job.width (aggregate (sampleOf term.factors pre ss)).reverse)=job.fields:=by
    funext q
    by_cases hq:q=4
    · subst q
      rfl
    · simp [Function.update_of_ne hq]
  rw [he] at hn hwire
  have hn':n≤T:=hn
  obtain ⟨t,ht,hfinal⟩:=encoded a' z n L h hl hL rfl
  refine ⟨t,ht.trans ?_,_,hfinal,rfl,rfl,?_,?_,?_,?_,?_⟩
  · unfold price
    gcongr
  · exact hpre
  · exact hI
  · exact hM
  · exact hwire
  · intro k hk;exact reset_other _ _ hk
end SharpSparseBases.Algorithm.Binary.DescriptorRetire
