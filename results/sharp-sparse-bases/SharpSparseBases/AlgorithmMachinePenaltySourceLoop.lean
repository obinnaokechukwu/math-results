module
public import SharpSparseBases.AlgorithmMachinePenaltySourceState
public import SharpSparseBases.AlgorithmMachineDescriptorCycleClock
import Mathlib.Tactic

/-! Source-specific complete dynamic penalty family iteration. Bounds
refer only to literal source word lengths, dimensions and arithmetic
records, never to a supplied computation or score oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PenaltySourceState
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorCanonicalRanks
open DescriptorTupleLoad (penaltyMap)
def flag {R C N B:ℕ} (marks:Fin R→Fin N→Finset (Fin C)) (p:PenaltyTuple R B N):Bool:=
  decide (p.2.1.val<p.2.2.1.val ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2))
def penaltyJob {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (p:PenaltyTuple R B N) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx:ℕ):RawScoreLoop.Job:=
  RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length)
    (pairScoreTerm (I p.1) k (DescriptorWeight.weight .penalty (flag marks p) common J:ℤ)
      p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) idx
theorem penalty_width {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (p:PenaltyTuple R B N) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx:ℕ) (hp:pre.length≤B):
    (penaltyJob I marks p k common J pre V idx).width=B*(N+4)+1:=by
  unfold penaltyJob RawScoreLoop.sourceJob RawScoreLoop.Job.width FactorLoop.commonWidth
  simp only [sampled_aggregate_length,Nat.add_zero,List.length_drop,columnSupports,List.length_ofFn]
  rw [show pre.length+(B-pre.length)=B by omega]

def weightClock (P:ℕ):ℕ:=
  PenaltyContext.K*(2*P+4)+1+2*MarkedRowRead.price P P P P+4*P+6+
  PenaltyContext.K*(P+1)+3+1+2*P+5
def cycleClock (P:ℕ):ℕ:=DescriptorTupleEmit.cycleClock 5 P+weightClock P+1+P+2
theorem markedPrice_mono {x N a C P:ℕ} (hx:x≤P) (hN:N≤P) (ha:a≤P) (hC:C≤P):
    MarkedRowRead.price x N a C≤MarkedRowRead.price P P P P:=by
  unfold MarkedRowRead.price MarkedRowRead.densePrice;gcongr

def dataBound {R C N B:ℕ} (P:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx:ℕ) (p:PenaltyTuple R B N)
    (wire tail:List Bool):Prop:=
  let w:=B*(N+4)+1
  let job:=penaltyJob I marks p k common J pre V idx
  w≤V ∧ DescriptorFactor.inputLen I marks p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.val
      (pre.map fun t=>t.2.val) (B-pre.length) (k+2) w≤P ∧
  k+2≤P ∧ w≤P ∧ V≤P ∧ N≤P ∧ C≤P ∧ (∀ q,penaltyTuple p q≤P) ∧
  (∀ q,(job.fields q).length≤P) ∧
  (∀ q,(context y c k pre V idx (DescriptorWeight.weight .penalty (flag marks p) common J).natAbs p q).length≤P) ∧
  wire.length≤P ∧ tail.length≤P ∧ (CellMarkPenalty.table marks).length≤P

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem one_penalty {R C N B:ℕ} (P:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B)
    (V idx:ℕ) (p:PenaltyTuple R B N) (wire tail:List Bool)
    (hD:dataBound P I marks y c k common J pre V idx p wire tail):
    let weights:=fun o=>(bits V (DescriptorWeight.mag common J o)).reverse
    let data:=CellMarkPenalty.table marks
    ∃ t≤cycleClock P,
      Ticks (TM2.step (PenaltyTupleCore.machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)))) t
        (PenaltyTupleCore.cfg (some PenaltyTupleLoop.start) none
          (DescriptorTupleLoad.owners (state I marks y c k pre V idx wire) (UnaryTupleRead.wire (penaltyTuple p)++tail)) data weights)
        (PenaltyTupleCore.cfg none none (DescriptorTupleLoad.owners (state I marks y c k pre V (idx-1)
          ((penaltyJob I marks p k common J pre V idx).wire++wire)) tail) data weights):=by
  intro weights data
  let x:=p.1
  let i:=p.2.1
  let j:=p.2.2.1
  let a:=p.2.2.2.1
  let d:=p.2.2.2.2
  let fl:=flag marks p
  let m:=DescriptorWeight.weight .penalty fl common J
  let job:=penaltyJob I marks p k common J pre V idx
  let w:=B*(N+4)+1
  let ranks:=pre.map (fun t=>t.2.val)
  let src:=context y c k pre V idx m.natAbs p
  let child:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire
  have hw:job.width=w:=penalty_width I marks p k common J pre V idx hlen
  obtain ⟨hV,hIn,hb,hwP,hVP,hNP,hCP,hTuple,hfields,hsrc,hwire,htail,hdata⟩:=hD
  have hx:x.val≤P:=hTuple 0
  have hi:i.val≤P:=hTuple 1
  have hj:j.val≤P:=hTuple 2
  have ha:a.val≤P:=hTuple 3
  have hd:d.val≤P:=hTuple 4
  have hcore:=DescriptorFactor.input_bound .pair I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) w
  have hcfg:Bounded (DescriptorJob.input .pair I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width job.fields wire).stk P:=by
    intro q;cases q with
    | core q=>rw [hw];exact (hcore q).trans hIn
    | writer q=>cases q with
      | none=>exact hwire
      | some z=>
        by_cases hz:z=4
        · subst z;simp [DescriptorJob.input,DescriptorJob.owners,DescriptorJob.ready,FieldPacket.owners]
        · simpa [DescriptorJob.input,DescriptorJob.owners,DescriptorJob.ready,FieldPacket.owners,Function.update_of_ne hz] using hfields z
  have hready:Bounded (FiniteFanout.owners child src) P:=by
    intro q;cases q with
    | source q=>exact hsrc q
    | work=>simp [FiniteFanout.owners]
    | child q=>
      by_cases hq:DescriptorRetire.keep q=false
      · change (child q).length≤P
        rw [show child q=[] from DescriptorContext.persistent_empty ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire q hq];simp
      · cases q with
        | writer q=>cases q with
          | none=>exact hwire
          | some q=>exact False.elim (hq rfl)
        | core q=>cases q with
          | raw q=>cases q <;> first | exact (hcore (.raw .prefix)).trans hIn | exact False.elim (hq rfl)
          | desc q=>cases q <;> first | exact (hcore (.desc .tableI)).trans hIn | exact (hcore (.desc .tableM)).trans hIn | exact False.elim (hq rfl)
          | _=>exact False.elim (hq rfl)
  have hs:∀ q,(PenaltyContext.src x.val N a.val C d.val i.val j.val q).length≤P:=by
    intro q;fin_cases q <;> simp [PenaltyContext.src] <;> assumption
  have hQ:∀ b,(FiniteFanout.owners (CellMarkPenalty.output x.val N a.val d.val C data fl).stk
      (PenaltyContext.src x.val N a.val C d.val i.val j.val) b).length≤P:=by
    intro b;cases b with
    | source q=>exact hs q
    | work=>simp [FiniteFanout.owners]
    | child b=>cases b with
      | read b=>cases b with
        | address b=>cases b <;> simp [FiniteFanout.owners,CellMarkPenalty.output,CellMarkPenalty.cfg,CellMarkPenalty.owners,MarkedRowRead.output,MarkedRowRead.owners,LocalUnaryAddress.owners,MarkedRowRead.tokens,RowLookup.tokens] <;> assumption
        | dense b=>cases b with
          | horner b=>cases b <;> simp [FiniteFanout.owners,CellMarkPenalty.output,CellMarkPenalty.cfg,CellMarkPenalty.owners,MarkedRowRead.output,MarkedRowRead.owners,DenseRowRead.owners,LocalUnaryAddress.owners,MarkedRowRead.tokens,RowLookup.tokens] <;> assumption
          | _=>simp [FiniteFanout.owners,CellMarkPenalty.output,CellMarkPenalty.cfg,CellMarkPenalty.owners,MarkedRowRead.output,MarkedRowRead.owners,DenseRowRead.owners,MarkedRowRead.tokens,RowLookup.tokens] <;> assumption
        | _=>simp [FiniteFanout.owners,CellMarkPenalty.output,CellMarkPenalty.cfg,CellMarkPenalty.owners,MarkedRowRead.output,MarkedRowRead.owners,MarkedRowRead.tokens,RowLookup.tokens] <;> assumption
      | _=>simp [FiniteFanout.owners,CellMarkPenalty.output,CellMarkPenalty.cfg,CellMarkPenalty.owners] <;> assumption
  have hW:LocalRouteCopy.priceFrom PenaltyContext.routes ⟨0,PenaltyContext.Kpos⟩ (PenaltyContext.src x.val N a.val C d.val i.val j.val)+
      MarkedRowRead.price x.val N a.val C+MarkedRowRead.price x.val N d.val C+i.val+j.val+2*C+6+
      PenaltyContext.K*(P+1)+3+1+2*V+5≤weightClock P:=by
    have hfan:=DescriptorTupleEmit.fanout_bound PenaltyContext.routes ⟨0,PenaltyContext.Kpos⟩ (PenaltyContext.src x.val N a.val C d.val i.val j.val) P hs
    change _≤(PenaltyContext.K-0)*(2*P+4)+1 at hfan
    simp only [Nat.sub_zero] at hfan
    have hA:=markedPrice_mono hx hNP ha hCP
    have hD:=markedPrice_mono hx hNP hd hCP
    unfold weightClock
    omega
  have hprefix:∀ z∈ranks,z<N:=by intro z hz;obtain ⟨q,_,rfl⟩:=List.mem_map.mp hz;exact q.2.isLt
  have hm:=DescriptorTupleEmit.cycle_price_bound (K:=5) P .pair I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width job.fields src hprefix
    (by rw [hw];exact hIn) hb (hw.trans_le hwP) hfields hsrc
  have H:=PenaltyTupleCore.source_one I marks x y c i j a d k common J pre hp V idx P P P P wire tail
  dsimp only at H
  let term:=WeightedTagSource.term (⟨TokenTagStream.descriptorKind .pair I marks x y c i j a d,k,(m:ℚ)⟩:WeightedTagSource.Descr B N)
  have hectx:DescriptorContext.context false (B-pre.length) N C x.val y.val c.val i.val j.val a.val d.val k (k+2)
      (RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) term idx).width V term.multiplier.num.natAbs idx=src:=by
    change DescriptorContext.context false (B-pre.length) N C x.val y.val c.val i.val j.val a.val d.val k (k+2) job.width V (m:ℚ).num.natAbs idx=src
    rw [hw,DescriptorWeight.intRat_num]
    exact (context_exact y c k pre V idx m.natAbs p).symm
  -- Name the literal source descriptor term in H before changing only
  -- the width-dependent context. All actual source state is retained.
  change ∀ (_:∀ q:Fin 5,penaltyTuple p q≤P),_ at H
  have H:=H hTuple (hw.trans_le hV) hcfg
  dsimp [term,m,fl,flag,x,i,j,a,d] at hectx
  rw [hectx] at H
  obtain ⟨n,hn,h⟩:=H hready hQ
  change Ticks (TM2.step (PenaltyTupleCore.machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)))) n
    (PenaltyTupleCore.cfg (some PenaltyTupleLoop.start) none
      (DescriptorTupleLoad.owners (DescriptorTupleEmit.emptyRanks penaltyMap (FiniteFanout.owners child (Function.update src 18 [])))
       (UnaryTupleRead.wire (penaltyTuple p)++tail)) data weights)
    (PenaltyTupleCore.cfg none none (DescriptorTupleLoad.owners
      (Function.update (Function.update (DescriptorTupleEmit.emptyRanks penaltyMap
       (FiniteFanout.owners (DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (job.wire++wire)) src))
        (.source 19) (List.replicate (idx-1) false)) (.source 18) []) tail) data weights) at h
  unfold src child at h
  rw [input_state,output_state] at h
  refine ⟨n,?_,h⟩
  let pprice:=LocalRouteCopy.priceFrom DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src+
    DescriptorRetire.price (DescriptorFactor.price .pair I marks x y c i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width+
      FieldPacketWriter.size job.fields 12+3) P+2
  let wprice:=LocalRouteCopy.priceFrom PenaltyContext.routes ⟨0,PenaltyContext.Kpos⟩ (PenaltyContext.src x.val N a.val C d.val i.val j.val)+
      MarkedRowRead.price x.val N a.val C+MarkedRowRead.price x.val N d.val C+i.val+j.val+2*C+6+
      PenaltyContext.K*(P+1)+3+1+2*V+5
  change n≤5*(P+2)+2+wprice+1+pprice+5*(P+pprice*6+tail.length+1)+3+V+2 at hn
  change 5*(P+2)+2+pprice+5*(P+pprice*6+P+1)+3≤DescriptorTupleEmit.cycleClock 5 P at hm
  change wprice≤weightClock P at hW
  unfold cycleClock
  omega

def emit {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (k common:ℕ) (J:ℤ)
    (pre:List (ColumnToken B N)) (V:ℕ):List (PenaltyTuple R B N)→ℕ→List Bool→List Bool
  | [],_,wire=>wire
  | p::xs,idx,wire=>emit I marks k common J pre V xs (idx-1) ((penaltyJob I marks p k common J pre V idx).wire++wire)
def bounds {R C N B:ℕ} (P:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V:ℕ):
    List (PenaltyTuple R B N)→ℕ→List Bool→Prop
  | [],_,_=>True
  | p::xs,idx,wire=>dataBound P I marks y c k common J pre V idx p wire (DescriptorTupleLoop.wire (xs.map penaltyTuple)) ∧
    bounds P I marks y c k common J pre V xs (idx-1) ((penaltyJob I marks p k common J pre V idx).wire++wire)
theorem encoded_penalties {R C N B:ℕ} (P:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B) (V:ℕ)
    (xs:List (PenaltyTuple R B N)) (idx:ℕ) (wire:List Bool)
    (hB:bounds P I marks y c k common J pre V xs idx wire):
    let weights:=fun o=>(bits V (DescriptorWeight.mag common J o)).reverse
    let data:=CellMarkPenalty.table marks
    ∃ t≤xs.length*(cycleClock P+1)+2,
      Ticks (TM2.step (PenaltyTupleLoop.machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)))) t
        (PenaltyTupleLoop.cfg (some .check) (state I marks y c k pre V idx wire) (DescriptorTupleLoop.wire (xs.map penaltyTuple)) data weights)
        (PenaltyTupleLoop.cfg none (state I marks y c k pre V (idx-xs.length) (emit I marks k common J pre V xs idx wire)) [] data weights):=by
  intro weights data
  induction xs generalizing idx wire with
  | nil=>
    refine ⟨2,by simp,?_⟩
    exact PenaltyTupleLoop.finish _ _ _ (state I marks y c k pre V idx wire) [] data weights
  | cons p xs ih=>
    obtain ⟨hdata,hrest⟩:=hB
    obtain ⟨t,ht,h⟩:=one_penalty P I marks y c k common J pre hp hlen V idx p wire (DescriptorTupleLoop.wire (xs.map penaltyTuple)) hdata
    have h₁:=PenaltyTupleLoop.one_cycle _ _ _ (penaltyTuple p) _ _ _ _ _ t h
    obtain ⟨s,hs,hr⟩:=ih (idx-1) ((penaltyJob I marks p k common J pre V idx).wire++wire) hrest
    refine ⟨t+1+s,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega
    · have he:(idx-1)-xs.length=idx-(p::xs).length:=by simp;omega
      rw [he] at hr
      simpa [DescriptorTupleLoop.wire,List.map_cons,List.flatMap_cons,List.append_assoc,emit] using ticks_join h₁ hr
end SharpSparseBases.Algorithm.Binary.PenaltySourceState
