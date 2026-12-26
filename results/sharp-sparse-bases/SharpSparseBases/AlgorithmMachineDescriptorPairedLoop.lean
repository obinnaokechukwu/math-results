module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleUniform
public import SharpSparseBases.AlgorithmMachineDescriptorTupleLoop
import Mathlib.Tactic

/-! The paired-mark family has a single retained multiplier and sign.
The real source tuple loop generates a job for each read row rank.
It maintains a single physical cumulative packet stream and a
saturating descending index. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPairedLoop
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorTupleLoad (pairedMap paired_inj paired_not_index)
open DescriptorTupleEmit (cycleClock emptyRanks)
open DescriptorTupleLoop

abbrev Triple (R C:ℕ):Type:=Fin C×Fin R×Fin R
def pairJob {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (p:Triple R C) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N)) (V idx:ℕ):RawScoreLoop.Job:=
  RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length)
    (pairedScoreTerm (I p.2.1) (WeightedGreedy.markColumns (I p.2.1) (marks p.2.1) p.1)
      (I p.2.2) (WeightedGreedy.markColumns (I p.2.2) (marks p.2.2) p.1) k u) idx
theorem pair_width {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (p:Triple R C)
    (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N)) (V idx:ℕ)
    (hp:pre.length≤B):(pairJob I marks p k u pre V idx).width=B*(N+4)+1:=by
  unfold pairJob RawScoreLoop.sourceJob RawScoreLoop.Job.width FactorLoop.commonWidth
  simp only [sampled_aggregate_length,Nat.add_zero,List.length_drop,columnSupports,List.length_ofFn]
  have he:pre.length+(B-pre.length)=B:=by omega
  rw [he]
def tuple (p:Triple R C):Fin 3→ℕ:=![p.1.val,p.2.1.val,p.2.2.val]
def context {N B:ℕ} (_R C:ℕ) (i j:Fin B) (a d:Fin N) (k:ℕ)
    (u:ℚ) (pre:List (ColumnToken B N)) (V idx x y c:ℕ):Fin 20→List Bool:=
  Function.update (Function.update (Function.update (Function.update
    (DescriptorContext.context true (B-pre.length) N C 0 0 0 i.val j.val a.val d.val
     k (k+2) (B*(N+4)+1) V u.num.natAbs 0)
     4 (List.replicate x false)) 5 (List.replicate y false)) 6 (List.replicate c false)) 19 (List.replicate idx false)
theorem context_exact {N B:ℕ} (R C:ℕ) (i j:Fin B) (a d:Fin N) (k:ℕ)
    (u:ℚ) (pre:List (ColumnToken B N)) (V idx x y c:ℕ):
    context R C i j a d k u pre V idx x y c=DescriptorContext.context true (B-pre.length) N C x y c i.val j.val a.val d.val
      k (k+2) (B*(N+4)+1) V u.num.natAbs idx:=by
  funext q
  fin_cases q <;> rfl
def state {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N)) (V idx:ℕ) (wire:List Bool):
    DescriptorEmitJob.Bank→List Bool:=
  FiniteFanout.owners (DescriptorContext.persistent (pre.map fun t=>t.2.val)
    (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire) (context R C i j a d k u pre V idx 0 0 0)
theorem state_row {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N))
    (V idx x y c:ℕ) (wire:List Bool):
    emptyRanks pairedMap (FiniteFanout.owners (DescriptorContext.persistent (pre.map fun t=>t.2.val)
    (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire) (context R C i j a d k u pre V idx x y c))=
    state I marks i j a d k u pre V idx wire:=by
  funext b
  cases b with
  | child b=>simp [state,emptyRanks,FiniteFanout.owners]
  | work=>simp [state,emptyRanks,FiniteFanout.owners]
  | source q=>
    by_cases h:q=4∨q=5∨q=6
    · rcases h with h|h|h <;> subst q
      · have h':∃ a:Fin 3,(FiniteFanout.Bank.source 4:DescriptorEmitJob.Bank)=.source (pairedMap a):=⟨1,rfl⟩
        rw [emptyRanks,ite_eq_left h'];rfl
      · have h':∃ a:Fin 3,(FiniteFanout.Bank.source 5:DescriptorEmitJob.Bank)=.source (pairedMap a):=⟨2,rfl⟩
        rw [emptyRanks,ite_eq_left h'];rfl
      · have h':∃ a:Fin 3,(FiniteFanout.Bank.source 6:DescriptorEmitJob.Bank)=.source (pairedMap a):=⟨0,rfl⟩
        rw [emptyRanks,ite_eq_left h'];rfl
    · have h':¬∃ a:Fin 3,(FiniteFanout.Bank.source q:DescriptorEmitJob.Bank)=.source (pairedMap a):=by
        rintro ⟨a,ha⟩;fin_cases a <;> exact h (by have e:=FiniteFanout.Bank.source.inj ha;first | exact Or.inl e | exact Or.inr (Or.inl e) | exact Or.inr (Or.inr e))
      have h4:q≠4:=fun e=>h (Or.inl e)
      have h5:q≠5:=fun e=>h (Or.inr (Or.inl e))
      have h6:q≠6:=fun e=>h (Or.inr (Or.inr e))
      simp only [state,emptyRanks,h',ite_false,FiniteFanout.owners,context]
      by_cases h19:q=19
      · subst q;simp
      · simp only [Function.update_of_ne h19,Function.update_of_ne h6,Function.update_of_ne h5,Function.update_of_ne h4]
theorem state_dec {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N))
    (V idx:ℕ) (wire:List Bool):
    Function.update (state I marks i j a d k u pre V idx wire) (.source 19) (List.replicate (idx-1) false)=
    state I marks i j a d k u pre V (idx-1) wire:=by
  funext b
  cases b with
  | child b=>simp [state,FiniteFanout.owners]
  | work=>simp [state,FiniteFanout.owners]
  | source q=>
    by_cases h:q=19
    · subst q;rfl
    · rw [Function.update_of_ne (fun e=>h (FiniteFanout.Bank.source.inj e))]
      simp only [state,FiniteFanout.owners,context,Function.update_of_ne h]

def dataBound {R C N B:ℕ} (P:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N)) (V idx:ℕ)
    (p:Triple R C) (wire tail:List Bool):Prop:=
  let w:=B*(N+4)+1
  let job:=pairJob I marks p k u pre V idx
  w≤V ∧ DescriptorFactor.inputLen I marks i.val j.val a.val d.val (pre.map fun t=>t.2.val) (B-pre.length) (k+2) w≤P ∧
  k+2≤P ∧ w≤P ∧ (∀ q,(job.fields q).length≤P) ∧ (∀ q,(context R C i j a d k u pre V idx p.2.1.val p.2.2.val p.1.val q).length≤P) ∧
  wire.length≤P ∧ tail.length≤P

theorem one_pair {R C N B:ℕ} (P:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B)
    (V idx:ℕ) (p:Triple R C) (wire tail:List Bool)
    (hD:dataBound P I marks i j a d k u pre V idx p wire tail) (hx:∀ q,tuple p q≤P):
    ∃ t≤cycleClock 3 P,
      Ticks (TM2.step (DescriptorTupleEmit.machine pairedMap paired_inj .paired (decide (0≤u.num)))) t
        (DescriptorTupleEmit.cfg (some (DescriptorTupleLoop.beginCycle 3)) (state I marks i j a d k u pre V idx wire)
          (UnaryTupleRead.wire (tuple p)++tail))
        (DescriptorTupleEmit.cfg none (state I marks i j a d k u pre V (idx-1) ((pairJob I marks p k u pre V idx).wire++wire)) tail):=by
  let job:=pairJob I marks p k u pre V idx
  let w:=B*(N+4)+1
  let ranks:=pre.map (fun t=>t.2.val)
  let src:=context R C i j a d k u pre V idx p.2.1.val p.2.2.val p.1.val
  let child:=DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire
  have hw:job.width=w:=pair_width I marks p k u pre V idx hlen
  obtain ⟨hV,hIn,hb,hwP,hfields,hsrc,hwire,htail⟩:=hD
  have hcore:=DescriptorFactor.input_bound .paired I marks p.2.1 p.2.2 p.1 i.val j.val a.val d.val ranks (B-pre.length) (k+2) w
  have hcfg:Bounded (DescriptorJob.input .paired I marks p.2.1 p.2.2 p.1 i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width job.fields wire).stk P:=by
    intro q
    cases q with
    | core q=>
      rw [hw]
      exact (hcore q).trans hIn
    | writer q=>cases q with
      | none=>exact hwire
      | some z=>
        by_cases hz:z=4
        · subst z;simp [DescriptorJob.input,DescriptorJob.owners,DescriptorJob.ready,FieldPacket.owners]
        · simpa [DescriptorJob.input,DescriptorJob.owners,DescriptorJob.ready,FieldPacket.owners,Function.update_of_ne hz] using hfields z
  have hready:Bounded (FiniteFanout.owners child src) P:=by
    intro q
    cases q with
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
  have htuple:∀ q:Fin 3,src (pairedMap q)=List.replicate (tuple p q) false:=by intro q;fin_cases q <;> rfl
  have hu:∀ q:Fin 3,tuple p q≤P:=hx
  have hs:job.sign=decide (0≤u.num):=rfl
  have H:=DescriptorTupleEmit.source_cycle_uniform (K:=3) (by decide) pairedMap paired_inj paired_not_index (tuple p) P hu
    .paired I marks p.2.1 p.2.2 p.1 i j a d k u pre hp V idx wire tail
  -- The paired source descriptor is exactly pairedScoreTerm;
  -- the coefficient width is independent of row rank.
  change ∀ (_:job.width≤V),_ at H
  have hwV:job.width≤V:=hw.trans_le hV
  have H:=H hwV hcfg
  dsimp only at H
  let rawTerm:WeightedTagSource.Descr B N:=⟨TokenTagStream.descriptorKind .paired I marks p.2.1 p.2.2 p.1 i j a d,k,u⟩
  have hectx:DescriptorContext.context (DescriptorContext.paired .paired) (B-pre.length) N C p.2.1.val p.2.2.val p.1.val i.val j.val a.val d.val k (k+2)
      (RawScoreLoop.sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) (WeightedTagSource.term rawTerm) idx).width V
      (WeightedTagSource.term rawTerm).multiplier.num.natAbs idx=src:=by
    change DescriptorContext.context true (B-pre.length) N C p.2.1.val p.2.2.val p.1.val i.val j.val a.val d.val k (k+2) job.width V u.num.natAbs idx=src
    rw [hw]; exact (context_exact R C i j a d k u pre V idx p.2.1.val p.2.2.val p.1.val).symm
  -- Rewrite only the literal width-dependent context, then invoke
  -- the actual generic source cycle proof and identify both states.
  dsimp only [rawTerm] at hectx
  rw [hectx] at H
  have H:=H hready htuple (by change DescriptorFactor.inputLen I marks i.val j.val a.val d.val ranks (B-pre.length) (k+2) job.width≤P;rw [hw];exact hIn) hb (hw.trans_le hwP) hfields hsrc htail
  obtain ⟨t,ht,h⟩:=H
  change Ticks (TM2.step (DescriptorTupleEmit.machine pairedMap paired_inj .paired (decide (0≤u.num)))) t
    (DescriptorTupleEmit.cfg (some (DescriptorTupleLoop.beginCycle 3)) (emptyRanks pairedMap (FiniteFanout.owners child src)) (UnaryTupleRead.wire (tuple p)++tail))
    (DescriptorTupleEmit.cfg none (Function.update (emptyRanks pairedMap (FiniteFanout.owners (DescriptorContext.persistent ranks (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (job.wire++wire)) src)) (.source 19) (List.replicate (idx-1) false)) tail) at h
  unfold child src at h
  rw [state_row,state_row,state_dec] at h
  exact ⟨t,ht,h⟩

def emit {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N)) (V:ℕ):
    List (Triple R C)→ℕ→List Bool→List Bool
  | [],_,wire=>wire
  | p::xs,idx,wire=>emit I marks k u pre V xs (idx-1) ((pairJob I marks p k u pre V idx).wire++wire)
def bounds {R C N B:ℕ} (P:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N)) (V:ℕ):
    List (Triple R C)→ℕ→List Bool→Prop
  | [],_,_=>True
  | p::xs,idx,wire=>(∀ q,tuple p q≤P) ∧ dataBound P I marks i j a d k u pre V idx p wire (DescriptorTupleLoop.wire (xs.map tuple)) ∧
    bounds P I marks i j a d k u pre V xs (idx-1) ((pairJob I marks p k u pre V idx).wire++wire)

theorem encoded_pairs {R C N B:ℕ} (P:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B) (V:ℕ)
    (xs:List (Triple R C)) (idx:ℕ) (wire:List Bool)
    (hB:bounds P I marks i j a d k u pre V xs idx wire):
    ∃ t≤xs.length*(cycleClock 3 P+1)+2,
      Ticks (TM2.step (DescriptorTupleLoop.machine pairedMap paired_inj .paired (decide (0≤u.num)))) t
        (DescriptorTupleLoop.cfg (some .check) (state I marks i j a d k u pre V idx wire) (DescriptorTupleLoop.wire (xs.map tuple)))
        (DescriptorTupleLoop.cfg none (state I marks i j a d k u pre V (idx-xs.length) (emit I marks k u pre V xs idx wire)) []) :=by
  induction xs generalizing idx wire with
  | nil=>
    refine ⟨2,by simp,?_⟩
    exact DescriptorTupleLoop.finish pairedMap paired_inj .paired (decide (0≤u.num)) (state I marks i j a d k u pre V idx wire) []
  | cons p xs ih=>
    obtain ⟨hx,hdata,hrest⟩:=hB
    obtain ⟨t,ht,h⟩:=one_pair P I marks i j a d k u pre hp hlen V idx p wire (DescriptorTupleLoop.wire (xs.map tuple)) hdata hx
    have h₁:=DescriptorTupleLoop.one_cycle (by decide) pairedMap paired_inj .paired (decide (0≤u.num)) (tuple p) _ _ _ t h
    obtain ⟨s,hs,hr⟩:=ih (idx-1) ((pairJob I marks p k u pre V idx).wire++wire) hrest
    refine ⟨t+1+s,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega
    · have he:(idx-1)-xs.length=idx-(p::xs).length:=by simp;omega
      rw [he] at hr
      simpa [DescriptorTupleLoop.wire,List.map_cons,List.flatMap_cons,List.append_assoc,emit] using ticks_join h₁ hr
end SharpSparseBases.Algorithm.Binary.DescriptorPairedLoop
