module
public import SharpSparseBases.AlgorithmMachinePivotRowSource
public import SharpSparseBases.AlgorithmMachineReverseFieldQueue
public import SharpSparseBases.AlgorithmMachineBucketSource
import Mathlib.Tactic
/-! Actual top-row pipeline: source dense F → genuine intersection
scores → paid reverse of framed score list → stable physical bucket
selection. No precomputed intersection or ranking supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotTopRowsPipeline
open SharpSparseBases.Algorithm WeightedGreedy
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank (K:ℕ) | row (b:PivotRowLoop.Bank K) | queue (b:ReverseFieldQueue.Bank) | bucket (b:BucketLoop.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | row (p:PivotRowLoop.Phase K) | queue (p:ReverseFieldQueue.Phase) | reset | bucket (p:BucketLoop.Phase) | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def rowLayout (K:ℕ):Layout (@PivotRowLoop.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.row,fun _ _ h=>Bank.row.inj h⟩,fun _=>Equiv.refl Bool⟩
def queueSlot {K:ℕ}:ReverseFieldQueue.Bank→Bank K
  | .input=>.row .tail | .out=>.bucket .scores | b=>.queue b
def queueLayout (K:ℕ):Layout ReverseFieldQueue.Alphabet (@Alphabet K):=
  ⟨⟨queueSlot,by intro a b h;cases a <;> cases b <;> simp_all [queueSlot]⟩,fun _=>Equiv.refl Bool⟩
def bucketLayout (K:ℕ):Layout BucketLoop.Alphabet (@Alphabet K):=
  ⟨⟨Bank.bucket,fun _ _ h=>Bank.bucket.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ} (axis last i:Fin K):Phase K→Stmt K
  | .row p=>relocate (rowLayout K) Phase.row (fun _=>.queue .next) (PivotRowLoop.machine axis last i p)
  | .queue p=>relocate (queueLayout K) Phase.queue (fun _=>.reset) (ReverseFieldQueue.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.bucket (.copy false false (.read false)))
  | .bucket p=>relocate (bucketLayout K) Phase.bucket (fun _=>.done) (BucketLoop.machine p)
  | .done=>.halt
def owners {K:ℕ} (row:PivotRowLoop.Bank K→List Bool) (bucket:BucketLoop.Bank→List Bool):Bank K→List Bool
  | .row b=>row b | .bucket b=>bucket b | .queue _=>[]
def cfg {K:ℕ} (q:Option (Phase K)) (v:Register) (row:PivotRowLoop.Bank K→List Bool) (bucket:BucketLoop.Bank→List Bool):Cfg K:=
  ⟨q,v,owners row bucket⟩
theorem stack_calls {K:ℕ} (axis last i:Fin K) (q:Phase K):stackCalls (machine axis last i q)≤4:=by
  cases q with
  | row p=>rw [machine,relocate_calls];exact PivotRowLoop.stack_calls axis last i p
  | queue p=>rw [machine,relocate_calls];exact (ReverseFieldQueue.stack_calls p).trans (by decide)
  | bucket p=>rw [machine,relocate_calls];exact (BucketLoop.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]

theorem liftExact {J P:Type} [DecidableEq J] {K:ℕ}
    (axis last i:Fin K) (e:Layout (fun _:J=>Bool) (@Alphabet K)) (tag:P→Phase K) (finish:Register→Phase K)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine axis last i (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {s:J→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank K→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step (machine axis last i)) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child (machine axis last i) code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

theorem rowStage {K:ℕ} (axis last i:Fin K)
    (start finish:PivotRowLoop.Bank K→List Bool) (bucket:BucketLoop.Bank→List Bool) (n:ℕ)
    (h:Ticks (TM2.step (PivotRowLoop.machine axis last i)) n ⟨some .next,none,start⟩ ⟨none,none,finish⟩):
    Ticks (TM2.step (machine axis last i)) n (cfg (some (.row .next)) none start bucket)
      (cfg (some (.queue .next)) none finish bucket):=by
  apply liftExact axis last i (rowLayout K) Phase.row (fun _=>.queue .next) (PivotRowLoop.machine axis last i) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  · funext b;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with | row b=>exact (hj b rfl).elim | _=>rfl

theorem reverseStage {K:ℕ} (axis last i:Fin K) (row:PivotRowLoop.Bank K→List Bool)
    (bucket:BucketLoop.Bank→List Bool) (xs:List (List Bool))
    (hrow:row .tail=TrialList.queueWire xs) (hb:bucket .scores=[false]):
    Ticks (TM2.step (machine axis last i)) ((xs.map (fun x=>7*x.length+11)).sum+2)
      (cfg (some (.queue .next)) none row bucket)
      (cfg (some .reset) (some false) (Function.update row .tail [])
        (Function.update bucket .scores (TrialList.queueWire xs.reverse))):=by
  apply liftExact axis last i (queueLayout K) Phase.queue (fun _=>.reset) ReverseFieldQueue.machine (fun _=>rfl) (ReverseFieldQueue.encoded_reverse xs)
  · refine ⟨rfl,rfl,?_⟩
    funext b;change List.map id _=_;rw [List.map_id]
    cases b <;> first | exact hrow | exact hb | rfl
  · funext b;change List.map id _=_;rw [List.map_id]
    cases b <;> rfl
  · intro j hj;cases j with
    | row b=>
      by_cases h:b=.tail
      · subst b;exact (hj .input rfl).elim
      · exact Function.update_of_ne h _ _
    | bucket b=>
      by_cases h:b=.scores
      · subst b;exact (hj .out rfl).elim
      · exact Function.update_of_ne h _ _
    | _=>rfl

theorem bucketStage {K:ℕ} (axis last i:Fin K) (row:PivotRowLoop.Bank K→List Bool)
    (start finish:BucketLoop.Bank→List Bool) (n:ℕ)
    (h:Ticks (TM2.step BucketLoop.machine) n ⟨some (.copy false false (.read false)),none,start⟩ ⟨none,none,finish⟩):
    Ticks (TM2.step (machine axis last i)) n (cfg (some (.bucket (.copy false false (.read false)))) none row start)
      (cfg (some .done) none row finish):=by
  apply liftExact axis last i (bucketLayout K) Phase.bucket (fun _=>.done) BucketLoop.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  · funext b;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with | bucket b=>exact (hj b rfl).elim | _=>rfl

theorem joinStages {K:ℕ} (axis last i:Fin K) (rowStart rowEnd:PivotRowLoop.Bank K→List Bool)
    (bucketStart bucketEnd:BucketLoop.Bank→List Bool) (xs:List (List Bool)) (n m:ℕ)
    (hrow:rowEnd .tail=TrialList.queueWire xs) (hb:bucketStart .scores=[false])
    (hr:Ticks (TM2.step (PivotRowLoop.machine axis last i)) n ⟨some .next,none,rowStart⟩ ⟨none,none,rowEnd⟩)
    (hs:Ticks (TM2.step BucketLoop.machine) m
      ⟨some (.copy false false (.read false)),none,Function.update bucketStart .scores (TrialList.queueWire xs.reverse)⟩
      ⟨none,none,bucketEnd⟩):
    Ticks (TM2.step (machine axis last i)) (n+((xs.map (fun x=>7*x.length+11)).sum+2)+1+m+1)
      (cfg (some (.row .next)) none rowStart bucketStart)
      (cfg none none (Function.update rowEnd .tail []) bucketEnd):=by
  have h1:=rowStage axis last i rowStart rowEnd bucketStart n hr
  have h2:=reverseStage axis last i rowEnd bucketStart xs hrow hb
  have h3:TM2.step (machine axis last i) (cfg (some .reset) (some false) (Function.update rowEnd .tail [])
        (Function.update bucketStart .scores (TrialList.queueWire xs.reverse)))=
      some (cfg (some (.bucket (.copy false false (.read false)))) none (Function.update rowEnd .tail [])
        (Function.update bucketStart .scores (TrialList.queueWire xs.reverse))) :=rfl
  have h4:=bucketStage axis last i (Function.update rowEnd .tail []) _ bucketEnd m hs
  have h5:TM2.step (machine axis last i) (cfg (some .done) none (Function.update rowEnd .tail []) bucketEnd)=
      some (cfg none none (Function.update rowEnd .tail []) bucketEnd):=rfl
  exact ticks_join (ticks_join (ticks_join (ticks_join h1 h2) (ticks_one h3)) h4) (ticks_one h5)
end SharpSparseBases.Algorithm.Binary.PivotTopRowsPipeline

namespace SharpSparseBases.Algorithm.Binary.PivotTopRowsPipeline
open SharpSparseBases.Algorithm WeightedGreedy
open Turing ConditionalTM2
variable {d R N:ℕ} {Z:Fin d→Type} [∀j,DecidableEq (Z j)] [∀j,Fintype (Z j)]

omit [∀j,Fintype (Z j)] in
theorem encoded_source_pipeline (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p:Fin R) (U quota:ℕ)
    (hR:R≤U) (hN:N≤U) (hb:∀j,b j≤U):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F)
      (LocalGridMembership.dims d R N b)
    let base:=PivotIntersectionScan.baseDigits b rz z
    let axis:Fin (d+2):=0
    let last:=Fin.last (d+1)
    let W:=PivotIntersectionScan.pairClockBound (d+2) U data.length
    let i:Fin (d+2):=0
    let scores:=List.ofFn (pivotIntersection F z p)
    let eligible:=List.ofFn fun x:Fin R=>decide (x≠p)
    let initialBucket:=BucketLoop.owners [false] eligible [] [] [] quota N false (List.replicate R false)
    ∃n≤R*PivotRowLoop.rowClock N W+2+R*(7*N+11)+2+1+(N+1)*BucketLoop.passClock scores N N+1+1,
      ∃out:Cfg (d+2),Ticks (TM2.step (machine axis last i)) n
        (cfg (some (.row .next)) none (PivotRowLoop.owners axis last rad base p.val 0 0 data R N 0 0 [false]) initialBucket) out ∧
      out.l=none ∧ ∃side:Bool,∀j:Fin R,((out.stk (.bucket (.mask side))).reverse)[j.val]?.getD false=true↔
        j∈topRows (pivotIntersection F z p) p quota:=by
  intro rad data base axis last W i scores eligible initialBucket
  obtain ⟨n,hn,hr⟩:=PivotRowLoop.encoded_source_rows b rz F z p U hR hN hb
  let xs:=List.ofFn fun x:Fin R=>List.replicate (pivotIntersection F z p x) true
  let zBucket:=BucketLoop.descend scores eligible N quota (List.replicate R false)
  have hscore:∀x:Fin R,pivotIntersection F z p x≤N:=by
    intro x
    unfold pivotIntersection
    simpa using Finset.card_le_univ (s:=rawPivotColumns F p z∩rawPivotColumns F x z)
  obtain ⟨m,hm,side,hs,hbits⟩:=BucketLoop.encoded_source_topRows (pivotIntersection F z p) p N quota hscore
  let bEnd:=BucketLoop.owners (BucketLoop.scoreWire scores) eligible [] [] [] zBucket.1 0 side zBucket.2
  let rStart:=PivotRowLoop.owners axis last rad base p.val 0 0 data R N 0 0 [false]
  let rEnd:=PivotRowLoop.owners axis last rad base p.val R 0 data 0 N 0 0 (TrialList.queueWire xs.reverse)
  have hq:TrialList.queueWire xs=BucketLoop.scoreWire scores:=by
    unfold BucketLoop.scoreWire scores xs
    congr 1
    simp [List.map_ofFn,BucketScan.tok,Function.comp_def]
  have hrow:rEnd .tail=TrialList.queueWire xs.reverse:=rfl
  have hbt:initialBucket .scores=[false]:=rfl
  have he (ls:List (List Bool)):ls.flatMap (fun word=>true::FieldParse.wire word)++[false]=TrialList.queueWire ls:=by
    induction ls with
    | nil=>rfl
    | cons x ls ih=>simp [TrialList.queueWire,List.flatMap_cons,List.append_assoc,ih]
  rw [he] at hr
  have hh:Ticks (TM2.step (PivotRowLoop.machine axis last i)) n ⟨some .next,none,rStart⟩ ⟨none,none,rEnd⟩:=hr
  have hB:Function.update initialBucket .scores (TrialList.queueWire xs)=BucketLoop.owners
      (BucketLoop.scoreWire scores) eligible [] [] [] quota N false (List.replicate R false):=by
    rw [hq]
    funext k
    cases k <;> rfl
  have ht:Ticks (TM2.step BucketLoop.machine) m
    ⟨some (.copy false false (.read false)),none,Function.update initialBucket .scores (TrialList.queueWire xs.reverse.reverse)⟩ ⟨none,none,bEnd⟩:=by
    rw [List.reverse_reverse,hB]
    exact hs
  have H:=joinStages axis last i rStart rEnd initialBucket bEnd xs.reverse n m hrow hbt hh ht
  have hlen:(xs.reverse.map (fun x=>7*x.length+11)).sum≤R*(7*N+11):=by
    have hL:∀a∈xs.reverse,7*a.length+11≤7*N+11:=by
      intro a ha
      rw [List.mem_reverse] at ha
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp ha
      simp only [List.length_replicate]
      have :=hscore j
      omega
    calc _≤(xs.reverse.map (fun _=>7*N+11)).sum:=List.sum_le_sum hL
         _=_:=by simp [xs,Function.comp_def]
  refine ⟨_,?_,_,H,rfl,side,fun j=>?_⟩
  · change n≤R*PivotRowLoop.rowClock N W+2 at hn
    change m≤(N+1)*BucketLoop.passClock scores N N+1 at hm
    omega
  · change ((bEnd (.mask side)).reverse)[j.val]?.getD false=true↔_
    simpa [bEnd,BucketLoop.owners,zBucket,scores,eligible] using hbits j
end SharpSparseBases.Algorithm.Binary.PivotTopRowsPipeline
