module
public import SharpSparseBases.AlgorithmMachineCellMask
public import SharpSparseBases.AlgorithmMachineLocalEnumeration
public import SharpSparseBases.AlgorithmMachineFieldEmit
public import SharpSparseBases.AlgorithmMachineTrialList
import Mathlib.Tactic
/-! Actual exhaustive singleton box-mask stream, from unary alphabet sizes
initialized as rank/complement stacks. Each odometer cell produces its
whole physical one-hot coordinate mask; the length-prefixed mask is
prepended to the queue, giving the reverse enumeration order required by
TrialList. No precomputed masks or candidate grids are an input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SingleMaskEnum
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (Banks State initialState iterate overflow capacity)
inductive Bank (K:ℕ) | axis (b:LocalOdometer.Bank K) | maskSaved | mask | emitRev | emitCount | queue
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | mask (p:CellMask.Phase K) | emit (p:FieldEmit.Phase) | marker
  | advance (p:LocalOdometer.Phase K) | after | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register

def maskSlot {K:ℕ}:CellMask.Bank K→Bank K
  | .lo i=>.axis (.lo i) | .hi i=>.axis (.hi i) | .saved=>.maskSaved | .out=>.mask
set_option linter.unusedTactic false in
def maskLayout (K:ℕ):Layout (@CellMask.Alphabet K) (@Alphabet K):=
  ⟨⟨maskSlot,by
    intro a b h;cases a <;> cases b <;> first | rfl | (cases h <;> rfl)⟩,fun _=>Equiv.refl Bool⟩
def emitSlot {K:ℕ}:FieldEmit.Bank→Bank K
  | .word=>.mask | .rev=>.emitRev | .count=>.emitCount | .out=>.queue
def emitLayout (K:ℕ):Layout FieldEmit.Alphabet (@Alphabet K):=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def odoLayout (K:ℕ):Layout (@LocalOdometer.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.axis,fun _ _ h=>Bank.axis.inj h⟩,fun _=>Equiv.refl Bool⟩
def go {K:ℕ} (p:Phase K):Stmt K:=.goto fun _=>p
def machine {K:ℕ}:Phase K→Stmt K
  | .mask p=>relocate (maskLayout K) Phase.mask (fun _=>.emit .read) (CellMask.machine p)
  | .emit p=>relocate (emitLayout K) Phase.emit (fun _=>.marker) (FieldEmit.machine p)
  | .marker=>.push .queue (fun _=>true) (go (.advance (LocalOdometer.firstPhase K)))
  | .advance p=>relocate (odoLayout K) Phase.advance (fun _=>.after) (LocalOdometer.machine p)
  | .after=>.branch (fun b=>b.getD false) (go .done) (go (.mask (CellMask.firstPhase K)))
  | .done=>.halt
def owners {K:ℕ} (s:State K) (mask queue:List Bool):Bank K→List Bool
  | .axis b=>LocalOdometer.owners s.1 s.2 b | .mask=>mask | .queue=>queue | _=>[]
def cfg {K:ℕ} (p:Option (Phase K)) (r:Register) (s:State K) (mask queue:List Bool):Cfg K:=
  ⟨p,r,owners s mask queue⟩

theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤3:=by
  cases p with
  | mask p=>rw [machine,relocate_calls];exact CellMask.stack_calls p
  | emit p=>rw [machine,relocate_calls];exact FieldEmit.stack_calls p
  | marker=>simp [machine,go,stackCalls]
  | advance p=>rw [machine,relocate_calls];exact (LocalOdometer.stack_calls p).trans (by decide)
  | after=>simp [machine,go,stackCalls]
  | done=>simp [machine,stackCalls]

theorem liftExact {J P:Type} [DecidableEq J]
    {h:ℕ}
    (e:Layout (fun _:J=>Bool) (@Alphabet h)) (tag:P→Phase h) (finish:Register→Phase h)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {s:J→List Bool}
    (ht:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank h→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step (@machine h)) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code ht ha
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

theorem maskRun {K:ℕ} (s:State K) (queue:List Bool) (r:Register) (U:ℕ)
    (hU:∀j,LocalOdometer.radix s.1 s.2 j≤U) (hK:0<K):
    ∃n≤K*(2*U+6)+1,Ticks (TM2.step machine) n
      (cfg (some (.mask (CellMask.firstPhase K))) r s [] queue)
      (cfg (some (.emit .read)) none s (CellMask.emit s.1 s.2 []) queue) := by
  obtain ⟨n,hn,h⟩:=CellMask.encoded_emit s.1 s.2 [] r U (fun j=>by have h:=hU j;unfold LocalOdometer.radix at h;omega) hK
  refine ⟨n,hn,?_⟩
  apply liftExact (maskLayout K) Phase.mask (fun _=>.emit .read) CellMask.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | mask=>exact (hj .out rfl).elim
    | _=>rfl

theorem emitRun {K:ℕ} (s:State K) (mask queue:List Bool):
    Ticks (TM2.step machine) (3*mask.length+5)
      (cfg (some (.emit .read)) none s mask queue)
      (cfg (some .marker) none s [] (FieldParse.wire mask++queue)) := by
  have h:=FieldEmit.encoded_field mask queue none
  apply liftExact (emitLayout K) Phase.emit (fun _=>.marker) FieldEmit.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | mask=>exact (hj .word rfl).elim
    | queue=>exact (hj .out rfl).elim
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem markerStep {K:ℕ} (s:State K) (queue:List Bool):
    TM2.step machine (cfg (some .marker) none s [] queue)=
      some (cfg (some (.advance (LocalOdometer.firstPhase K))) none s [] (true::queue)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

theorem advanceRun {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (queue:List Bool):
    ∃t≤K*(U+2)+1,Ticks (TM2.step machine) t
      (cfg (some (.advance (LocalOdometer.firstPhase K))) none (iterate (initialState r) n) [] queue)
      (cfg (some .after) (some (overflow (iterate (initialState r) n))) (iterate (initialState r) (n+1)) [] queue) := by
  obtain ⟨t,ht,h⟩:=LocalOdometer.actual_iterate_step r hr U n hU none
  refine ⟨t,ht,?_⟩
  apply liftExact (odoLayout K) Phase.advance (fun _=>.after) LocalOdometer.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | axis b=>exact (hj b rfl).elim
    | _=>rfl

theorem afterStep {K:ℕ} (b:Bool) (s:State K) (queue:List Bool):
    TM2.step machine (cfg (some .after) (some b) s [] queue)=
      some (cfg (some (if b then .done else .mask (CellMask.firstPhase K))) (some b) s [] queue):=by
  cases b <;> rfl

def maskAt {K:ℕ} (r:Fin K→ℕ) (n:ℕ):List Bool:=
  let s:=iterate (initialState r) n
  CellMask.emit s.1 s.2 []

def pushMask (mask queue:List Bool):List Bool:=true::(FieldParse.wire mask++queue)

def oneClock (K U:ℕ):ℕ:=K*(2*U+6)+1+(3*(K*U)+5)+1+(K*(U+2)+1)+1

theorem encoded_stage {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (hK:0<K) (v:Register) (queue:List Bool):
    ∃ t≤oneClock K U,Ticks (TM2.step machine) t
      (cfg (some (.mask (CellMask.firstPhase K))) v (iterate (initialState r) n) [] queue)
      (cfg (some (if overflow (iterate (initialState r) n) then .done else .mask (CellMask.firstPhase K)))
        (some (overflow (iterate (initialState r) n))) (iterate (initialState r) (n+1)) []
        (pushMask (maskAt r n) queue)) := by
  let s:=iterate (initialState r) n
  have hrad:∀j,LocalOdometer.radix s.1 s.2 j≤U:=by
    intro j
    have h:=LocalOdometer.iterate_radix (initialState r) n j
    rw [LocalOdometer.initial_radix r hr] at h
    exact h.trans_le (hU j)
  obtain ⟨m,hm,h1⟩:=maskRun s queue v U hrad hK
  have h2:=emitRun s (maskAt r n) queue
  have h3:=ticks_one (markerStep s (FieldParse.wire (maskAt r n)++queue))
  obtain ⟨t,ht,h4⟩:=advanceRun r hr U n hU (pushMask (maskAt r n) queue)
  have h5:=ticks_one (afterStep (overflow s) (iterate (initialState r) (n+1)) (pushMask (maskAt r n) queue))
  have hlen:(maskAt r n).length≤K*U:=by
    exact (CellMask.emit_length s.1 s.2 [] U hrad).trans_eq (by simp)
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5⟩
  unfold oneClock
  omega

def collect {K:ℕ} (r:Fin K→ℕ) (n:ℕ) : ℕ→List Bool→List Bool
  | 0,q=>q
  | m+1,q=>collect r (n+1) m (pushMask (maskAt r n) q)

theorem encoded_until_end {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U n:ℕ)
    (hU:∀i,r i≤U) (hK:0<K) (hn:n<capacity (initialState r)) (v:Register) (queue:List Bool):
    let C:=capacity (initialState r)
    ∃t≤(C-n)*oneClock K U,Ticks (TM2.step machine) t
      (cfg (some (.mask (CellMask.firstPhase K))) v (iterate (initialState r) n) [] queue)
      (cfg (some .done) (some true) (iterate (initialState r) C) [] (collect r n (C-n) queue)) := by
  intro C
  obtain ⟨t,ht,hs⟩:=encoded_stage r hr U n hU hK v queue
  have ho:=LocalOdometer.iterate_overflow r n hn
  by_cases he:n+1=C
  · have hcap:C-n=1:=by omega
    simp [ho,show n+1=capacity (initialState r) from he] at hs
    refine ⟨t,?_,?_⟩
    · rw [hcap,one_mul];exact ht
    · rw [hcap,collect,collect,←he]
      simpa [he,C] using hs
  · have hn':n+1<capacity (initialState r):=by change n+1<C;omega
    simp [ho,show n+1≠capacity (initialState r) from he] at hs
    obtain ⟨m,hm,hrun⟩:=encoded_until_end r hr U (n+1) hU hK hn' (some false) (pushMask (maskAt r n) queue)
    have hcap:C-n=(C-(n+1))+1:=by omega
    refine ⟨t+m,?_,?_⟩
    · rw [hcap,Nat.add_mul,one_mul]
      dsimp [C]
      omega
    · rw [hcap,collect]
      exact ticks_join hs hrun
termination_by capacity (initialState r)-n
decreasing_by omega

theorem encoded_all {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U) (hK:0<K):
    let C:=capacity (initialState r)
    ∃n≤C*oneClock K U+1,Ticks (TM2.step machine) n
      (cfg (some (.mask (CellMask.firstPhase K))) none (initialState r) [] [false])
      (cfg none (some true) (iterate (initialState r) C) [] (collect r 0 C [false])) := by
  intro C
  have hC:0<C:=by
    have h:=LocalOdometer.rank_lt_capacity (initialState r)
    rw [LocalOdometer.initial_rank] at h
    exact h
  obtain ⟨n,hn,h1⟩:=encoded_until_end r hr U 0 hU hK hC none [false]
  simp only [Nat.sub_zero] at hn h1
  change n≤C*oneClock K U at hn
  have h2:TM2.step machine (cfg (some .done) (some true) (iterate (initialState r) C) [] (collect r 0 C [false]))=
      some (cfg none (some true) (iterate (initialState r) C) [] (collect r 0 C [false])):=rfl
  exact ⟨n+1,by omega,ticks_join h1 (ticks_one h2)⟩


theorem input_bound {K:ℕ} (r:Fin K→ℕ) (U:ℕ) (hU:∀i,r i≤U):
    Bounded (cfg (some (.mask (CellMask.firstPhase K))) none (initialState r) [] [false]).stk (U+1) := by
  intro k
  cases k with
  | axis b=>cases b with
    | lo i=>simp [cfg,owners,LocalOdometer.owners,initialState]
    | hi i=>simp [cfg,owners,LocalOdometer.owners,initialState];have h:=hU i;omega
  | _=>simp [cfg,owners]

def ordinaryClock (K U C:ℕ):ℕ:=
  let n:=C*oneClock K U+1
  n*(1+3*(2*(U+1+3*n)+3))

theorem encoded_all_one_tape {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U) (hK:0<K):
    let C:=capacity (initialState r)
    ∃ z:CountedTapeShuttle.TapeCfg (@Alphabet K) (Phase K) Register,
      ∃t≤ordinaryClock K U C,
      Turing.TM2to1.TrCfg (cfg none (some true) (iterate (initialState r) C) [] (collect r 0 C [false])) z ∧
      Ticks (TM1.step (Turing.TM2to1.tr machine)) t
        (packedTape (U+1) (cfg (some (.mask (CellMask.firstPhase K))) none (initialState r) [] [false])) z := by
  intro C
  obtain ⟨n,hn,ht⟩:=encoded_all r hr U hU hK
  have hb:=input_bound r U hU
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 3 hb stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  change n≤C*oneClock K U+1 at hn
  exact Nat.mul_le_mul hn (by omega)

theorem collect_fold {K:ℕ} (r:Fin K→ℕ) (n m:ℕ) (tail:List Bool):
    collect r n m tail=((List.range' n m).map (maskAt r)).foldl (fun q b=>pushMask b q) tail := by
  induction m generalizing n tail with
  | zero=>rfl
  | succ m ih=>rw [collect,List.range'_succ,List.map_cons,List.foldl_cons,ih]

theorem pushMask_fold (masks:List (List Bool)) :
    masks.foldl (fun q b=>pushMask b q) [false]=TrialList.queueWire masks.reverse := by
  induction masks using List.reverseRecOn with
  | nil=>rfl
  | append_singleton masks b ih=>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,List.reverse_append]
    rfl

def allMasks {K:ℕ} (r:Fin K→ℕ):List (List Bool):=
  (List.range (capacity (initialState r))).map (maskAt r)

theorem collect_all {K:ℕ} (r:Fin K→ℕ):
    collect r 0 (capacity (initialState r)) [false]=TrialList.queueWire (allMasks r).reverse := by
  rw [collect_fold,←List.range_eq_range',pushMask_fold]
  rfl

end SharpSparseBases.Algorithm.Binary.SingleMaskEnum
