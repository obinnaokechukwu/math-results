module
public import SharpSparseBases.AlgorithmMachineCapacityUnary
public import SharpSparseBases.AlgorithmMachineRepresentativeA
import Mathlib.Tactic
/-! Actual computed global A from original physical alphabet sizes and
the retained incidence wire. The unary odometer capacity row is the
same owner as the division numerator; no supplied V or minimum. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GlobalA
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (State initialState iterate capacity)
open SharpSparseBases.Algorithm WeightedGreedy
inductive Bank (K:ℕ) | cap (b:CapacityUnary.Bank K) | calc (b:RepresentativeA.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | cap (p:CapacityUnary.Phase K) | reset | calc (p:RepresentativeA.Phase) | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def capLayout (K:ℕ):Layout (@CapacityUnary.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.cap,fun _ _ h=>Bank.cap.inj h⟩,fun _=>Equiv.refl Bool⟩
def calcSlot {K:ℕ}:RepresentativeA.Bank→Bank K
  | .div .numerator=>.cap .count | b=>.calc b
set_option linter.unusedTactic false in
def calcLayout (K:ℕ):Layout RepresentativeA.Alphabet (@Alphabet K):=
  ⟨⟨calcSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (cases h <;> rfl) | (rename_i x y;cases x <;> cases y <;> first | rfl | cases h)⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ}:Phase K→Stmt K
  | .cap p=>relocate (capLayout K) Phase.cap (fun _=>.reset) (CapacityUnary.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.calc (.min (.next false)))
  | .calc p=>relocate (calcLayout K) Phase.calc (fun _=>.done) (RepresentativeA.machine p)
  | .done=>.halt
def owners {K:ℕ} (s:State K) (V:ℕ) (wire:List Bool) (m A:ℕ):Bank K→List Bool
  | .cap b=>CapacityUnary.owners s (UnaryCeilDiv.tok V) b
  | .calc b=>RepresentativeA.owners wire m 0 A b
def cfg {K:ℕ} (p:Option (Phase K)) (v:Register) (s:State K) (V:ℕ) (wire:List Bool) (m A:ℕ):Cfg K:=
  ⟨p,v,owners s V wire m A⟩
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤3:=by
  cases p with
  | cap p=>rw [machine,relocate_calls];exact CapacityUnary.stack_calls p
  | reset=>simp [machine,stackCalls]
  | «calc» p=>rw [machine,relocate_calls];exact RepresentativeA.stack_calls p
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

theorem capRun {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U)
    (wire:List Bool):
    let C:=capacity (initialState r)
    ∃n≤C*CapacityUnary.stageClock K U+1,Ticks (TM2.step machine) n
      (cfg (some (.cap .push)) none (initialState r) 0 wire 0 0)
      (cfg (some .reset) (some true) (iterate (initialState r) C) C wire 0 0):=by
  intro C
  obtain ⟨n,hn,h⟩:=CapacityUnary.encoded_capacity r hr U hU
  refine ⟨n,hn,?_⟩
  apply liftExact (capLayout K) Phase.cap (fun _=>.reset) CapacityUnary.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | cap b=>exact (hj b rfl).elim
    | «calc» b=>rfl

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

theorem calcRun {K:ℕ} (s:State K) (order:List (Recount.Label R N Z))
    (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hnd:∀c,(input c).Nodup)
    (B V:ℕ) (hB:∀c,(orderedThin input c).card≤B) (hm:0<representativeMin (orderedThin input)):
    let qs:=Recount.sourceRequests order (ThinScan.sourceRetained input)
    let m:=representativeMin (orderedThin input)
    ∃n≤RepresentativeMin.clock qs B+(V+1)*(3*m+5)+2,Ticks (TM2.step machine) n
      (cfg (some (.calc (.min (.next false)))) none s V (Recount.recountWire qs) 0 0)
      (cfg (some .done) none s 0 (Recount.recountWire qs) m (actualA V (orderedThin input))) :=by
  intro qs m
  obtain ⟨n,hn,h⟩:=RepresentativeA.encoded_actualA order input hnd B V hB hm
  refine ⟨n,hn,?_⟩
  apply liftExact (calcLayout K) Phase.calc (fun _=>.done) RepresentativeA.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k with
    | min b=>change List.map id _ = _;rw [List.map_id];rfl
    | div b=>cases b <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k with
    | min b=>change List.map id _ = _;rw [List.map_id];rfl
    | div b=>cases b <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | cap b=>cases b <;> first | rfl | exact (hj (.div .numerator) rfl).elim
    | «calc» b=>cases b with
      | min b=>exact (hj (.min b) rfl).elim
      | div b=>cases b <;> first | rfl | exact (hj (.div .out) rfl).elim

theorem encoded_globalA {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U)
    (order:List (Recount.Label R N Z)) (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hnd:∀c,(input c).Nodup) (B:ℕ) (hB:∀c,(orderedThin input c).card≤B)
    (hm:0<representativeMin (orderedThin input)):
    let V:=(List.ofFn r).prod
    let qs:=Recount.sourceRequests order (ThinScan.sourceRetained input)
    let m:=representativeMin (orderedThin input)
    ∃n≤V*CapacityUnary.stageClock K U+1+1+RepresentativeMin.clock qs B+(V+1)*(3*m+5)+3,
      Ticks (TM2.step machine) n
      (cfg (some (.cap .push)) none (initialState r) 0 (Recount.recountWire qs) 0 0)
      (cfg none none (iterate (initialState r) V) 0 (Recount.recountWire qs) m (actualA V (orderedThin input))) :=by
  intro V qs m
  obtain ⟨n,hn,h1⟩:=capRun r hr U hU (Recount.recountWire qs)
  rw [CapacityUnary.capacity_product r hr] at hn h1
  have h2:TM2.step machine (cfg (some .reset) (some true) (iterate (initialState r) V) V (Recount.recountWire qs) 0 0)=
    some (cfg (some (.calc (.min (.next false)))) none (iterate (initialState r) V) V (Recount.recountWire qs) 0 0):=rfl
  obtain ⟨t,ht,h3⟩:=calcRun (iterate (initialState r) V) order input hnd B V hB hm
  have h4:TM2.step machine (cfg (some .done) none (iterate (initialState r) V) 0 (Recount.recountWire qs) m (actualA V (orderedThin input)))=
    some (cfg none none (iterate (initialState r) V) 0 (Recount.recountWire qs) m (actualA V (orderedThin input))):=rfl
  refine ⟨n+1+t+1,?_,ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) (ticks_one h4)⟩
  change n≤V*CapacityUnary.stageClock K U+1 at hn
  change t≤RepresentativeMin.clock qs B+(V+1)*(3*m+5)+2 at ht
  omega


open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)
open scoped BigOperators
def radices (R:ℕ) (Z:Fin d→Type) [∀i,Fintype (Z i)]:Fin (d+1)→ℕ:=
  Fin.cases R (fun i=>Fintype.card (Z i))

theorem radices_product (R:ℕ) (Z:Fin d→Type) [∀i,Fintype (Z i)]:
    (List.ofFn (radices R Z)).prod=R*∏i,Fintype.card (Z i):=by
  rw [List.prod_ofFn,Fin.prod_univ_succ]
  rfl

def inputSize (U:ℕ) (qs:List Recount.Request):ℕ:=U+1+(Recount.recountWire qs).length

theorem global_input_bound {K:ℕ} (r:Fin K→ℕ) (U:ℕ) (hU:∀i,r i≤U) (qs:List Recount.Request):
    Bounded (cfg (some (.cap .push)) none (initialState r) 0 (Recount.recountWire qs) 0 0).stk (inputSize U qs):=by
  intro k
  cases k with
  | cap b=>cases b with
    | count=>simp [cfg,owners,CapacityUnary.owners,UnaryCeilDiv.tok]
    | axis b=>cases b with
      | lo i=>simp [cfg,owners,CapacityUnary.owners,LocalOdometer.owners,initialState]
      | hi i=>simp [cfg,owners,CapacityUnary.owners,LocalOdometer.owners,initialState,inputSize];have H:=hU i;omega
  | «calc» b=>cases b with
    | min b=>cases b <;> simp [cfg,owners,RepresentativeA.owners,RepresentativeMin.owners,UnaryMin.tokens,inputSize]
    | div b=>cases b <;> simp [cfg,owners,RepresentativeA.owners,UnaryCeilDiv.tok]

def globalClock (K U V B m:ℕ) (qs:List Recount.Request):ℕ:=
  V*CapacityUnary.stageClock K U+1+1+RepresentativeMin.clock qs B+(V+1)*(3*m+5)+3

def ordinaryClock (K U V B m:ℕ) (qs:List Recount.Request):ℕ:=
  let n:=globalClock K U V B m qs
  n*(1+3*(2*(inputSize U qs+3*n)+3))

theorem encoded_globalA_one_tape {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U)
    (order:List (Recount.Label R N Z)) (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hnd:∀c,(input c).Nodup) (B:ℕ) (hB:∀c,(orderedThin input c).card≤B)
    (hm:0<representativeMin (orderedThin input)):
    let V:=(List.ofFn r).prod
    let qs:=Recount.sourceRequests order (ThinScan.sourceRetained input)
    let m:=representativeMin (orderedThin input)
    ∃z:TapeCfg (@Alphabet K) (Phase K) Register,∃t≤ordinaryClock K U V B m qs,
      TrCfg (cfg none none (iterate (initialState r) V) 0 (Recount.recountWire qs) m (actualA V (orderedThin input))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize U qs)
        (cfg (some (.cap .push)) none (initialState r) 0 (Recount.recountWire qs) 0 0)) z:=by
  intro V qs m
  obtain ⟨n,hn,h⟩:=encoded_globalA r hr U hU order input hnd B hB hm
  have hb:=global_input_bound r U hU qs
  obtain ⟨z,t,ht,hrel,hrun⟩:=translate_run machine h (packedTape_related _ _ hb) _ 3 hb stack_calls
  refine ⟨z,t,ht.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  change n≤globalClock K U V B m qs at hn
  exact Nat.mul_le_mul hn (by omega)

theorem capacity_polynomial {K:ℕ} (r:Fin K→ℕ) (U:ℕ) (hU:∀i,r i≤U):
    (List.ofFn r).prod≤U^K:=by
  rw [List.prod_ofFn]
  calc _ ≤ ∏ _i:Fin K,U:=Finset.prod_le_prod (fun i _=>hU i)
       _=U^K:=by simp

end SharpSparseBases.Algorithm.Binary.GlobalA
