module
public import SharpSparseBases.AlgorithmMachineTrialList
public import SharpSparseBases.AlgorithmMachineRound
import Mathlib.Tactic
/-! Actual dynamic round from generated box masks, rather than precomputed
candidate records. TrialList evaluates the box masks on the physical
current residual, then its emitted raw record owner is aliased as the
Round best-scan input. The current residual is physically consumed by
the selected-mark removal, and the accumulated box is physically unioned. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DynamicRound
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | list (b:TrialList.Bank) | round (b:Round.Bank) | current
deriving DecidableEq, Repr, Fintype
inductive Phase | evaluate (p:TrialList.Phase) | reset | select (p:Round.Phase) | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.evaluate .next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def listLayout:Layout TrialList.Alphabet Alphabet:=
  ⟨⟨Bank.list,fun _ _ h=>Bank.list.inj h⟩,fun _=>Equiv.refl Bool⟩
def recordBank:Bank:=.list (.child (.build .out))
def residualBank:Bank:=.list (.child (.static .residual))
def roundSlot:Round.Bank→Bank
  | .scan .stream=>recordBank
  | .current=>.current
  | .remaining=>residualBank
  | b=>.round b
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
def roundLayout:Layout Round.Alphabet Alphabet:=
  ⟨⟨roundSlot,by
    intro a b h
    cases a <;> cases b <;> first | rfl | (cases h <;> rfl) | (rename_i k l;cases k <;> cases l <;> first | rfl | (cases h <;> rfl)) | (rename_i k; cases k <;> cases h)⟩,fun _=>Equiv.refl Bool⟩

def machine:Phase→Stmt
  | .evaluate p=>relocate listLayout Phase.evaluate (fun _=>.reset) (TrialList.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.select (.scan (.next false)))
  | .select p=>relocate roundLayout Phase.select (fun _=>.done) (Round.machine p)
  | .done=>.halt

theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | evaluate p=>rw [machine,relocate_calls];exact TrialList.stack_calls p
  | reset=>decide
  | select p=>rw [machine,relocate_calls];exact (Round.stack_calls p).trans (by decide)
  | done=>decide

def state (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
def base (current tail queue:List Bool) (static:TrialEvaluate.Field→List Bool):Bank→List Bool
  | .list b=>TrialList.owners [] tail static queue b
  | .current=>current
  | _=>[]
def terminalOwners (w:ℕ) (a:BestScan.Record) (nextBox nextRemaining:List Bool)
    (static:TrialEvaluate.Field→List Bool):Bank→List Bool
  | .list (.child (.static .residual))=>[]
  | .list (.child (.static f))=>static f
  | .round b=>Round.owners (Round.finalScan w a []) [] [] [] [] nextBox nextRemaining b
  | _=>[]

theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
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

theorem evaluateRun (w D:ℕ) (boxes:List (List Bool)) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:∀b∈boxes,TrialList.Valid w D b residual weights requests) :
    let static:=TrialEvaluate.staticWords w D weights requests residual
    ∃ n≤boxes.length*TrialList.oneClock w D weights.length residual weights requests+2,
      Ticks (TM2.step machine) n
        (state (some (.evaluate .next)) none (base current [false] (TrialList.queueWire boxes) static))
        (state (some .reset) (some false)
          (base current (TrialList.finalStream w D boxes residual [false] weights requests) [] static)) := by
  intro static
  obtain ⟨n,hn,ht⟩:=TrialList.encoded_list w D boxes [false] residual weights requests h
  refine ⟨n,hn,?_⟩
  apply liftExact listLayout Phase.evaluate (fun _=>.reset) TrialList.machine (fun _=>rfl) ht
  · refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id _ = _
    rw [List.map_id]
    rfl
  · funext k
    change List.map id _ = _
    rw [List.map_id]
    rfl
  · intro j hj
    cases j with
    | list b=>exact (hj b rfl).elim
    | _=>rfl

theorem resetStep (current tail:List Bool) (static:TrialEvaluate.Field→List Bool) :
    TM2.step machine (state (some .reset) (some false) (base current tail [] static))=
      some (state (some (.select (.scan (.next false)))) none (base current tail [] static)):=rfl

set_option linter.unreachableTactic false in
theorem selectRun (u M:ℕ) (a:BestScan.Record) (bs:List BestScan.Record)
    (current residual box marks:List Bool) (static:TrialEvaluate.Field→List Bool)
    (hr:static .residual=residual)
    (ha:BestScan.Good u M a) (hbs:∀b∈bs,BestScan.Good u M b)
    (hsel:(bs.foldl BestScan.pick a).payload=Round.payload box marks)
    (hb:current.length=box.length) (hm:residual.length=marks.length) :
    ∃ n≤Round.roundClock u M bs.length current.length residual.length,
      Ticks (TM2.step machine) n
        (state (some (.select (.scan (.next false)))) none (base current (BestScan.scanWire u a bs) [] static))
        (state (some .done) none (terminalOwners (2*u+1) (bs.foldl BestScan.pick a)
          (List.zipWith (Bitmap.bitOp .union) current box) (List.zipWith (Bitmap.bitOp .remove) residual marks) static)) := by
  obtain ⟨n,hn,h⟩:=Round.encoded_round u M a bs current residual box marks ha hbs hsel hb hm
  refine ⟨n,hn,?_⟩
  apply liftExact roundLayout Phase.select (fun _=>.done) Round.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | scan b=>cases b with
      | record s f=>cases s <;> cases f <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
      | _=>change List.map id _ = _;rw [List.map_id];rfl
    | remaining=>change List.map id (static .residual)=residual;rw [List.map_id,hr]
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · funext k
    cases k with
    | scan b=>cases b with
      | record s f=>cases s <;> cases f <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
      | _=>change List.map id _ = _;rw [List.map_id];rfl
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj
    cases j with
    | list b=>cases b with
      | child b=>cases b with
        | static f=>cases f <;> first | rfl | exact (hj .remaining rfl).elim
        | build b=>cases b <;> first | rfl | exact (hj (.scan .stream) rfl).elim
        | _=>rfl
      | _=>rfl
    | current=>exact (hj .current rfl).elim
    | round b=>cases b with
      | scan b=>cases b with
        | record s f=>cases s <;> cases f <;> first | rfl | exact (hj (.scan (.record _ _)) rfl).elim
        | _=>rfl
      | nextBox=>exact (hj .nextBox rfl).elim
      | nextRemaining=>exact (hj .nextRemaining rfl).elim
      | _=>rfl

def clock (u M D K C countCandidates countRecords:ℕ)
    (residual:List Bool) (weights:List ℕ) (requests:List Recount.Request):ℕ:=
  countCandidates*TrialList.oneClock (2*u+1) D weights.length residual weights requests+2+1+
    Round.roundClock u M countRecords K C+1

theorem encoded_dynamic_round (u M D:ℕ) (boxes:List (List Bool)) (current residual box marks:List Bool)
    (weights:List ℕ) (requests:List Recount.Request) (a:BestScan.Record) (bs:List BestScan.Record)
    (h:∀b∈boxes,TrialList.Valid (2*u+1) D b residual weights requests)
    (hstream:TrialList.finalStream (2*u+1) D boxes residual [false] weights requests=BestScan.scanWire u a bs)
    (ha:BestScan.Good u M a) (hbs:∀b∈bs,BestScan.Good u M b)
    (hsel:(bs.foldl BestScan.pick a).payload=Round.payload box marks)
    (hb:current.length=box.length) (hm:residual.length=marks.length) :
    let static:=TrialEvaluate.staticWords (2*u+1) D weights requests residual
    ∃ n≤clock u M D current.length residual.length boxes.length bs.length residual weights requests,
      Ticks (TM2.step machine) n
        (state (some (.evaluate .next)) none (base current [false] (TrialList.queueWire boxes) static))
        (state none none (terminalOwners (2*u+1) (bs.foldl BestScan.pick a)
          (List.zipWith (Bitmap.bitOp .union) current box) (List.zipWith (Bitmap.bitOp .remove) residual marks) static)) := by
  intro static
  obtain ⟨n,hn,h1⟩:=evaluateRun (2*u+1) D boxes current residual weights requests h
  rw [hstream] at h1
  have h2:=ticks_one (resetStep current (BestScan.scanWire u a bs) static)
  obtain ⟨m,hm',h3⟩:=selectRun u M a bs current residual box marks static rfl ha hbs hsel hb hm
  let fin:=terminalOwners (2*u+1) (bs.foldl BestScan.pick a)
          (List.zipWith (Bitmap.bitOp .union) current box) (List.zipWith (Bitmap.bitOp .remove) residual marks) static
  have h4:TM2.step machine (state (some .done) none fin)=some (state none none fin):=rfl
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)⟩
  unfold clock
  omega


def inputSize (w K C I W count current:ℕ):ℕ:=TrialList.size w K C I W count 1+current

theorem input_bound (w D:ℕ) (boxes:List (List Bool)) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:∀b∈boxes,b.length=weights.length) :
    Bounded (state (some (.evaluate .next)) none
      (base current [false] (TrialList.queueWire boxes) (TrialEvaluate.staticWords w D weights requests residual))).stk
      (inputSize w weights.length residual.length (Recount.recountWire requests).length (WeightScan.rawWeights w weights).length boxes.length current.length) := by
  have hb:=TrialList.input_bound w D boxes [false] residual weights requests h
  intro k
  cases k with
  | list b=>exact (hb b).trans (Nat.le_add_right ..)
  | current=>simp [state,base,inputSize]
  | round b=>simp [state,base]

def limit (u M K C I W countCandidates countRecords current:ℕ):ℕ:=
  TrialList.limit (2*u+1) K C I W countCandidates+1+
    Round.roundClock u M countRecords current C+1

def ordinaryClock (u M K C I W countCandidates countRecords current:ℕ):ℕ:=
  let n:=limit u M K C I W countCandidates countRecords current
  n*(1+4*(2*(inputSize (2*u+1) K C I W countCandidates current+4*n)+3))

theorem encoded_dynamic_round_one_tape (u M D:ℕ) (boxes:List (List Bool)) (current residual box marks:List Bool)
    (weights:List ℕ) (requests:List Recount.Request) (a:BestScan.Record) (bs:List BestScan.Record)
    (hres:requests.length=residual.length)
    (h:∀b∈boxes,TrialList.Valid (2*u+1) D b residual weights requests)
    (hstream:TrialList.finalStream (2*u+1) D boxes residual [false] weights requests=BestScan.scanWire u a bs)
    (ha:BestScan.Good u M a) (hbs:∀b∈bs,BestScan.Good u M b)
    (hsel:(bs.foldl BestScan.pick a).payload=Round.payload box marks)
    (hb:current.length=box.length) (hm:residual.length=marks.length) :
    let static:=TrialEvaluate.staticWords (2*u+1) D weights requests residual
    let I:=(Recount.recountWire requests).length
    let W:=(WeightScan.rawWeights (2*u+1) weights).length
    ∃ z:TapeCfg Alphabet Phase Register,
      ∃t≤ordinaryClock u M weights.length residual.length I W boxes.length bs.length current.length,
      TrCfg (state none none (terminalOwners (2*u+1) (bs.foldl BestScan.pick a)
        (List.zipWith (Bitmap.bitOp .union) current box) (List.zipWith (Bitmap.bitOp .remove) residual marks) static)) z ∧
      Ticks (TM1.step (tr machine)) t
        (packedTape (inputSize (2*u+1) weights.length residual.length I W boxes.length current.length)
          (state (some (.evaluate .next)) none (base current [false] (TrialList.queueWire boxes) static))) z := by
  intro static I W
  obtain ⟨n,hn,ht⟩:=encoded_dynamic_round u M D boxes current residual box marks weights requests a bs h hstream ha hbs hsel hb hm
  have hbound:=input_bound (2*u+1) D boxes current residual weights requests (fun b hb=>(h b hb).2.1)
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hbound) _ 4 hbound stack_calls
  have hp:TrialList.oneClock (2*u+1) D weights.length residual weights requests≤
    1+4*weights.length+4+TrialEvaluate.limit (2*u+1) weights.length residual.length I W:=by
    unfold TrialList.oneClock
    exact Nat.add_le_add_left (TrialEvaluate.clock_le (2*u+1) D weights.length weights requests residual hres) _
  have hN:n≤limit u M weights.length residual.length I W boxes.length bs.length current.length:=by
    unfold limit TrialList.limit
    unfold clock at hn
    have hM:=Nat.mul_le_mul_left boxes.length hp
    omega
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  dsimp [I,W]
  change n≤limit u M weights.length residual.length (Recount.recountWire requests).length
    (WeightScan.rawWeights (2*u+1) weights).length boxes.length bs.length current.length at hN
  exact Nat.mul_le_mul hN (by omega)

end SharpSparseBases.Algorithm.Binary.DynamicRound
