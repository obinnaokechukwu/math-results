module
public import SharpSparseBases.AlgorithmMachineSparseRepresentatives
public import SharpSparseBases.AlgorithmMachineRecount
public import SharpSparseBases.AlgorithmMachineBinaryUnaryCount
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic

/-! Complete literal binary sparse occurrence wire to unary global-rank
incidence wire conversion. Each actual binary coordinate is parsed,
reversed in its physical owner, converted, and emitted as the checked
Recount unary address. Request and cell order are unchanged. The maximum
rank is only a clock bound, never supplied as an answer. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SparseExpand
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

abbrev Cell:=SparseRepresentatives.Cell
abbrev Request:=SparseRepresentatives.Request

def decodeCell (c:Cell):Recount.Cell:=c.map value
def decodeRequests (rs:List Request):List Recount.Request:=rs.map fun r=>r.map decodeCell
inductive Bank | convert (k:BinaryUnaryCount.Bank) | stream | rev | output
deriving DecidableEq,Repr,Fintype
inductive Phase | request | cell | coord | bitMarker | bit | reset |
  convert (q:BinaryUnaryCount.Phase) | emit | drain | done | error
deriving DecidableEq,Repr,Fintype
instance : Inhabited Phase:=⟨.request⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def layout:Layout BinaryUnaryCount.Alphabet Alphabet:=⟨⟨Bank.convert,fun _ _ h=>Bank.convert.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p

def copyMarker (yes no:Phase):Stmt:=.pop .stream (fun _ b=>b) (.branch Option.isSome
  (.push .rev (fun b=>b.getD false) (.goto fun b=>if b.getD false then yes else no)) (go .error))
def machine : Phase→Stmt
  | .request=>copyMarker .cell .drain
  | .cell=>copyMarker .coord .request
  | .coord=>copyMarker .bitMarker .cell
  | .bitMarker=>.pop .stream (fun _ b=>b) (.goto fun | some true=>.bit | some false=>.reset | none=>.error)
  | .bit=>.pop .stream (fun _ b=>b) (.branch Option.isSome
      (.push (.convert .word) (fun b=>b.getD false) (go .bitMarker)) (go .error))
  | .reset=>.load (fun _=>none) (go (.convert .next))
  | .convert q=>relocate layout Phase.convert (fun _=>.emit) (BinaryUnaryCount.machine q)
  | .emit=>.pop (.convert .count) (fun _ b=>b) (.branch Option.isSome
      (.push .rev (fun _=>false) (go .emit)) (.push .rev (fun _=>true) (go .coord)))
  | .drain=>.pop .rev (fun _ b=>b) (.branch Option.isSome
      (.push .output (fun b=>b.getD false) (go .drain)) (go .done))
  | .done | .error=>.halt

def owners (word count raw rev out:List Bool):Bank→List Bool
  | .convert k=>BinaryUnaryCount.owners word count [] k
  | .stream=>raw | .rev=>rev | .output=>out
def cfg (p:Option Phase) (reg:Register) (word count raw rev out:List Bool):Cfg :=
  ⟨p,reg,owners word count raw rev out⟩
def clean (p:Option Phase) (reg:Register) (raw rev out:List Bool):Cfg:=cfg p reg [] [] raw rev out
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | convert q=>rw [machine,relocate_calls];exact BinaryUnaryCount.stack_calls q
  | _=>decide

set_option linter.unusedSimpArgs false in
private theorem bitMarkerStep (b:Bool) (word raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some .bitMarker) r word [] (b::raw) rev out)=
      some (cfg (some (if b then .bit else .reset)) (some b) word [] raw rev out):=by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,BinaryUnaryCount.owners,go,Function.update]
  all_goals funext k;cases k with | convert k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem bitStep (b:Bool) (word raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some .bit) r word [] (b::raw) rev out)=
      some (cfg (some .bitMarker) (some b) (b::word) [] raw rev out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,BinaryUnaryCount.owners,go,Function.update]
  funext k;cases k with | convert k=>cases k <;> rfl | _=>rfl

theorem bitRun (w word raw rev out:List Bool) (r:Register):
    Ticks (TM2.step machine) (CoeffLoad.bitField w).length
      (cfg (some .bitMarker) r word [] (CoeffLoad.bitField w++raw) rev out)
      (cfg (some .reset) (some false) (w.reverse++word) [] raw rev out):=by
  induction w generalizing word r with
  | nil=>exact ticks_one (bitMarkerStep false word raw rev out r)
  | cons b w ih=>
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (bitMarkerStep true word (b::(CoeffLoad.bitField w++raw)) rev out r)
        (Ticks.cons (bitStep b word (CoeffLoad.bitField w++raw) rev out (some true)) (ih (b::word) (some b)))

private theorem resetStep (word raw rev out:List Bool):
    TM2.step machine (cfg (some .reset) (some false) word [] raw rev out)=
      some (cfg (some (.convert .next)) none word [] raw rev out):=rfl

theorem countRun (w raw rev out:List Bool):
    ∃ n≤w.length*(3*value w+4)+2,
      Ticks (TM2.step machine) n
        (cfg (some (.convert .next)) none w.reverse [] raw rev out)
        (cfg (some .emit) none [] (List.replicate (value w) true) raw rev out):=by
  have hv:=value_lt w
  have he:bits w.length (value w)=w:=by
    apply ConditionalMachine.value_word_inj
    · simp [bits_length]
    · exact value_bits hv
  obtain ⟨n,hn,h⟩:=BinaryUnaryCount.encoded_count w.length (value w) hv
  refine ⟨n,hn,?_⟩
  have h':Ticks (TM2.step BinaryUnaryCount.machine) n (BinaryUnaryCount.cfg .next none w.reverse [] []) (BinaryUnaryCount.output (value w)):=by
    simpa [BinaryUnaryCount.input,he] using h
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next layout Phase.convert (fun _=>.emit) BinaryUnaryCount.machine machine (fun _=>rfl)
    h' (b:=cfg (some (.convert .next)) none w.reverse [] raw rev out) (by
      refine ⟨rfl,rfl,?_⟩
      funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> rfl)
  have heq:t=owners [] (List.replicate (value w) true) raw rev out:=by
    funext k
    cases k with
    | convert j=>have hh:=congrFun hp j;change List.map id (t (.convert j))=_ at hh;rw [List.map_id] at hh;exact hh
    | stream=>exact hf _ (fun j h=>by cases h)
    | rev=>exact hf _ (fun j h=>by cases h)
    | output=>exact hf _ (fun j h=>by cases h)
  rw [heq] at ht
  exact ht

set_option linter.unusedSimpArgs false in
private theorem emitStep (b:Bool) (c raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some .emit) r [] (b::c) raw rev out)=
      some (cfg (some .emit) (some b) [] c raw (false::rev) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,BinaryUnaryCount.owners,go,Function.update]
  funext k;cases k with | convert k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem emitEnd (raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some .emit) r [] [] raw rev out)=
      some (clean (some .coord) none raw (true::rev) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,clean,owners,BinaryUnaryCount.owners,go,Function.update]
  funext k;cases k with | convert k=>cases k <;> rfl | _=>rfl

theorem emitRun (c raw rev out:List Bool) (r:Register):
    Ticks (TM2.step machine) (c.length+1)
      (cfg (some .emit) r [] c raw rev out)
      (clean (some .coord) none raw (true::(List.replicate c.length false++rev)) out):=by
  induction c generalizing rev r with
  | nil=>exact ticks_one (emitEnd raw rev out r)
  | cons b c ih=>
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (emitStep b c raw rev out r) (ih (false::rev) (some b))

set_option linter.unusedSimpArgs false in
private theorem coordStep (b:Bool) (raw rev out:List Bool) (r:Register):
    TM2.step machine (clean (some .coord) r (b::raw) rev out)=
      some (clean (some (if b then .bitMarker else .cell)) (some b) raw (b::rev) out):=by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,clean,owners,BinaryUnaryCount.owners,go,copyMarker,Function.update]
  all_goals funext k;cases k with | convert k=>cases k <;> rfl | _=>rfl

def addrClock (w:List Bool):ℕ:=1+(CoeffLoad.bitField w).length+1+(w.length*(3*value w+4)+2)+value w+1

theorem addrRun (w raw rev out:List Bool) (r:Register):
    ∃ t≤addrClock w,Ticks (TM2.step machine) t
      (clean (some .coord) r (true::(CoeffLoad.bitField w++raw)) rev out)
      (clean (some .coord) none raw ((Recount.addrWire (value w)).reverse++rev) out):=by
  have h1:=ticks_one (coordStep true (CoeffLoad.bitField w++raw) rev out r)
  have h2:=bitRun w [] raw (true::rev) out (some true)
  simp only [List.append_nil] at h2
  have h3:=ticks_one (resetStep w.reverse raw (true::rev) out)
  obtain ⟨n,hn,h4⟩:=countRun w raw (true::rev) out
  have h5:=emitRun (List.replicate (value w) true) raw (true::rev) out none
  simp only [List.length_replicate] at h5
  refine ⟨1+(CoeffLoad.bitField w).length+1+n+(value w+1),by unfold addrClock;omega,?_⟩
  simpa [clean,Recount.addrWire,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,Nat.add_assoc] using
    ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5

def cellClock (c:Cell):ℕ:=(c.map addrClock).sum+1
theorem cellRun (c:Cell) (raw rev out:List Bool) (r:Register):
    ∃ t≤cellClock c,Ticks (TM2.step machine) t
      (clean (some .coord) r (SparseRepresentatives.cellWire c++raw) rev out)
      (clean (some .cell) (some false) raw ((Recount.cellWire (decodeCell c)).reverse++rev) out):=by
  induction c generalizing rev r with
  | nil=>exact ⟨1,by simp [cellClock],ticks_one (coordStep false raw rev out r)⟩
  | cons w ws ih=>
    obtain ⟨n,hn,h1⟩:=addrRun w (SparseRepresentatives.cellWire ws++raw) rev out r
    obtain ⟨m,hm,h2⟩:=ih ((Recount.addrWire (value w)).reverse++rev) none
    refine ⟨n+m,by simp only [cellClock,List.map_cons,List.sum_cons] at *;omega,?_⟩
    simpa [SparseRepresentatives.cellWire,decodeCell,Recount.cellWire,List.reverse_append,List.append_assoc] using ticks_join h1 h2

set_option linter.unusedSimpArgs false in
private theorem cellStep (b:Bool) (raw rev out:List Bool) (r:Register):
    TM2.step machine (clean (some .cell) r (b::raw) rev out)=
      some (clean (some (if b then .coord else .request)) (some b) raw (b::rev) out):=by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,clean,owners,BinaryUnaryCount.owners,go,copyMarker,Function.update]
  all_goals funext k;cases k with | convert k=>cases k <;> rfl | _=>rfl

def requestClock (cs:Request):ℕ:=(cs.map fun c=>1+cellClock c).sum+1

theorem requestRun (cs:Request) (raw rev out:List Bool) (r:Register):
    ∃ t≤requestClock cs,Ticks (TM2.step machine) t
      (clean (some .cell) r (SparseRepresentatives.requestWire cs++raw) rev out)
      (clean (some .request) (some false) raw ((Recount.requestWire (cs.map decodeCell)).reverse++rev) out):=by
  induction cs generalizing rev r with
  | nil=>exact ⟨1,by simp [requestClock],ticks_one (cellStep false raw rev out r)⟩
  | cons c cs ih=>
    have h1:=ticks_one (cellStep true (SparseRepresentatives.cellWire c++(SparseRepresentatives.requestWire cs++raw)) rev out r)
    obtain ⟨n,hn,h2⟩:=cellRun c (SparseRepresentatives.requestWire cs++raw) (true::rev) out (some true)
    obtain ⟨m,hm,h3⟩:=ih ((Recount.cellWire (decodeCell c)).reverse++true::rev) (some false)
    refine ⟨1+n+m,by simp only [requestClock,List.map_cons,List.sum_cons] at *;omega,?_⟩
    simpa [SparseRepresentatives.requestWire,Recount.requestWire,List.reverse_append,List.reverse_cons,List.append_assoc] using ticks_join (ticks_join h1 h2) h3

set_option linter.unusedSimpArgs false in
private theorem requestStep (b:Bool) (raw rev out:List Bool) (r:Register):
    TM2.step machine (clean (some .request) r (b::raw) rev out)=
      some (clean (some (if b then .cell else .drain)) (some b) raw (b::rev) out):=by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,clean,owners,BinaryUnaryCount.owners,go,copyMarker,Function.update]
  all_goals funext k;cases k with | convert k=>cases k <;> rfl | _=>rfl

def allClock (rs:List Request):ℕ:=(rs.map fun r=>1+requestClock r).sum+1

theorem allRun (rs:List Request) (raw rev out:List Bool) (r:Register):
    ∃ t≤allClock rs,Ticks (TM2.step machine) t
      (clean (some .request) r (SparseRepresentatives.inputWire rs++raw) rev out)
      (clean (some .drain) (some false) raw ((Recount.recountWire (decodeRequests rs)).reverse++rev) out):=by
  induction rs generalizing rev r with
  | nil=>exact ⟨1,by simp [allClock],ticks_one (requestStep false raw rev out r)⟩
  | cons cs rs ih=>
    have h1:=ticks_one (requestStep true (SparseRepresentatives.requestWire cs++(SparseRepresentatives.inputWire rs++raw)) rev out r)
    obtain ⟨n,hn,h2⟩:=requestRun cs (SparseRepresentatives.inputWire rs++raw) (true::rev) out (some true)
    obtain ⟨m,hm,h3⟩:=ih ((Recount.requestWire (cs.map decodeCell)).reverse++true::rev) (some false)
    refine ⟨1+n+m,by simp only [allClock,List.map_cons,List.sum_cons] at *;omega,?_⟩
    simpa [SparseRepresentatives.inputWire,Recount.recountWire,decodeRequests,List.reverse_append,List.reverse_cons,List.append_assoc] using ticks_join (ticks_join h1 h2) h3

set_option linter.unusedSimpArgs false in
private theorem drainStep (b:Bool) (rev out:List Bool) (r:Register):
    TM2.step machine (clean (some .drain) r [] (b::rev) out)=
      some (clean (some .drain) (some b) [] rev (b::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,clean,owners,BinaryUnaryCount.owners,go,Function.update]
  funext k;cases k with | convert k=>cases k <;> rfl | _=>rfl
set_option linter.unusedSimpArgs false in
private theorem drainEnd (out:List Bool) (r:Register):
    TM2.step machine (clean (some .drain) r [] [] out)=some (clean (some .done) none [] [] out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,clean,owners,BinaryUnaryCount.owners,go,Function.update]

theorem drainRun (rev out:List Bool) (r:Register):
    Ticks (TM2.step machine) (rev.length+2)
      (clean (some .drain) r [] rev out)
      (clean none none [] [] (rev.reverse++out)):=by
  induction rev generalizing out r with
  | nil=>exact Ticks.cons (drainEnd out r) (ticks_one rfl)
  | cons b rev ih=>
    simpa [List.reverse_cons,List.append_assoc,show 1+(rev.length+2)=rev.length+3 by omega,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (drainStep b rev out r) (ih (b::out) (some b))

def input (rs:List Request):Cfg:=clean (some .request) none (SparseRepresentatives.inputWire rs) [] []
def output (rs:List Request):Cfg:=clean none none [] [] (Recount.recountWire (decodeRequests rs))
def clock (rs:List Request):ℕ:=allClock rs+(Recount.recountWire (decodeRequests rs)).length+2
theorem encoded_expand (rs:List Request):
    ∃ t≤clock rs,Ticks (TM2.step machine) t (input rs) (output rs):=by
  obtain ⟨n,hn,h1⟩:=allRun rs [] [] [] none
  have h2:=drainRun (Recount.recountWire (decodeRequests rs)).reverse [] (some false)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h1 h2
  exact ⟨n+((Recount.recountWire (decodeRequests rs)).length+2),by unfold clock;omega,ticks_join h1 h2⟩

end SharpSparseBases.Algorithm.Binary.SparseExpand
