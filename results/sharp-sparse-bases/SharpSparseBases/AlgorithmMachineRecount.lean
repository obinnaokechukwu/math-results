module
public import SharpSparseBases.AlgorithmMachineLookupTape
public import SharpSparseBases.AlgorithmMachineStackLinker

/-! Actual nested source recount. A literal incidence is encoded by a
finite list of unary addresses in the concatenated coordinate mask row.
Each cell tests all of its actual addresses, each request tests any cell,
and the true covered-mark mask is physically emitted in request order.
Row accesses are paid sequential lookup-and-restore operations. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Recount
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

abbrev Cell:=List ℕ
abbrev Request:=List Cell

def addrWire (i:ℕ):List Bool:=true::(List.replicate i false++[true])
def cellWire (c:Cell):List Bool:=c.flatMap addrWire++[false]
def requestWire (cells:Request):List Bool:=cells.flatMap (fun c=>true::cellWire c)++[false]
def recountWire (requests:List Request):List Bool:=requests.flatMap (fun c=>true::requestWire c)++[false]

def cellHit (row:List Bool) (c:Cell):Bool:=c.all fun i=>row[i]?.getD false
def requestHit (row:List Bool) (cells:Request):Bool:=cells.any (cellHit row)

inductive Bank | read (b:RowLookup.Bank) | stream | marksRev | marks
deriving DecidableEq, Repr, Fintype

inductive Phase
  | request | cell (seen:Bool) | addr (seen ok:Bool) | skip (seen ok:Bool)
  | reset (seen ok:Bool) | lookup (seen ok:Bool) (p:RowLookup.Phase) | test (seen ok:Bool)
  | drain | done | error
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.request⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def layout : Layout RowLookup.Alphabet Alphabet :=
  ⟨⟨Bank.read,fun _ _ h=>Bank.read.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .request=>.pop .stream (fun _ b=>b) (.goto fun | some true=>.cell false | some false=>.drain | none=>.error)
  | .cell seen=>.pop .stream (fun _ b=>b) (.branch (·=some true) (go (.addr seen true))
      (.branch (·=some false) (.push .marksRev (fun _=>seen) (go .request)) (go .error)))
  | .addr seen ok=>.pop .stream (fun _ b=>b) (.goto fun | some true=>.skip seen ok | some false=>.cell (seen || ok) | none=>.error)
  | .skip seen ok=>.pop .stream (fun _ b=>b) (.branch (·=some false)
      (.push (.read .skip) (fun _=>false) (go (.skip seen ok)))
      (.branch (·=some true) (.push (.read .width) (fun _=>false) (go (.reset seen ok))) (go .error)))
  | .reset seen ok=>.load (fun _=>none) (go (.lookup seen ok .seek))
  | .lookup seen ok p=>relocate layout (Phase.lookup seen ok) (fun _=>.test seen ok) (RowLookup.machine p)
  | .test seen ok=>.pop (.read .out) (fun _ b=>b) (.goto fun | some x=>.addr seen (ok && x) | none=>.error)
  | .drain=>.pop .marksRev (fun _ b=>b) (.branch Option.isSome
      (.push .marks (fun b=>b.getD false) (go .drain)) (go .done))
  | .done|.error=>.halt

def owners (data skip width work rev out stream marksRev marks:List Bool) : ∀ k:Bank,List (Alphabet k)
  | .read k=>RowLookup.owners data skip width work rev out k
  | .stream=>stream | .marksRev=>marksRev | .marks=>marks

def cfg (p:Option Phase) (r:Register) (data skip width work rev out stream marksRev marks:List Bool):Cfg:=
  ⟨p,r,owners data skip width work rev out stream marksRev marks⟩
def clean (p:Option Phase) (r:Register) (row stream marksRev marks:List Bool):Cfg:=
  cfg p r row [] [] [] [] [] stream marksRev marks

theorem stack_calls (p:Phase):stackCalls (machine p)≤4 := by
  cases p with
  | request=>decide
  | cell seen=>cases seen <;> decide
  | addr seen ok=>cases seen <;> cases ok <;> decide
  | skip seen ok=>cases seen <;> cases ok <;> decide
  | reset seen ok=>cases seen <;> cases ok <;> decide
  | lookup seen ok p=>rw [machine,relocate_calls];exact RowLookup.stack_calls p
  | test seen ok=>cases seen <;> cases ok <;> decide
  | drain=>decide
  | done=>decide
  | error=>decide

set_option linter.unusedSimpArgs false in
private theorem startRequest (row stream rev out:List Bool) (r:Register) :
    TM2.step machine (clean (some .request) r row (true::stream) rev out)=
      some (clean (some (.cell false)) (some true) row stream rev out) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem startCell (seen:Bool) (row stream rev out:List Bool) (r:Register) :
    TM2.step machine (clean (some (.cell seen)) r row (true::stream) rev out)=
      some (clean (some (.addr seen true)) (some true) row stream rev out) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,go,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem endCells (seen:Bool) (row stream rev out:List Bool) (r:Register) :
    TM2.step machine (clean (some (.cell seen)) r row (false::stream) rev out)=
      some (clean (some .request) (some false) row stream (seen::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,go,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem startAddr (seen ok:Bool) (row stream rev out:List Bool) (r:Register) :
    TM2.step machine (clean (some (.addr seen ok)) r row (true::stream) rev out)=
      some (clean (some (.skip seen ok)) (some true) row stream rev out) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem endAddr (seen ok:Bool) (row stream rev out:List Bool) (r:Register) :
    TM2.step machine (clean (some (.addr seen ok)) r row (false::stream) rev out)=
      some (clean (some (.cell (seen||ok))) (some false) row stream rev out) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem skipStep (seen ok:Bool) (row sk stream rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.skip seen ok)) r row sk [] [] [] [] (false::stream) rev out)=
      some (cfg (some (.skip seen ok)) (some false) row (false::sk) [] [] [] [] stream rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem skipEnd (seen ok:Bool) (row sk stream rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.skip seen ok)) r row sk [] [] [] [] (true::stream) rev out)=
      some (cfg (some (.reset seen ok)) (some true) row sk [false] [] [] [] stream rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem testStep (seen ok x:Bool) (row stream rev out:List Bool) :
    TM2.step machine (cfg (some (.test seen ok)) none row [] [] [] [] [x] stream rev out)=
      some (clean (some (.addr seen (ok&&x))) (some x) row stream rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,clean,RowLookup.owners,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

theorem skipRun (seen ok:Bool) (n:ℕ) (row sk stream rev out:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) n
      (cfg (some (.skip seen ok)) r row sk [] [] [] [] (List.replicate n false++stream) rev out)
      (cfg (some (.skip seen ok)) z row (List.replicate n false++sk) [] [] [] [] stream rev out) := by
  induction n generalizing sk r with
  | zero=>exact ⟨r,.nil _⟩
  | succ n ih=>
    obtain ⟨z,hz⟩:=ih (false::sk) (some false)
    have h:=Ticks.cons (skipStep seen ok row sk (List.replicate n false++stream) rev out r) hz
    have he:List.replicate n false++false::sk=List.replicate (n+1) false++sk:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [he] at h
    exact ⟨z,by simpa [List.replicate_succ] using h⟩

theorem addressRun (seen ok:Bool) (row stream rev out:List Bool) (i:ℕ) (hi:i<row.length) (r:Register) :
    ∃ z,Ticks (TM2.step machine) (3*i+12)
      (clean (some (.addr seen ok)) r row (addrWire i++stream) rev out)
      (clean (some (.addr seen (ok&&row[i]?.getD false))) z row stream rev out) := by
  let pre:=row.take i
  let x:=row[i]'hi
  let tail:=row.drop (i+1)
  have hpre:pre.length=i:=by simp [pre,Nat.min_eq_left hi.le]
  have hrow:pre++[x]++tail=row:=by
    have hdrop:row.drop i=x::tail:=by
      exact (List.drop_eq_getElem_cons hi)
    rw [List.append_assoc]
    change pre++x::tail=row
    rw [←hdrop]
    exact List.take_append_drop i row
  have h1:=ticks_one (startAddr seen ok row (List.replicate i false++[true]++stream) rev out r)
  obtain ⟨r2,h2⟩:=skipRun seen ok i row [] ([true]++stream) rev out (some true)
  simp only [List.append_nil, List.append_assoc] at h2 h1
  have h3:=ticks_one (skipEnd seen ok row (List.replicate i false) stream rev out r2)

  have hreset:TM2.step machine (cfg (some (.reset seen ok)) (some true) row (List.replicate i false) [false] [] [] [] stream rev out)=
      some (cfg (some (.lookup seen ok .seek)) none row (List.replicate i false) [false] [] [] [] stream rev out):=rfl
  have hlookup:=RowLookup.lookup_run pre [x] tail
  have hrel:Related layout (Phase.lookup seen ok) (fun _=>.test seen ok)
      (RowLookup.cfg (some .seek) none (pre++[x]++tail) (RowLookup.tokens pre.length) (RowLookup.tokens 1) [] [] [])
      (cfg (some (.lookup seen ok .seek)) none row (List.replicate i false) [false] [] [] [] stream rev out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,layout,cfg,owners,RowLookup.cfg,RowLookup.owners,hrow,hpre,RowLookup.tokens] <;> rfl
  obtain ⟨t,ht,hv,hf⟩:=halt_to_next layout (Phase.lookup seen ok) (fun _=>.test seen ok) RowLookup.machine machine (fun _=>rfl) hlookup hrel

  have he:t=(cfg (some (.test seen ok)) none row [] [] [] [] [x] stream rev out).stk := by
    funext k
    cases k with
    | read k=>
      have e:=congrFun hv k
      change t (.read k)=_
      have e' : t (.read k)=RowLookup.owners (pre++[x]++tail) [] [] [] [] [x] k := by
        change List.map id (t (.read k)) = _ at e
        simpa only [List.map_id] using e
      rw [hrow] at e'
      exact e'
    | stream=>exact hf _ (by intro k;cases k <;> decide)
    | marksRev=>exact hf _ (by intro k;cases k <;> decide)
    | marks=>exact hf _ (by intro k;cases k <;> decide)
  rw [he] at ht
  have h4:=ticks_one (testStep seen ok x row stream rev out)
  have H:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one hreset)) ht) h4
  have hx:row[i]?.getD false=x:=by simp [x,List.getElem?_eq_getElem hi]
  rw [hx]
  refine ⟨some x,?_⟩
  have hclock:1+i+1+1+(2*pre.length+3*[x].length+5)+1=3*i+12:=by simp [hpre];omega
  rw [hclock] at H
  simpa [addrWire,List.append_assoc] using H

def cellClock (c:Cell):ℕ:=c.foldr (fun i n=>3*i+12+n) 1
def requestClock (cs:Request):ℕ:=cs.foldr (fun c n=>1+cellClock c+n) 1
def allClock (cs:List Request):ℕ:=cs.foldr (fun c n=>1+requestClock c+n) 0

theorem cellRun (seen ok:Bool) (row stream rev out:List Bool) (c:Cell)
    (h:∀i∈c,i<row.length) (r:Register) :
    ∃ z,Ticks (TM2.step machine) (cellClock c)
       (clean (some (.addr seen ok)) r row (cellWire c++stream) rev out)
       (clean (some (.cell (seen||(ok&&cellHit row c)))) z row stream rev out) := by
  induction c generalizing ok r with
  | nil=>
    refine ⟨some false,?_⟩
    simpa [cellClock,cellWire,cellHit] using ticks_one (endAddr seen ok row stream rev out r)
  | cons i c ih=>
    obtain ⟨z,h1⟩:=addressRun seen ok row (cellWire c++stream) rev out i (h i (by simp)) r
    obtain ⟨z2,h2⟩:=ih (ok&&row[i]?.getD false) (fun j hj=>h j (by simp [hj])) z
    refine ⟨z2,?_⟩
    simpa [cellClock,cellWire,cellHit,List.append_assoc,Bool.and_assoc] using ticks_join h1 h2

theorem requestRun (seen:Bool) (row stream rev out:List Bool) (cs:Request)
    (h:∀c∈cs,∀i∈c,i<row.length) (r:Register) :
    ∃ z,Ticks (TM2.step machine) (requestClock cs)
       (clean (some (.cell seen)) r row (requestWire cs++stream) rev out)
       (clean (some .request) z row stream ((seen||requestHit row cs)::rev) out) := by
  induction cs generalizing seen r with
  | nil=>
    refine ⟨some false,?_⟩
    simpa [requestClock,requestWire,requestHit] using ticks_one (endCells seen row stream rev out r)
  | cons c cs ih=>
    have h1:=ticks_one (startCell seen row (cellWire c++(requestWire cs++stream)) rev out r)
    obtain ⟨z,h2⟩:=cellRun seen true row (requestWire cs++stream) rev out c (h c (by simp)) (some true)
    simp only [Bool.true_and] at h2
    obtain ⟨z2,h3⟩:=ih (seen||cellHit row c) (fun c hc=>h c (by simp [hc])) z
    refine ⟨z2,?_⟩
    simpa [requestClock,requestWire,requestHit,List.append_assoc,Bool.or_assoc,Nat.add_assoc] using ticks_join (ticks_join h1 h2) h3

theorem outerRun (row stream rev out:List Bool) (cs:List Request)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<row.length) (r:Register) :
    ∃ z,Ticks (TM2.step machine) (allClock cs)
       (clean (some .request) r row (recountWire cs++stream) rev out)
       (clean (some .request) z row (false::stream) ((cs.map (requestHit row)).reverse++rev) out) := by
  induction cs generalizing rev r with
  | nil=>exact ⟨r,.nil _⟩
  | cons q cs ih=>
    have h1:=ticks_one (startRequest row (requestWire q++(recountWire cs++stream)) rev out r)
    obtain ⟨z,h2⟩:=requestRun false row (recountWire cs++stream) rev out q (h q (by simp)) (some true)
    simp only [Bool.false_or] at h2
    obtain ⟨z2,h3⟩:=ih (requestHit row q::rev) (fun c hc=>h c (by simp [hc])) z
    refine ⟨z2,?_⟩
    simpa [allClock,recountWire,List.append_assoc,Nat.add_assoc] using ticks_join (ticks_join h1 h2) h3

set_option linter.unusedSimpArgs false in
private theorem startDrain (row rev out:List Bool) (r:Register) :
    TM2.step machine (clean (some .request) r row [false] rev out)=
      some (clean (some .drain) (some false) row [] rev out) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,go,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem drainStep (x:Bool) (row rev out:List Bool) (r:Register) :
    TM2.step machine (clean (some .drain) r row [] (x::rev) out)=
      some (clean (some .drain) (some x) row [] rev (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,go,Function.update]
  funext k;cases k with | read k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem drainEnd (row out:List Bool) (r:Register) :
    TM2.step machine (clean (some .drain) r row [] [] out)=
      some (clean (some .done) none row [] [] out) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,go,Function.update]

theorem drainRun (row rev out:List Bool) (r:Register) :
    ∃z,Ticks (TM2.step machine) rev.length
      (clean (some .drain) r row [] rev out)
      (clean (some .drain) z row [] [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x rev ih=>
    obtain ⟨z,h⟩:=ih (x::out) (some x)
    refine ⟨z,?_⟩
    simpa [List.append_assoc,Nat.add_comm] using Ticks.cons (drainStep x row rev out r) h

def clock (cs:List Request):ℕ:=allClock cs+cs.length+3

theorem encoded_recount (row:List Bool) (cs:List Request)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<row.length) :
    Ticks (TM2.step machine) (clock cs)
      (clean (some .request) none row (recountWire cs) [] [])
      (clean none none row [] [] (cs.map (requestHit row))) := by
  obtain ⟨z,h1⟩:=outerRun row [] [] [] cs h none
  simp only [List.append_nil] at h1
  have h2:=ticks_one (startDrain row (cs.map (requestHit row)).reverse [] z)
  obtain ⟨z2,h3⟩:=drainRun row (cs.map (requestHit row)).reverse [] (some false)
  simp only [List.length_reverse,List.length_map,List.reverse_reverse,List.append_nil] at h3
  have h4:=ticks_one (drainEnd row (cs.map (requestHit row)) z2)
  have h5:TM2.step machine (clean (some .done) none row [] [] (cs.map (requestHit row)))=
      some (clean none none row [] [] (cs.map (requestHit row))) := rfl
  have H:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) (ticks_one h5)
  convert H using 1; simp [clock]; omega


theorem cellClock_le (c:Cell):cellClock c≤6*(cellWire c).length := by
  induction c with
  | nil=>decide
  | cons i c ih=>
    simp [cellClock,cellWire,addrWire,List.length_append,Nat.mul_add] at *
    omega

theorem requestClock_le (cs:Request):requestClock cs≤6*(requestWire cs).length := by
  induction cs with
  | nil=>decide
  | cons c cs ih=>
    have h:=cellClock_le c
    simp [requestClock,requestWire,List.length_append,Nat.mul_add] at *
    omega

theorem allClock_le (cs:List Request):allClock cs≤6*(recountWire cs).length := by
  induction cs with
  | nil=>decide
  | cons c cs ih=>
    have h:=requestClock_le c
    simp [allClock,recountWire,List.length_append,Nat.mul_add] at *
    omega

theorem count_le_wire (cs:List Request):cs.length≤(recountWire cs).length := by
  induction cs with
  | nil=>simp [recountWire]
  | cons c cs ih=>
    simp [recountWire,List.length_append] at *
    omega

theorem clock_le (cs:List Request):clock cs≤7*(recountWire cs).length+3 := by
  unfold clock
  have h1:=allClock_le cs
  have h2:=count_le_wire cs
  omega

def input (row:List Bool) (cs:List Request):Cfg:=clean (some .request) none row (recountWire cs) [] []

def inputSize (row:List Bool) (cs:List Request):ℕ:=row.length+(recountWire cs).length

theorem input_bound (row:List Bool) (cs:List Request):Bounded (input row cs).stk (inputSize row cs) := by
  intro k
  cases k with
  | read k=>cases k <;> simp [input,inputSize,clean,cfg,owners,RowLookup.owners]
  | stream=>simp [input,inputSize,clean,cfg,owners]
  | _=>simp [input,inputSize,clean,cfg,owners]

def ordinaryClock (size:ℕ):ℕ:=
  let n:=7*size+3
  n*(1+4*(2*(size+4*n)+3))

theorem encoded_recount_one_tape (row:List Bool) (cs:List Request)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<row.length) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock (inputSize row cs),
      TrCfg (clean none none row [] [] (cs.map (requestHit row))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize row cs) (input row cs)) z := by
  have hb:=input_bound row cs
  have ht:=encoded_recount row cs h
  obtain ⟨z,t,htime,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 4 hb stack_calls
  refine ⟨z,t,htime.trans ?_,hrel,hrun⟩
  have hc:=clock_le cs
  unfold ordinaryClock inputSize
  exact Nat.mul_le_mul (by omega) (by omega)

end SharpSparseBases.Algorithm.Binary.Recount
