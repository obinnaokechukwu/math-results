module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
public import SharpSparseBases.AlgorithmMachineCoeffLoad
import Mathlib.Tactic

/-! Binary sparse occurrence encoding and physical one-representative scan.
No unary index or full alphabet row is constructed, even for an enormous
binary alphabet size. The sparse output is a list of representative tuples;
its coordinate-list union is the returned box. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SparseRepresentatives
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

abbrev Cell:=List (List Bool)
abbrev Request:=List Cell

def cellWire (c:Cell):List Bool:=c.flatMap (fun w=>true::CoeffLoad.bitField w)++[false]
def requestWire (r:Request):List Bool:=r.flatMap (fun c=>true::cellWire c)++[false]
def inputWire (rs:List Request):List Bool:=rs.flatMap (fun r=>true::requestWire r)++[false]
def reps (rs:List Request):Request:=rs.filterMap List.head?

inductive Bank | stream | rev | output
deriving DecidableEq,Repr,Fintype
inductive Phase | request | cell (first:Bool) | coord (keep:Bool) | bitMarker (keep:Bool) |
  bit (keep:Bool) | drain | done | error
deriving DecidableEq,Repr,Fintype
instance : Inhabited Phase:=⟨.request⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def go (p:Phase):Stmt:=.goto fun _=>p
def emit (keep:Bool) (next:Stmt):Stmt:=if keep then .push .rev (fun r=>r.getD false) next else next

def machine : Phase→Stmt
  | .request=>.pop .stream (fun _ b=>b) (.branch (·=some true) (go (.cell true))
      (.branch (·=some false) (.push .rev (fun _=>false) (go .drain)) (go .error)))
  | .cell first=>.pop .stream (fun _ b=>b) (.branch (·=some true)
      (emit first (go (.coord first))) (.branch (·=some false) (go .request) (go .error)))
  | .coord keep=>.pop .stream (fun _ b=>b) (.branch Option.isSome
      (emit keep (.goto fun r=>if r.getD false then .bitMarker keep else .cell false)) (go .error))
  | .bitMarker keep=>.pop .stream (fun _ b=>b) (.branch Option.isSome
      (emit keep (.goto fun r=>if r.getD false then .bit keep else .coord keep)) (go .error))
  | .bit keep=>.pop .stream (fun _ b=>b) (.branch Option.isSome
      (emit keep (go (.bitMarker keep))) (go .error))
  | .drain=>.pop .rev (fun _ b=>b) (.branch Option.isSome
      (.push .output (fun r=>r.getD false) (go .drain)) (go .done))
  | .done | .error=>.halt

def owners (raw rev out:List Bool):Bank→List Bool
  | .stream=>raw | .rev=>rev | .output=>out
def cfg (p:Option Phase) (r:Register) (raw rev out:List Bool):Cfg:=
  ⟨p,r,owners raw rev out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | cell b | coord b | bitMarker b | bit b=>cases b <;> decide
  | _=>decide

def saved (keep:Bool) (xs rev:List Bool):List Bool:=if keep then xs.reverse++rev else rev

set_option linter.unusedSimpArgs false in
private theorem bitMarkerStep (keep b:Bool) (raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some (.bitMarker keep)) r (b::raw) rev out)=
      some (cfg (some (if b then .bit keep else .coord keep)) (some b) raw (saved keep [b] rev) out):=by
  cases keep <;> cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,emit,saved,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem bitStep (keep b:Bool) (raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some (.bit keep)) r (b::raw) rev out)=
      some (cfg (some (.bitMarker keep)) (some b) raw (saved keep [b] rev) out):=by
  cases keep <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,emit,saved,Function.update]
  all_goals funext k;cases k <;> rfl

theorem bitFieldRun (keep:Bool) (xs raw rev out:List Bool) (r:Register):
    Ticks (TM2.step machine) (CoeffLoad.bitField xs).length
      (cfg (some (.bitMarker keep)) r (CoeffLoad.bitField xs++raw) rev out)
      (cfg (some (.coord keep)) (some false) raw (saved keep (CoeffLoad.bitField xs) rev) out):=by
  induction xs generalizing rev r with
  | nil=>exact ticks_one (bitMarkerStep keep false raw rev out r)
  | cons b xs ih=>
    have h1:=bitMarkerStep keep true (b::(CoeffLoad.bitField xs++raw)) rev out r
    have h2:=bitStep keep b (CoeffLoad.bitField xs++raw) (saved keep [true] rev) out (some true)
    have h3:=ih (saved keep [b] (saved keep [true] rev)) (some b)
    cases keep <;> simpa [CoeffLoad.bitField,saved,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons h1 (Ticks.cons h2 h3)

set_option linter.unusedSimpArgs false in
private theorem coordStep (keep b:Bool) (raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some (.coord keep)) r (b::raw) rev out)=
      some (cfg (some (if b then .bitMarker keep else .cell false)) (some b) raw (saved keep [b] rev) out):=by
  cases keep <;> cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,emit,saved,Function.update]
  all_goals funext k;cases k <;> rfl

theorem cellRun (keep:Bool) (c:Cell) (raw rev out:List Bool) (r:Register):
    Ticks (TM2.step machine) (cellWire c).length
      (cfg (some (.coord keep)) r (cellWire c++raw) rev out)
      (cfg (some (.cell false)) (some false) raw (saved keep (cellWire c) rev) out):=by
  induction c generalizing rev r with
  | nil=>exact ticks_one (coordStep keep false raw rev out r)
  | cons w ws ih=>
    have h1:=ticks_one (coordStep keep true (CoeffLoad.bitField w++(cellWire ws++raw)) rev out r)
    have h2:=bitFieldRun keep w (cellWire ws++raw) (saved keep [true] rev) out (some true)
    have h3:=ih (saved keep (CoeffLoad.bitField w) (saved keep [true] rev)) (some false)
    cases keep <;> simpa [cellWire,saved,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ticks_join (ticks_join h1 h2) h3

set_option linter.unusedSimpArgs false in
private theorem cellStart (first:Bool) (raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some (.cell first)) r (true::raw) rev out)=
      some (cfg (some (.coord first)) (some true) raw (saved first [true] rev) out):=by
  cases first <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,emit,saved,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem cellEnd (first:Bool) (raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some (.cell first)) r (false::raw) rev out)=
      some (cfg (some .request) (some false) raw rev out):=by
  cases first <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,emit,saved,Function.update]
  all_goals funext k;cases k <;> rfl

def selected (first:Bool) (r:Request):List Bool:=if first then (r.head?.map (fun c=>true::cellWire c)).getD [] else []

theorem requestRun (first:Bool) (rs:Request) (raw rev out:List Bool) (r:Register):
    Ticks (TM2.step machine) (requestWire rs).length
      (cfg (some (.cell first)) r (requestWire rs++raw) rev out)
      (cfg (some .request) (some false) raw ((selected first rs).reverse++rev) out):=by
  induction rs generalizing first rev r with
  | nil=>simpa [selected,requestWire] using ticks_one (cellEnd first raw rev out r)
  | cons c cs ih=>
    have h1:=ticks_one (cellStart first (cellWire c++(requestWire cs++raw)) rev out r)
    have h2:=cellRun first c (requestWire cs++raw) (saved first [true] rev) out (some true)
    have h3:=ih false (saved first (cellWire c) (saved first [true] rev)) (some false)
    cases first <;> simpa [selected,requestWire,saved,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ticks_join (ticks_join h1 h2) h3

set_option linter.unusedSimpArgs false in
private theorem requestStart (raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some .request) r (true::raw) rev out)=
      some (cfg (some (.cell true)) (some true) raw rev out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem requestEnd (raw rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some .request) r (false::raw) rev out)=
      some (cfg (some .drain) (some false) raw (false::rev) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

theorem allRun (rs:List Request) (raw rev out:List Bool) (r:Register):
    Ticks (TM2.step machine) (inputWire rs).length
      (cfg (some .request) r (inputWire rs++raw) rev out)
      (cfg (some .drain) (some false) raw ((requestWire (reps rs)).reverse++rev) out):=by
  induction rs generalizing rev r with
  | nil=>exact ticks_one (requestEnd raw rev out r)
  | cons a as ih=>
    have h1:=ticks_one (requestStart (requestWire a++(inputWire as++raw)) rev out r)
    have h2:=requestRun true a (inputWire as++raw) rev out (some true)
    have h3:=ih ((selected true a).reverse++rev) (some false)
    cases a <;> convert ticks_join (ticks_join h1 h2) h3 using 1 <;>
      simp [inputWire,requestWire,reps,selected,List.filterMap_cons,List.head?,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] ; omega

set_option linter.unusedSimpArgs false in
private theorem drainStep (b:Bool) (rev out:List Bool) (r:Register):
    TM2.step machine (cfg (some .drain) r [] (b::rev) out)=
      some (cfg (some .drain) (some b) [] rev (b::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem drainEnd (out:List Bool) (r:Register):
    TM2.step machine (cfg (some .drain) r [] [] out)=some (cfg (some .done) none [] [] out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem drainRun (rev out:List Bool) (r:Register):
    Ticks (TM2.step machine) (rev.length+2)
      (cfg (some .drain) r [] rev out)
      (cfg none none [] [] (rev.reverse++out)):=by
  induction rev generalizing out r with
  | nil=>exact Ticks.cons (drainEnd out r) (ticks_one rfl)
  | cons b rev ih=>
    simpa [List.reverse_cons,List.append_assoc,show 1+(rev.length+2)=rev.length+3 by omega,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (drainStep b rev out r) (ih (b::out) (some b))

theorem repsWire_length (rs:List Request):(requestWire (reps rs)).length≤(inputWire rs).length:=by
  induction rs with
  | nil=>rfl
  | cons a as ih=>
    cases a with
    | nil=>simp [requestWire,reps,inputWire,List.filterMap_cons,List.head?,List.length_flatMap] at *;omega
    | cons c cs=>simp [requestWire,reps,inputWire,List.head?,List.length_flatMap] at *;omega

def input (rs:List Request):Cfg:=cfg (some .request) none (inputWire rs) [] []
def output (rs:List Request):Cfg:=cfg none none [] [] (requestWire (reps rs))

theorem encoded_reps (rs:List Request):
    ∃ t≤2*(inputWire rs).length+2,Ticks (TM2.step machine) t (input rs) (output rs):=by
  have h1:=allRun rs [] [] [] none
  have h2:=drainRun (requestWire (reps rs)).reverse [] (some false)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h1 h2
  exact ⟨(inputWire rs).length+((requestWire (reps rs)).length+2),by have h:=repsWire_length rs;omega,
    ticks_join h1 h2⟩

theorem input_bound (rs:List Request):Bounded (input rs).stk (inputWire rs).length:=by
  intro k
  cases k <;> simp [input,cfg,owners]

def ordinaryClock (s:ℕ):ℕ:=let n:=2*s+2;n*(1+2*(2*(s+2*n)+3))
theorem encoded_reps_one_tape (rs:List Request):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock (inputWire rs).length,
      TrCfg (output rs) z ∧ Ticks (TM1.step (tr machine)) t (packedTape (inputWire rs).length (input rs)) z:=by
  obtain ⟨n,hn,h⟩:=encoded_reps rs
  have hb:=input_bound rs
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine h (packedTape_related _ _ hb) _ 2 hb stack_calls
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hn (by omega)),hr,hs⟩

end SharpSparseBases.Algorithm.Binary.SparseRepresentatives
