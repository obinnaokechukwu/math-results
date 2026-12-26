module
public import SharpSparseBases.AlgorithmMachineThinPair
import Mathlib.Tactic

/-! Physical ordered thinning scan. A raw request is consumed in order;
the currently retained request is scanned against each newly read cell,
without supplied masks or pair answers. The retained request is kept in
the same reverse-arrival order as greedyPackList. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ThinScan
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler
open ThinPair (Difference mismatch compareClock)

abbrev Cell:=Recount.Cell
abbrev Request:=Recount.Request
def acceptable (a b:Cell):Bool := decide (mismatch .zero a b ≠ .one)
def rawThin : Request → Request → Request
  | [],kept=>kept
  | a::as,kept=>rawThin as (if kept.all (acceptable a) then a::kept else kept)

inductive Bank | pair (k:ThinPair.Bank) | stream | outputRev | output | garbage
deriving DecidableEq, Repr, Fintype
inductive Move | candidate | restoreKept (bad:Bool) | reject | reverseAccept | accept | emit | output
deriving DecidableEq, Repr
inductive Phase
  | request | cell | loadAddr | loadDigit | scan (bad:Bool) | pairReset (bad:Bool)
  | pair (bad:Bool) (q:ThinPair.Phase) | move (m:Move)
  | acceptMarker | discard | done | error
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def src : Move→Bank
  | .candidate | .accept=>.pair .saved
  | .restoreKept _=>.pair .past
  | .reject | .reverseAccept=>.pair .left
  | .emit=>.pair .right
  | .output=>.outputRev

def dst : Move→Bank
  | .candidate=>.pair .left
  | .restoreKept _ | .accept=>.pair .right
  | .reject=>.garbage
  | .reverseAccept=>.pair .saved
  | .emit=>.outputRev
  | .output=>.output

def next : Move→Phase
  | .candidate=>.scan false
  | .restoreKept b=>.move (if b then .reject else .reverseAccept)
  | .reject=>.cell
  | .reverseAccept=>.move .accept
  | .accept=>.acceptMarker
  | .emit=>.request
  | .output=>.discard

theorem src_ne_dst (m:Move):src m≠dst m := by
  cases m with
  | restoreKept b=>cases b <;> decide
  | _=>decide

def pairLayout : Layout ThinPair.Alphabet Alphabet:=
  ⟨⟨Bank.pair,fun _ _ h=>Bank.pair.inj h⟩,fun _=>Equiv.refl Bool⟩

def go (p:Phase):Stmt:=.goto fun _=>p

def machine : Phase→Stmt
  | .request=>.pop .stream (fun _ b=>b) (.branch (·=some true)
      (.push (.pair .right) (fun _=>false) (.push .outputRev (fun _=>true) (go .cell)))
      (.branch (·=some false) (.push .outputRev (fun _=>false) (go (.move .output))) (go .error)))
  | .cell=>.pop .stream (fun _ b=>b) (.goto fun | some true=>.loadAddr | some false=>.move .emit | none=>.error)
  | .loadAddr=>.pop .stream (fun _ b=>b) (.branch Option.isSome
      (.push (.pair .saved) (fun r=>r.getD false)
        (.goto fun r=>if r.getD false then .loadDigit else .move .candidate)) (go .error))
  | .loadDigit=>.pop .stream (fun _ b=>b) (.branch Option.isSome
      (.push (.pair .saved) (fun r=>r.getD false)
        (.goto fun r=>if r.getD false then .loadAddr else .loadDigit)) (go .error))
  | .scan bad=>.pop (.pair .right) (fun _ b=>b) (.branch Option.isSome
      (.push (.pair .past) (fun r=>r.getD false)
        (.goto fun r=>if r.getD false then .pairReset bad else .move (.restoreKept bad))) (go .error))
  | .pairReset bad=>.load (fun _=>none) (go (.pair bad (.prefix .zero)))
  | .pair bad q=>relocate pairLayout (Phase.pair bad) (fun v=>.scan (bad || v.getD false)) (ThinPair.machine q)
  | .move m=>.pop (src m) (fun _ b=>b) (.branch Option.isSome
      (.push (dst m) (fun r=>r.getD false) (go (.move m))) (go (next m)))
  | .acceptMarker=>.push (.pair .right) (fun _=>true) (go .cell)
  | .discard=>.pop .garbage (fun _ b=>b) (.branch Option.isSome (go .discard) (go .done))
  | .done | .error=>.halt

def owners (l r s p raw rev out garbage:List Bool):Bank→List Bool
  | .pair k=>ThinPair.owners l r s p k
  | .stream=>raw | .outputRev=>rev | .output=>out | .garbage=>garbage

def cfg (q:Option Phase) (reg:Register) (l r s p raw rev out garbage:List Bool):Cfg:=
  ⟨q,reg,owners l r s p raw rev out garbage⟩

def clean (q:Option Phase) (reg:Register) (kept raw rev out garbage:List Bool):Cfg:=
  cfg q reg [] kept [] [] raw rev out garbage

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | pair b q=>
    rw [machine,relocate_calls]
    exact (ThinPair.stack_calls q).trans (by decide)
  | move m=>cases m <;> simp [machine,stackCalls,go]
  | scan b | pairReset b=>cases b <;> decide
  | _=>decide

-- The generic move is a genuine pop/push transfer with exact suffix ownership.
def moveCfg (q:Option Phase) (reg:Register) (m:Move) (base:Bank→List Bool) (a b:List Bool):Cfg :=
  ⟨q,reg,Function.update (Function.update base (src m) a) (dst m) b⟩

set_option linter.unusedSimpArgs false in
theorem moveStep (m:Move) (base:Bank→List Bool) (x:Bool) (a b:List Bool) (reg:Register) :
    TM2.step machine (moveCfg (some (.move m)) reg m base (x::a) b)=
      some (moveCfg (some (.move m)) (some x) m base a (x::b)) := by
  have hn:=src_ne_dst m
  simp [TM2.step,TM2.stepAux,machine,moveCfg,go,Function.update,hn,Ne.symm hn]
  funext j
  by_cases h:j=src m
  · subst j; simp [Function.update,hn,Ne.symm hn]
  · by_cases h':j=dst m
    · subst j; simp [Function.update,hn,Ne.symm hn]
    · simp [Function.update,h,h']

set_option linter.unusedSimpArgs false in
theorem moveEnd (m:Move) (base:Bank→List Bool) (b:List Bool) (reg:Register) :
    TM2.step machine (moveCfg (some (.move m)) reg m base [] b)=
      some (moveCfg (some (next m)) none m base [] b) := by
  have hn:=src_ne_dst m
  simp [TM2.step,TM2.stepAux,machine,moveCfg,go,Function.update,hn,Ne.symm hn]

theorem moveRun (m:Move) (base:Bank→List Bool) (a b:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (a.length+1)
      (moveCfg (some (.move m)) reg m base a b)
      (moveCfg (some (next m)) none m base [] (a.reverse++b)) := by
  induction a generalizing b reg with
  | nil=>exact ticks_one (moveEnd m base b reg)
  | cons x a ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (moveStep m base x a b reg) (ih (x::b) (some x))

set_option linter.unusedSimpArgs false in
private theorem loadAddrStep (b:Bool) (l r s p raw rev out garbage:List Bool) (reg:Register) :
    TM2.step machine (cfg (some .loadAddr) reg l r s p (b::raw) rev out garbage)=
      some (cfg (some (if b then .loadDigit else .move .candidate)) (some b) l r (b::s) p raw rev out garbage) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,ThinPair.owners,go,Function.update]
  all_goals funext k;cases k with | pair k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem loadDigitStep (b:Bool) (l r s p raw rev out garbage:List Bool) (reg:Register) :
    TM2.step machine (cfg (some .loadDigit) reg l r s p (b::raw) rev out garbage)=
      some (cfg (some (if b then .loadAddr else .loadDigit)) (some b) l r (b::s) p raw rev out garbage) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,ThinPair.owners,go,Function.update]
  all_goals funext k;cases k with | pair k=>cases k <;> rfl | _=>rfl

theorem loadDigitRun (a:ℕ) (l r s p raw rev out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (a+1)
      (cfg (some .loadDigit) reg l r s p (ThinPair.digits a++raw) rev out garbage)
      (cfg (some .loadAddr) (some true) l r ((ThinPair.digits a).reverse++s) p raw rev out garbage) := by
  induction a generalizing s reg with
  | zero=>simpa [ThinPair.digits] using ticks_one (loadDigitStep true l r s p raw rev out garbage reg)
  | succ a ih=>
    simpa only [ThinPair.digits,List.replicate_succ,List.cons_append,List.append_assoc,List.reverse_cons,List.nil_append,Nat.succ_add] using
      Ticks.cons (loadDigitStep false l r s p (ThinPair.digits a++raw) rev out garbage reg) (ih (false::s) (some false))

theorem loadCell (a:Cell) (l r s p raw rev out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (Recount.cellWire a).length
      (cfg (some .loadAddr) reg l r s p (Recount.cellWire a++raw) rev out garbage)
      (cfg (some (.move .candidate)) (some false) l r ((Recount.cellWire a).reverse++s) p raw rev out garbage) := by
  induction a generalizing s reg with
  | nil=>simpa [Recount.cellWire] using ticks_one (loadAddrStep false l r s p raw rev out garbage reg)
  | cons a as ih=>
    have h1:=Ticks.cons (loadAddrStep true l r s p (ThinPair.digits a++(Recount.cellWire as++raw)) rev out garbage reg)
      (loadDigitRun a l r (true::s) p (Recount.cellWire as++raw) rev out garbage (some true))
    have h2:=ih ((ThinPair.digits a).reverse++true::s) (some true)
    convert ticks_join h1 h2 using 1 <;>
      simp [Recount.cellWire,Recount.addrWire,ThinPair.digits,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega


theorem candidateMove (l r s p raw rev out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (s.length+1)
      (cfg (some (.move .candidate)) reg l r s p raw rev out garbage)
      (cfg (some (.scan false)) none (s.reverse++l) r [] p raw rev out garbage) := by
  have h:=moveRun .candidate (owners l r s p raw rev out garbage) s l reg
  convert h using 1 <;> simp only [moveCfg,cfg,next,src,dst] <;>
    congr 1 <;> funext k <;> cases k with | pair k=>cases k <;> rfl | _=>rfl

theorem restoreKeptMove (bad:Bool) (l r s p raw rev out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (p.length+1)
      (cfg (some (.move (.restoreKept bad))) reg l r s p raw rev out garbage)
      (cfg (some (.move (if bad then .reject else .reverseAccept))) none l (p.reverse++r) s [] raw rev out garbage) := by
  have h:=moveRun (.restoreKept bad) (owners l r s p raw rev out garbage) p r reg
  convert h using 1 <;> simp only [moveCfg,cfg,next,src,dst] <;>
    congr 1 <;> funext k <;> cases k with | pair k=>cases k <;> rfl | _=>rfl

theorem rejectMove (l r s p raw rev out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (l.length+1)
      (cfg (some (.move .reject)) reg l r s p raw rev out garbage)
      (cfg (some (.cell)) none [] r s p raw rev out (l.reverse++garbage)) := by
  have h:=moveRun .reject (owners l r s p raw rev out garbage) l garbage reg
  convert h using 1 <;> simp only [moveCfg,cfg,next,src,dst] <;>
    congr 1 <;> funext k <;> cases k with | pair k=>cases k <;> rfl | _=>rfl

theorem reverseAcceptMove (l r s p raw rev out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (l.length+1)
      (cfg (some (.move .reverseAccept)) reg l r s p raw rev out garbage)
      (cfg (some (.move .accept)) none [] r (l.reverse++s) p raw rev out garbage) := by
  have h:=moveRun .reverseAccept (owners l r s p raw rev out garbage) l s reg
  convert h using 1 <;> simp only [moveCfg,cfg,next,src,dst] <;>
    congr 1 <;> funext k <;> cases k with | pair k=>cases k <;> rfl | _=>rfl

theorem acceptMove (l r s p raw rev out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (s.length+1)
      (cfg (some (.move .accept)) reg l r s p raw rev out garbage)
      (cfg (some (.acceptMarker)) none l (s.reverse++r) [] p raw rev out garbage) := by
  have h:=moveRun .accept (owners l r s p raw rev out garbage) s r reg
  convert h using 1 <;> simp only [moveCfg,cfg,next,src,dst] <;>
    congr 1 <;> funext k <;> cases k with | pair k=>cases k <;> rfl | _=>rfl

theorem emitMove (l r s p raw rev out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (r.length+1)
      (cfg (some (.move .emit)) reg l r s p raw rev out garbage)
      (cfg (some (.request)) none l [] s p raw (r.reverse++rev) out garbage) := by
  have h:=moveRun .emit (owners l r s p raw rev out garbage) r rev reg
  convert h using 1 <;> simp only [moveCfg,cfg,next,src,dst] <;>
    congr 1 <;> funext k <;> cases k with | pair k=>cases k <;> rfl | _=>rfl

theorem outputMove (l r s p raw rev out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (rev.length+1)
      (cfg (some (.move .output)) reg l r s p raw rev out garbage)
      (cfg (some (.discard)) none l r s p raw [] (rev.reverse++out) garbage) := by
  have h:=moveRun .output (owners l r s p raw rev out garbage) rev out reg
  convert h using 1 <;> simp only [moveCfg,cfg,next,src,dst] <;>
    congr 1 <;> funext k <;> cases k with | pair k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem scanStep (bad b:Bool) (l r p raw rev out garbage:List Bool) (reg:Register) :
    TM2.step machine (cfg (some (.scan bad)) reg l (b::r) [] p raw rev out garbage)=
      some (cfg (some (if b then .pairReset bad else .move (.restoreKept bad))) (some b)
        l r [] (b::p) raw rev out garbage) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,ThinPair.owners,go,Function.update]
  all_goals funext k;cases k with | pair k=>cases k <;> rfl | _=>rfl

private theorem pairResetStep (bad:Bool) (l r p raw rev out garbage:List Bool) :
    TM2.step machine (cfg (some (.pairReset bad)) (some true) l r [] p raw rev out garbage)=
      some (cfg (some (.pair bad (.prefix .zero))) none l r [] p raw rev out garbage) := rfl

theorem pairRun (bad:Bool) (a b:Cell) (hlen:a.length=b.length)
    (r p raw rev out garbage:List Bool) :
    Ticks (TM2.step machine) (compareClock a b+(Recount.cellWire a).length+2)
      (cfg (some (.pair bad (.prefix .zero))) none (Recount.cellWire a) (Recount.cellWire b++r) [] p raw rev out garbage)
      (cfg (some (.scan (bad || decide (mismatch .zero a b=.one)))) (some (decide (mismatch .zero a b=.one)))
        (Recount.cellWire a) r [] ((Recount.cellWire b).reverse++p) raw rev out garbage) := by
  have h:=ThinPair.encoded_pair_halt a b hlen r p
  obtain ⟨t,ht,hproject,hframe⟩:=halt_to_next pairLayout (Phase.pair bad) (fun v=>.scan (bad || v.getD false))
    ThinPair.machine machine (fun q=>rfl) h (b:=cfg (some (.pair bad (.prefix .zero))) none
      (Recount.cellWire a) (Recount.cellWire b++r) [] p raw rev out garbage) (by
        refine ⟨rfl,rfl,?_⟩
        funext k
        change List.map id _ = _
        rw [List.map_id]
        cases k <;> rfl)
  have he:t=owners (Recount.cellWire a) r [] ((Recount.cellWire b).reverse++p) raw rev out garbage:=by
    funext k
    cases k with
    | pair j=>
      have hh:=congrFun hproject j
      change List.map id (t (.pair j))=_ at hh
      rw [List.map_id] at hh
      exact hh
    | stream=>exact hframe _ (fun j h=>by cases h)
    | outputRev=>exact hframe _ (fun j h=>by cases h)
    | output=>exact hframe _ (fun j h=>by cases h)
    | garbage=>exact hframe _ (fun j h=>by cases h)
  rw [he] at ht
  exact ht

def scanClock (a:Cell) (kept:Request):ℕ:=
  kept.foldr (fun b n=>compareClock a b+(Recount.cellWire a).length+4+n) 1

theorem scanRun (a:Cell) (kept:Request) (hlen:∀b∈kept,a.length=b.length)
    (bad:Bool) (p raw rev out garbage:List Bool) (reg:Register) :
    ∃ z, Ticks (TM2.step machine) (scanClock a kept)
      (cfg (some (.scan bad)) reg (Recount.cellWire a) (Recount.requestWire kept) [] p raw rev out garbage)
      (cfg (some (.move (.restoreKept (bad || !(kept.all (acceptable a)))))) z
        (Recount.cellWire a) [] [] ((Recount.requestWire kept).reverse++p) raw rev out garbage) := by
  induction kept generalizing bad p reg with
  | nil=>
    refine ⟨some false,?_⟩
    simpa [Recount.requestWire,scanClock] using ticks_one (scanStep bad false (Recount.cellWire a) [] p raw rev out garbage reg)
  | cons b bs ih=>
    have h1:=ticks_one (scanStep bad true (Recount.cellWire a) (Recount.cellWire b++Recount.requestWire bs) p raw rev out garbage reg)
    have h2:=ticks_one (pairResetStep bad (Recount.cellWire a) (Recount.cellWire b++Recount.requestWire bs) (true::p) raw rev out garbage)
    have h3:=pairRun bad a b (hlen b (by simp)) (Recount.requestWire bs) (true::p) raw rev out garbage
    obtain ⟨z,h4⟩:=ih (fun c hc=>hlen c (by simp [hc])) (bad || decide (mismatch .zero a b=.one))
      ((Recount.cellWire b).reverse++true::p) (some (decide (mismatch .zero a b=.one)))
    refine ⟨z,?_⟩
    convert ticks_join (ticks_join (ticks_join h1 h2) h3) h4 using 1 <;>
      simp [scanClock,Recount.requestWire,acceptable,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Bool.or_assoc]; omega

set_option linter.unusedSimpArgs false in
private theorem cellStart (r raw rev out garbage:List Bool) (reg:Register) :
    TM2.step machine (clean (some .cell) reg r (true::raw) rev out garbage)=
      some (cfg (some .loadAddr) (some true) [] r [] [] raw rev out garbage) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,ThinPair.owners,go,Function.update]
  funext k;cases k with | pair k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem cellEnd (r raw rev out garbage:List Bool) (reg:Register) :
    TM2.step machine (clean (some .cell) reg r (false::raw) rev out garbage)=
      some (clean (some (.move .emit)) (some false) r raw rev out garbage) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,ThinPair.owners,go,Function.update]
  funext k;cases k with | pair k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem acceptMarkerStep (r raw rev out garbage:List Bool) (reg:Register) :
    TM2.step machine (clean (some .acceptMarker) reg r raw rev out garbage)=
      some (clean (some .cell) reg (true::r) raw rev out garbage) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,ThinPair.owners,go,Function.update]
  funext k;cases k with | pair k=>cases k <;> rfl | _=>rfl

def keepNext (a:Cell) (kept:Request):Request:=if kept.all (acceptable a) then a::kept else kept

def garbageNext (a:Cell) (kept:Request) (garbage:List Bool):List Bool:=
  if kept.all (acceptable a) then garbage else (Recount.cellWire a).reverse++garbage

def candidateClock (a:Cell) (kept:Request):ℕ:=
  1+(Recount.cellWire a).length+((Recount.cellWire a).length+1)+scanClock a kept+
    ((Recount.requestWire kept).length+1)+2*((Recount.cellWire a).length+1)+1

theorem candidateRun (a:Cell) (kept:Request) (hlen:∀b∈kept,a.length=b.length)
    (raw rev out garbage:List Bool) (reg:Register) :
    ∃ n≤candidateClock a kept,∃ z,Ticks (TM2.step machine) n
      (clean (some .cell) reg (Recount.requestWire kept) (true::(Recount.cellWire a++raw)) rev out garbage)
      (clean (some .cell) z (Recount.requestWire (keepNext a kept)) raw rev out (garbageNext a kept garbage)) := by
  have h1:=ticks_one (cellStart (Recount.requestWire kept) (Recount.cellWire a++raw) rev out garbage reg)
  have h2:=loadCell a [] (Recount.requestWire kept) [] [] raw rev out garbage (some true)
  have h2':Ticks (TM2.step machine) (Recount.cellWire a).length
      (cfg (some .loadAddr) (some true) [] (Recount.requestWire kept) [] [] (Recount.cellWire a++raw) rev out garbage)
      (cfg (some (.move .candidate)) (some false) [] (Recount.requestWire kept) (Recount.cellWire a).reverse [] raw rev out garbage):=by simpa using h2
  have h3:=candidateMove [] (Recount.requestWire kept) (Recount.cellWire a).reverse [] raw rev out garbage (some false)
  have h3':Ticks (TM2.step machine) ((Recount.cellWire a).length+1)
      (cfg (some (.move .candidate)) (some false) [] (Recount.requestWire kept) (Recount.cellWire a).reverse [] raw rev out garbage)
      (cfg (some (.scan false)) none (Recount.cellWire a) (Recount.requestWire kept) [] [] raw rev out garbage):=by simpa using h3
  obtain ⟨z,h4⟩:=scanRun a kept hlen false [] raw rev out garbage none
  simp only [Bool.false_or,List.append_nil] at h4
  have h5:=restoreKeptMove (!(kept.all (acceptable a))) (Recount.cellWire a) [] []
    (Recount.requestWire kept).reverse raw rev out garbage z
  have h5':Ticks (TM2.step machine) ((Recount.requestWire kept).length+1)
      (cfg (some (.move (.restoreKept (!(kept.all (acceptable a)))))) z
        (Recount.cellWire a) [] [] (Recount.requestWire kept).reverse raw rev out garbage)
      (cfg (some (.move (if !(kept.all (acceptable a)) then .reject else .reverseAccept))) none
        (Recount.cellWire a) (Recount.requestWire kept) [] [] raw rev out garbage):=by simpa using h5
  have h:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2') h3') h4) h5'
  cases hk:kept.all (acceptable a) with
  | false=>
    rw [hk] at h
    have h6:=rejectMove (Recount.cellWire a) (Recount.requestWire kept) [] [] raw rev out garbage none
    refine ⟨1+(Recount.cellWire a).length+((Recount.cellWire a).length+1)+scanClock a kept+((Recount.requestWire kept).length+1)+((Recount.cellWire a).length+1),?_,none,?_⟩
    · unfold candidateClock;omega
    · simpa [keepNext,garbageNext,hk,clean] using ticks_join h h6
  | true=>
    rw [hk] at h
    have h6:=reverseAcceptMove (Recount.cellWire a) (Recount.requestWire kept) [] [] raw rev out garbage none
    simp only [List.append_nil] at h6
    have h7:=acceptMove [] (Recount.requestWire kept) (Recount.cellWire a).reverse [] raw rev out garbage none
    simp only [List.reverse_reverse] at h7
    have h8:=ticks_one (acceptMarkerStep (Recount.cellWire a++Recount.requestWire kept) raw rev out garbage none)
    refine ⟨1+(Recount.cellWire a).length+((Recount.cellWire a).length+1)+scanClock a kept+((Recount.requestWire kept).length+1)+((Recount.cellWire a).length+1)+((Recount.cellWire a).reverse.length+1)+1,?_,none,?_⟩
    · unfold candidateClock; simp only [List.length_reverse];omega
    · simpa [keepNext,garbageNext,hk,clean,Recount.requestWire] using
        ticks_join (ticks_join (ticks_join h h6) h7) h8

def requestClock : Request → Request → ℕ
  | [],kept=>1+(Recount.requestWire kept).length+1
  | a::as,kept=>candidateClock a kept+requestClock as (keepNext a kept)

def requestGarbage : Request → Request → List Bool → List Bool
  | [],_,g=>g
  | a::as,kept,g=>requestGarbage as (keepNext a kept) (garbageNext a kept g)

theorem requestRun (h:ℕ) (xs kept:Request)
    (hx:∀a∈xs,a.length=h) (hk:∀a∈kept,a.length=h)
    (raw rev out garbage:List Bool) (reg:Register) :
    ∃ n≤requestClock xs kept,Ticks (TM2.step machine) n
      (clean (some .cell) reg (Recount.requestWire kept) (Recount.requestWire xs++raw) rev out garbage)
      (clean (some .request) none [] raw ((Recount.requestWire (rawThin xs kept)).reverse++rev) out (requestGarbage xs kept garbage)) := by
  induction xs generalizing kept rev garbage reg with
  | nil=>
    have h1:=ticks_one (cellEnd (Recount.requestWire kept) raw rev out garbage reg)
    have h2:=emitMove [] (Recount.requestWire kept) [] [] raw rev out garbage (some false)
    exact ⟨1+((Recount.requestWire kept).length+1),by simp [requestClock,Nat.add_assoc],by simpa [Recount.requestWire,rawThin,requestGarbage,clean] using ticks_join h1 h2⟩
  | cons a as ih=>
    have ha:=hx a (by simp)
    obtain ⟨n,hn,z,h1⟩:=candidateRun a kept (fun b hb=>ha.trans (hk b hb).symm) (Recount.requestWire as++raw) rev out garbage reg
    have hkept:∀ b∈keepNext a kept,b.length=h:=by
      intro b hb
      unfold keepNext at hb
      split at hb
      · rcases List.mem_cons.mp hb with rfl|hb
        · exact ha
        · exact hk b hb
      · exact hk b hb
    obtain ⟨m,hm,h2⟩:=ih (keepNext a kept) (fun b hb=>hx b (by simp [hb])) hkept rev (garbageNext a kept garbage) z
    refine ⟨n+m,by simp only [requestClock];omega,?_⟩
    simpa [requestGarbage,rawThin,keepNext,Recount.requestWire,List.append_assoc] using ticks_join h1 h2


set_option linter.unusedSimpArgs false in
private theorem requestStart (raw rev out garbage:List Bool) (reg:Register) :
    TM2.step machine (clean (some .request) reg [] (true::raw) rev out garbage)=
      some (clean (some .cell) (some true) [false] raw (true::rev) out garbage) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,ThinPair.owners,go,Function.update]
  funext k;cases k with | pair k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem requestEnd (raw rev out garbage:List Bool) (reg:Register) :
    TM2.step machine (clean (some .request) reg [] (false::raw) rev out garbage)=
      some (clean (some (.move .output)) (some false) [] raw (false::rev) out garbage) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,ThinPair.owners,go,Function.update]
  funext k;cases k with | pair k=>cases k <;> rfl | _=>rfl

def allClock (xs:List Request):ℕ:=xs.foldr (fun a n=>1+requestClock a []+n) 1
def allGarbage (xs:List Request) (garbage:List Bool):List Bool:=
  xs.foldl (fun g a=>requestGarbage a [] g) garbage

theorem allRun (h:ℕ) (xs:List Request) (hlen:∀ a∈xs,∀ b∈a,b.length=h)
    (raw rev out garbage:List Bool) (reg:Register) :
    ∃ n≤allClock xs,Ticks (TM2.step machine) n
      (clean (some .request) reg [] (Recount.recountWire xs++raw) rev out garbage)
      (clean (some (.move .output)) (some false) [] raw
        ((Recount.recountWire (xs.map fun a=>rawThin a [])).reverse++rev) out (allGarbage xs garbage)) := by
  induction xs generalizing rev garbage reg with
  | nil=>
    exact ⟨1,by simp [allClock],by simpa [Recount.recountWire,allGarbage] using ticks_one (requestEnd raw rev out garbage reg)⟩
  | cons a as ih=>
    have h1:=ticks_one (requestStart (Recount.requestWire a++(Recount.recountWire as++raw)) rev out garbage reg)
    obtain ⟨n,hn,h2⟩:=requestRun h a [] (hlen a (by simp)) (by simp) (Recount.recountWire as++raw) (true::rev) out garbage (some true)
    obtain ⟨m,hm,h3⟩:=ih (fun b hb=>hlen b (by simp [hb])) ((Recount.requestWire (rawThin a [])).reverse++true::rev) (requestGarbage a [] garbage) none
    refine ⟨1+n+m,by change 1+n+m≤1+requestClock a []+allClock as;omega,?_⟩
    simpa [Recount.recountWire,Recount.requestWire,allGarbage,List.reverse_append,List.reverse_cons,List.append_assoc] using
      ticks_join (ticks_join h1 h2) h3

set_option linter.unusedSimpArgs false in
private theorem discardStep (b:Bool) (out garbage:List Bool) (reg:Register) :
    TM2.step machine (clean (some .discard) reg [] [] [] out (b::garbage))=
      some (clean (some .discard) (some b) [] [] [] out garbage) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,ThinPair.owners,go,Function.update]
  funext k;cases k with | pair k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem discardEnd (out:List Bool) (reg:Register) :
    TM2.step machine (clean (some .discard) reg [] [] [] out [])=
      some (clean (some .done) none [] [] [] out []) := by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,ThinPair.owners,go,Function.update]

theorem discardRun (out garbage:List Bool) (reg:Register) :
    Ticks (TM2.step machine) (garbage.length+1)
      (clean (some .discard) reg [] [] [] out garbage)
      (clean (some .done) none [] [] [] out []) := by
  induction garbage generalizing reg with
  | nil=>exact ticks_one (discardEnd out reg)
  | cons b g ih=>simpa [Nat.add_assoc,Nat.add_comm] using Ticks.cons (discardStep b out g reg) (ih (some b))

def input (xs:List Request):Cfg:=clean (some .request) none [] (Recount.recountWire xs) [] [] []
def outputWire (xs:List Request):List Bool:=Recount.recountWire (xs.map fun a=>rawThin a [])
def clock (xs:List Request):ℕ:=allClock xs+(outputWire xs).length+1+(allGarbage xs []).length+2

theorem encoded_thin (h:ℕ) (xs:List Request) (hlen:∀a∈xs,∀ b∈a,b.length=h) :
    ∃ n≤clock xs,Ticks (TM2.step machine) n (input xs)
      (clean none none [] [] [] (outputWire xs) []) := by
  obtain ⟨n,hn,h1⟩:=allRun h xs hlen [] [] [] [] none
  simp only [List.append_nil] at h1
  have h2:=outputMove [] [] [] [] [] (outputWire xs).reverse [] (allGarbage xs []) (some false)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h2
  have h3:=discardRun (outputWire xs) (allGarbage xs []) none
  have h4:TM2.step machine (clean (some .done) none [] [] [] (outputWire xs) [])=some (clean none none [] [] [] (outputWire xs) []):=rfl
  refine ⟨n+((outputWire xs).length+1)+((allGarbage xs []).length+1)+1,?_ ,?_⟩
  · unfold clock;omega
  · exact ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)

end SharpSparseBases.Algorithm.Binary.ThinScan

