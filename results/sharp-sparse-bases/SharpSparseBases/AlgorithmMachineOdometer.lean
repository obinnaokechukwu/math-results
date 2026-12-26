module
public import SharpSparseBases.AlgorithmMachineProductTape
public import SharpSparseBases.AlgorithmDP

/-! Actual unary mixed-radix odometer, least significant coordinate first.
Each physical digit retains both remaining and used counts, so carry
resets the digit without consulting a separately supplied capacity table. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Odometer
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
abbrev Digit := ℕ×ℕ
def digitWire (d : Digit) : List Bool := true::(List.replicate d.1 true++[false]++List.replicate d.2 true++[false])
def wire (ds : List Digit) : List Bool := ds.flatMap digitWire++[false]
def initialDigits (caps : Degree) : List Digit := caps.reverse.map fun c=>(c,0)
def currentDegree (ds : List Digit) : Degree := (ds.map Prod.snd).reverse

def nextDigits : List Digit→Bool×List Digit
  | []=>(false,[])
  | (r+1,u)::ds=>(true,(r,u+1)::ds)
  | (0,u)::ds=>let z:=nextDigits ds;(z.1,(u,0)::z.2)

inductive Bank | source | work deriving DecidableEq, Repr, Fintype
inductive Phase | next | spare | keepRemaining | keepUsed | resetUsed | restore (ok : Bool) | finish (ok : Bool) | error
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def get (b : Bank) (s : Stmt) : Stmt := .pop b (fun _ x=>x) s
def put (b : Bank) (x : Bool) (s : Stmt) : Stmt := .push b (fun _=>x) s
def putReg (b : Bank) (s : Stmt) : Stmt := .push b (fun r=>r.getD false) s
def branchBit (s t : Stmt) : Stmt := .branch (fun r=>r.getD false) s t
def present (s : Stmt) : Stmt := .branch Option.isSome s (go .error)
def machine : Phase→Stmt
  | .next=>get .source (present (branchBit (put .work true (go .spare)) (put .source false (go (.restore false)))))
  | .spare=>get .source (present (branchBit (go .keepRemaining) (go .resetUsed)))
  | .keepRemaining=>get .source (present (branchBit (put .work true (go .keepRemaining))
      (put .work false (put .work true (go .keepUsed)))))
  | .keepUsed=>get .source (present (branchBit (put .work true (go .keepUsed))
      (put .work false (go (.restore true)))))
  | .resetUsed=>get .source (present (branchBit (put .work true (go .resetUsed))
      (put .work false (put .work false (go .next)))))
  | .restore ok=>get .work (.branch Option.isSome (putReg .source (go (.restore ok))) (go (.finish ok)))
  | .finish ok=>.load (fun _=>some ok) .halt
  | .error=>.halt

def owners (s w : List Bool) : Bank→List Bool | .source=>s | .work=>w
def cfg (p : Phase) (r : Reg) (s w : List Bool) : Cfg := ⟨some p,r,owners s w⟩
def input (ds : List Digit) : Cfg := cfg .next none (wire ds) []
def output (ds : List Digit) : Cfg := ⟨none,some (nextDigits ds).1,owners (wire (nextDigits ds).2) []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem nextTrue (tail work : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r (true::tail) work)=some (cfg .spare (some true) tail (true::work)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,present,branchBit,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem nextFalse (tail work : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r (false::tail) work)=some (cfg (.restore false) (some false) (false::tail) work) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,present,branchBit,Function.update]
set_option linter.unusedSimpArgs false in
private theorem spareStep (x : Bool) (tail work : List Bool) (r : Reg) :
    TM2.step machine (cfg .spare r (x::tail) work)=some (cfg (if x then .keepRemaining else .resetUsed) (some x) tail work) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,present,branchBit,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem copyTrue (p : Phase) (hp : p=.keepRemaining ∨ p=.keepUsed ∨ p=.resetUsed)
    (tail work : List Bool) (r : Reg) :
    TM2.step machine (cfg p r (true::tail) work)=some (cfg p (some true) tail (true::work)) := by
  rcases hp with rfl|rfl|rfl <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,present,branchBit,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem remEnd (tail work : List Bool) (r : Reg) :
    TM2.step machine (cfg .keepRemaining r (false::tail) work)=some (cfg .keepUsed (some false) tail (true::false::work)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,present,branchBit,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem usedEnd (tail work : List Bool) (r : Reg) :
    TM2.step machine (cfg .keepUsed r (false::tail) work)=some (cfg (.restore true) (some false) tail (false::work)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,present,branchBit,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem resetEnd (tail work : List Bool) (r : Reg) :
    TM2.step machine (cfg .resetUsed r (false::tail) work)=some (cfg .next (some false) tail (false::false::work)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,present,branchBit,Function.update]
  funext k;cases k <;> rfl

private theorem copyOnes (p : Phase) (hp : p=.keepRemaining ∨ p=.keepUsed ∨ p=.resetUsed)
    (n : ℕ) (tail work : List Bool) (r : Reg) :
    ∃ r',Ticks (TM2.step machine) n (cfg p r (List.replicate n true++tail) work)
      (cfg p r' tail (List.replicate n true++work)) := by
  induction n generalizing work r with
  | zero=>exact ⟨r,by simpa using Ticks.nil (cfg p r tail work)⟩
  | succ n ih=>
    obtain ⟨r',hr⟩:=ih (true::work) (some true)
    have h:=Ticks.cons (copyTrue p hp (List.replicate n true++tail) work r) hr
    have he : List.replicate n true++true::work=List.replicate (n+1) true++work := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    rw [he] at h
    exact ⟨r',by simpa [List.replicate_succ] using h⟩

set_option linter.unusedSimpArgs false in
private theorem restoreStep (ok x : Bool) (s work : List Bool) (r : Reg) :
    TM2.step machine (cfg (.restore ok) r s (x::work))=some (cfg (.restore ok) (some x) (x::s) work) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,putReg,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreRun (ok : Bool) (s work : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (work.length+2) (cfg (.restore ok) r s work)
      ⟨none,some ok,owners (work.reverse++s) []⟩ := by
  induction work generalizing s r with
  | nil=>
    have h : TM2.step machine (cfg (.restore ok) r s [])=some (cfg (.finish ok) none s []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go]
    have h' : TM2.step machine (cfg (.finish ok) none s [])=some ⟨none,some ok,owners s []⟩ := rfl
    exact .cons h (.cons h' (.nil _))
  | cons x xs ih=>
    have h:=Ticks.cons (restoreStep ok x s xs r) (ih (x::s) (some x))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem wire_cons (d : Digit) (ds : List Digit) : wire (d::ds)=digitWire d++wire ds := by
  simp [wire,List.append_assoc]

theorem digitWire_length (d : Digit) : (digitWire d).length=d.1+d.2+3 := by simp [digitWire];omega

/-- Physical carry step, including wrap to all zeros on final overflow.
The reverse work prefix is restored rather than discarded. -/
theorem step_from (ds : List Digit) (work : List Bool) (r : Reg) :
    ∃ n≤2*(wire ds).length+work.length+3,
      Ticks (TM2.step machine) n (cfg .next r (wire ds) work)
        ⟨none,some (nextDigits ds).1,owners (work.reverse++wire (nextDigits ds).2) []⟩ := by
  induction ds generalizing work r with
  | nil=>
    have h₁:=ticks_one (nextFalse [] work r)
    have h₂:=restoreRun false [false] work (some false)
    refine ⟨1+(work.length+2),by simp [wire];omega,?_⟩
    simpa [wire,nextDigits] using ticks_join h₁ h₂
  | cons d ds ih=>
    obtain ⟨rem,u⟩:=d
    cases rem with
    | zero=>
      let tail:=wire ds
      let a:=List.replicate u true
      have h₁:=ticks_one (nextTrue (false::(a++false::tail)) work r)
      have h₂:=ticks_one (spareStep false (a++false::tail) (true::work) (some true))
      obtain ⟨r',h₃⟩:=copyOnes .resetUsed (by simp) u (false::tail) (true::work) (some false)
      have h₄:=ticks_one (resetEnd tail (a++true::work) r')
      let w':=false::false::(a++true::work)
      have hw : w'.reverse=work.reverse++digitWire (u,0) := by
        simp [w',a,digitWire,List.reverse_cons,List.reverse_append,List.append_assoc]
      obtain ⟨n,hn,h₅⟩:=ih w' (some false)
      have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅
      refine ⟨1+1+u+1+n,?_ ,?_⟩
      · rw [wire_cons,List.length_append,digitWire_length]
        dsimp [w',a] at hn
        simp at hn
        omega
      · rw [hw] at ht
        simpa [wire_cons,digitWire,a,tail,nextDigits,List.append_assoc] using ht
    | succ rem=>
      let tail:=wire ds
      let a:=List.replicate rem true
      let b:=List.replicate u true
      have h₁:=ticks_one (nextTrue (true::(a++false::(b++false::tail))) work r)
      have h₂:=ticks_one (spareStep true (a++false::(b++false::tail)) (true::work) (some true))
      obtain ⟨r',h₃⟩:=copyOnes .keepRemaining (by simp) rem (false::(b++false::tail)) (true::work) (some true)
      have h₄:=ticks_one (remEnd (b++false::tail) (a++true::work) r')
      obtain ⟨r'',h₅⟩:=copyOnes .keepUsed (by simp) u (false::tail) (true::false::(a++true::work)) (some false)
      have h₆:=ticks_one (usedEnd tail (b++true::false::(a++true::work)) r'')
      let w':=false::(b++true::false::(a++true::work))
      have hw : w'.reverse=work.reverse++digitWire (rem,u+1) := by
        simp [w',a,b,digitWire,List.reverse_cons,List.reverse_append,List.append_assoc,List.replicate_succ']
        rw [←List.cons_append,←List.replicate_succ,List.replicate_succ',List.append_assoc]
        rfl
      have h₇:=restoreRun true tail w' (some false)
      have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆) h₇
      refine ⟨1+1+rem+1+u+1+(w'.length+2),?_ ,?_⟩
      · rw [wire_cons,List.length_append,digitWire_length]
        simp [w',a,b]
        omega
      · rw [hw] at ht
        simpa [wire_cons,digitWire,a,b,tail,nextDigits,List.replicate_succ,List.append_assoc] using ht

theorem encoded_step (ds : List Digit) :
    ∃ n≤2*(wire ds).length+3,Ticks (TM2.step machine) n (input ds) (output ds) := by
  obtain ⟨n,hn,ht⟩:=step_from ds [] none
  exact ⟨n,by simpa using hn,by simpa [input,output] using ht⟩

end SharpSparseBases.Algorithm.Binary.Odometer
