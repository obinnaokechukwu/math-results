module
public import SharpSparseBases.AlgorithmMachineConditionalTM2
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic

/-! Actual binary-to-unary conversion by repeated doubling of physical
tokens, reading most-significant-bit first. Time polynomial in the
numeric output count, as needed for unary capacity records. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BinaryUnaryCount
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | word | count | work deriving DecidableEq, Repr, Fintype
inductive Phase | next | double (bit : Bool) | restore | done deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def get (b : Bank) (s : Stmt) : Stmt := .pop b (fun _ x=>x) s
def put (b : Bank) (s : Stmt) : Stmt := .push b (fun _=>true) s
def machine : Phase→Stmt
  | .next=>get .word (.branch Option.isSome (.goto fun r=>.double (r.getD false)) (go .done))
  | .double bit=>get .count (.branch Option.isSome (put .work (put .work (go (.double bit))))
      (if bit then put .work (go .restore) else go .restore))
  | .restore=>get .work (.branch Option.isSome (put .count (go .restore)) (go .next))
  | .done=>.halt

def owners (word count work : List Bool) : Bank→List Bool | .word=>word | .count=>count | .work=>work
def cfg (p : Phase) (r : Reg) (word count work : List Bool) : Cfg := ⟨some p,r,owners word count work⟩
def foldValue (xs : List Bool) (n : ℕ) : ℕ := xs.foldl (fun m x=>2*m+x.toNat) n

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem readBit (x : Bool) (tail count : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r (x::tail) count [])=some (cfg (.double x) (some x) tail count []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem doubleStep (x y : Bool) (tail count work : List Bool) (r : Reg) :
    TM2.step machine (cfg (.double x) r tail (y::count) work)=
      some (cfg (.double x) (some y) tail count (true::true::work)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem doubleEnd (x : Bool) (tail work : List Bool) (r : Reg) :
    TM2.step machine (cfg (.double x) r tail [] work)=
      some (cfg .restore none tail [] (List.replicate x.toNat true++work)) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem doubleRun (x : Bool) (tail count work : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (count.length+1) (cfg (.double x) r tail count work)
      (cfg .restore none tail [] (List.replicate (2*count.length+x.toNat) true++work)) := by
  induction count generalizing work r with
  | nil=>simp;exact ticks_one (doubleEnd x tail work r)
  | cons y ys ih=>
    have h:=Ticks.cons (doubleStep x y tail ys work r) (ih (true::true::work) (some y))
    have he : List.replicate (2*ys.length+x.toNat) true++true::true::work =
        List.replicate (2*(ys.length+1)+x.toNat) true++work := by
      rw [show 2*(ys.length+1)+x.toNat=2*ys.length+x.toNat+2 by omega,List.replicate_add (2*ys.length+x.toNat) 2 true,List.append_assoc]
      rfl
    rw [he] at h
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

set_option linter.unusedSimpArgs false in
private theorem restoreStep (x : Bool) (tail count work : List Bool) (r : Reg) :
    TM2.step machine (cfg .restore r tail count (x::work))=some (cfg .restore (some x) tail (true::count) work) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreRun (tail count work : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (work.length+1) (cfg .restore r tail count work)
      (cfg .next none tail (List.replicate work.length true++count) []) := by
  induction work generalizing count r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go]
  | cons x xs ih=>
    have h:=Ticks.cons (restoreStep x tail count xs r) (ih (true::count) (some x))
    have he : List.replicate xs.length true++true::count=List.replicate (xs.length+1) true++count := by
      rw [List.replicate_succ',List.append_assoc];rfl
    rw [he] at h
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem one_bit (x : Bool) (tail : List Bool) (n : ℕ) (r : Reg) :
    Ticks (TM2.step machine) (3*n+x.toNat+3)
      (cfg .next r (x::tail) (List.replicate n true) [])
      (cfg .next none tail (List.replicate (2*n+x.toNat) true) []) := by
  have h₁:=ticks_one (readBit x tail (List.replicate n true) r)
  have h₂:=doubleRun x tail (List.replicate n true) [] (some x)
  simp only [List.length_replicate,List.append_nil] at h₂
  have h₃:=restoreRun tail [] (List.replicate (2*n+x.toNat) true) none
  simp only [List.length_replicate,List.append_nil] at h₃
  have ht:=ticks_join (ticks_join h₁ h₂) h₃
  convert ht using 1
  omega

theorem foldValue_ge (xs : List Bool) (n : ℕ) : n≤foldValue xs n := by
  induction xs generalizing n with
  | nil=>exact le_rfl
  | cons x xs ih=>exact (by omega : n≤2*n+x.toNat).trans (ih _)

theorem foldValue_cons (x : Bool) (xs : List Bool) (n : ℕ) :
    foldValue (x::xs) n=foldValue xs (2*n+x.toNat) := rfl

theorem scan_bits (xs : List Bool) (n : ℕ) (r : Reg) :
    ∃ t≤xs.length*(3*foldValue xs n+4)+2,
      Ticks (TM2.step machine) t (cfg .next r xs (List.replicate n true) [])
        ⟨none,none,owners [] (List.replicate (foldValue xs n) true) []⟩ := by
  induction xs generalizing n r with
  | nil=>
    have h : TM2.step machine (cfg .next r [] (List.replicate n true) [])=
      some (cfg .done none [] (List.replicate n true) []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go]
    have h' : TM2.step machine (cfg .done none [] (List.replicate n true) [])=
      some ⟨none,none,owners [] (List.replicate n true) []⟩:=rfl
    exact ⟨2,by simp, .cons h (.cons h' (.nil _))⟩
  | cons x xs ih=>
    obtain ⟨t,ht,hT⟩:=ih (2*n+x.toNat) none
    have hb : x.toNat≤1 := by cases x <;> decide
    have hn:=foldValue_ge (x::xs) n
    refine ⟨3*n+x.toNat+3+t,?_,?_⟩
    · rw [List.length_cons,Nat.add_mul,Nat.one_mul,foldValue_cons] at *
      omega
    · exact ticks_join (one_bit x xs n r) hT

/-- Reading most-significant first by doubling is exactly the existing
little-endian binary word value. -/
theorem foldValue_reverse (xs : List Bool) (n : ℕ) :
    foldValue xs.reverse n=2^xs.length*n+value xs := by
  induction xs generalizing n with
  | nil=>simp [foldValue,value]
  | cons x xs ih=>
    rw [List.reverse_cons,foldValue,List.foldl_append]
    change 2*foldValue xs.reverse n+x.toNat=_
    rw [ih]
    simp [value,pow_succ',Nat.mul_assoc]
    omega

def input (w x : ℕ) : Cfg := cfg .next none (bits w x).reverse [] []
def output (x : ℕ) : Cfg := ⟨none,none,owners [] (List.replicate x true) []⟩

theorem encoded_count (w x : ℕ) (hx : x<2^w) :
    ∃ t≤w*(3*x+4)+2,Ticks (TM2.step machine) t (input w x) (output x) := by
  obtain ⟨n,hn,ht⟩:=scan_bits (bits w x).reverse 0 none
  rw [foldValue_reverse,value_bits hx,List.length_reverse,bits_length] at hn
  simp only [mul_zero,zero_add] at hn
  rw [foldValue_reverse,value_bits hx] at ht
  exact ⟨n,hn,by simpa [input,output] using ht⟩

end SharpSparseBases.Algorithm.Binary.BinaryUnaryCount
