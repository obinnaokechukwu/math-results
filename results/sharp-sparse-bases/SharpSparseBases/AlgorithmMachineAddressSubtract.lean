module
public import SharpSparseBases.AlgorithmMachineAddressSpec

/-! Actual componentwise borrow on marked interleaved exponent words.
The private consumed input contains two operands per physical bit. Each
bit is read and passed to the same checked ripple-borrow cell. On a
rejected coordinate the final flag is false; no lookup is then needed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressSubtract
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | input | rev | out deriving DecidableEq, Repr, Fintype
inductive Phase
  | next (ok : Bool) | bit (ok borrow : Bool) | left (ok borrow : Bool)
  | right (ok borrow lhs : Bool) | emit (ok : Bool) | done (ok : Bool) | error
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def pop (k : Bank) (p : Stmt) : Stmt := .pop k (fun _ x=>x) p
def machine : Phase → Stmt
  | .next ok => pop .input (.goto fun
      | some true => .bit ok false | some false => .emit ok | none => .error)
  | .bit ok b => pop .input (.goto fun
      | some true => .left ok b | some false => .next (ok && !b) | none => .error)
  | .left ok b => pop .input (.goto fun
      | some x => .right ok b x | none => .error)
  | .right ok b x => pop .input (.branch Option.isSome
      (.push .rev (fun r=>(cell x (r.getD false) b).1)
        (.goto fun r=>.bit ok (cell x (r.getD false) b).2)) (go .error))
  | .emit ok => pop .rev (.branch Option.isSome
      (.push .out (fun r=>r.getD false) (go (.emit ok))) (go (.done ok)))
  | .done ok => .load (fun _=>some ok) .halt
  | .error => .load (fun _=>some false) .halt

def owners (s rev out : List Bool) : Bank → List Bool
  | .input => s | .rev => rev | .out => out

def cfg (p : Phase) (r : Reg) (s rev out : List Bool) : Cfg :=
  ⟨some p,r,owners s rev out⟩

def pairBits : List Bool → List Bool → List Bool
  | x::xs,y::ys=>true::x::y::pairBits xs ys
  | _,_=>[false]

def degreePairs (b : ℕ) : Degree → Degree → List Bool
  | q::qs,x::xs=>true::(pairBits (bits b q) (bits b x) ++ degreePairs b qs xs)
  | _,_=>[false]

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem bitStep (ok b x y : Bool) (s rev out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 3
      (cfg (.bit ok b) r (true::x::y::s) rev out)
      (cfg (.bit ok (cell x y b).2) (some y) s ((cell x y b).1::rev) out) := by
  refine .cons (b:=cfg (.left ok b) (some true) (x::y::s) rev out) ?_
    (.cons (b:=cfg (.right ok b x) (some x) (y::s) rev out) ?_ (.cons ?_ (.nil _)))
  all_goals
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go,Function.update]
    funext k;cases k <;> rfl

theorem bit_run (ok b : Bool) (xs ys tail rev out : List Bool) (r : Reg)
    (h : xs.length=ys.length) :
    Ticks (TM2.step machine) (3*xs.length+1)
      (cfg (.bit ok b) r (pairBits xs ys++tail) rev out)
      (cfg (.next (ok && !(subtract xs ys b).2)) (some false) tail
        ((subtract xs ys b).1.reverse++rev) out) := by
  induction xs generalizing ys b r rev with
  | nil =>
    cases ys with
    | nil =>
      change Ticks (TM2.step machine) 1 _ _
      apply ticks_one
      simp [pairBits,subtract,machine,cfg,owners,pop,TM2.step,TM2.stepAux]
      funext k;cases k <;> rfl
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hh : xs.length=ys.length := by simpa using h
      have H:=ih (cell x y b).2 ys ((cell x y b).1::rev) (some y) hh
      have ht:=ticks_join (bitStep ok b x y (pairBits xs ys++tail) rev out r) H
      simpa [pairBits,subtract,List.reverse_cons,List.append_assoc,Nat.mul_succ,
        show 3+(3*xs.length+1)=3*(xs.length+1)+1 by omega] using ht

theorem pairBits_length (xs ys : List Bool) (h : xs.length=ys.length) :
    (pairBits xs ys).length=3*xs.length+1 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pairBits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp only [List.length_cons,Nat.succ.injEq] at h; simp [pairBits,ih _ h]; omega


def rawDiff (b : ℕ) : Degree → Degree → List Bool × Bool
  | q::qs,x::xs =>
    let a:=subtract (bits b q) (bits b x) false
    let t:=rawDiff b qs xs
    (a.1++t.1,!a.2 && t.2)
  | [],[] => ([],true)
  | _,_ => ([],false)

theorem word_diff (b q x : ℕ) (hq : q<2^b) (hx : x<2^b) :
    let a:=subtract (bits b q) (bits b x) false
    (!a.2)=decide (x≤q) ∧ (x≤q → a.1=bits b (q-x)) := by
  intro a
  have hl : (bits b q).length=(bits b x).length:=by simp [bits_length]
  have hs:=subtract_spec (bits b q) (bits b x) hl false
  have hp:=subtract_length (bits b q) (bits b x) hl false
  have hv:=value_lt (subtract (bits b q) (bits b x) false).1
  simp [bits_length,value_bits hq,value_bits hx] at hs
  rw [hp,bits_length] at hv
  change q+2^b*a.2.toNat=x+value a.1 at hs
  change value a.1<2^b at hv
  have hb : a.2=false ↔ x≤q := by
    cases ht:a.2 <;> simp [ht] at hs ⊢ <;> omega
  constructor
  · cases ht:a.2 <;> simp_all
  · intro hh
    have hz:=hb.mpr hh
    have hn : q-x<2^b:=by omega
    apply ConditionalMachine.value_word_inj
    · simp [a,hp,bits_length]
    · rw [value_bits hn]
      simp [hz] at hs
      omega

theorem rawDiff_source (b : ℕ) (q x : Degree) (hl : q.length=x.length)
    (hq : ∀ t∈q,t<2^b) (hx : ∀ t∈x,t<2^b) :
    (rawDiff b q x).2=(subtractDegree q x).isSome ∧
      ∀ z, subtractDegree q x=some z →
        (rawDiff b q x).1=AddressScan.encodeDegree b z := by
  induction q generalizing x with
  | nil =>
    cases x with
    | nil => simp [rawDiff,subtractDegree,AddressScan.encodeDegree]
    | cons => simp at hl
  | cons a qs ih =>
    cases x with
    | nil => simp at hl
    | cons c xs =>
      have hw:=word_diff b a c (hq a (by simp)) (hx c (by simp))
      have ht:=ih xs (by simpa using hl) (fun u hu=>hq u (by simp [hu])) (fun u hu=>hx u (by simp [hu]))
      simp only [rawDiff,subtractDegree]
      rw [hw.1,ht.1]
      by_cases hc : c≤a
      · simp only [hc,decide_true,Bool.true_and,ite_true]
        cases hz : subtractDegree qs xs with
        | none => simp
        | some z =>
          simp only [Option.map_some,Option.isSome_some,true_and,Option.some.injEq]
          intro zz hzz
          subst zz
          rw [hw.2 hc,ht.2 z hz]
          rfl
      · simp [hc]

set_option linter.unusedSimpArgs false in
private theorem nextStep (ok b : Bool) (tail rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg (.next ok) r (b::tail) rev out)=
      some (cfg (if b then .bit ok false else .emit ok) (some b) tail rev out) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go,Function.update]
  all_goals funext k;cases k <;> rfl

theorem degree_run (b : ℕ) (q x : Degree) (h : q.length=x.length)
    (ok : Bool) (rev out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) ((3*b+2)*q.length+1)
      (cfg (.next ok) r (degreePairs b q x) rev out)
      (cfg (.emit (ok && (rawDiff b q x).2)) (some false) []
        ((rawDiff b q x).1.reverse++rev) out) := by
  induction q generalizing x ok rev r with
  | nil =>
    cases x with
    | nil =>
      simpa [degreePairs,rawDiff] using ticks_one (nextStep ok false [] rev out r)
    | cons => simp at h
  | cons a qs ih =>
    cases x with
    | nil => simp at h
    | cons c xs =>
      have hl : (bits b a).length=(bits b c).length:=by simp [bits_length]
      have h₁:=ticks_one (nextStep ok true (pairBits (bits b a) (bits b c)++degreePairs b qs xs) rev out r)
      have h₂:=bit_run ok false (bits b a) (bits b c) (degreePairs b qs xs) rev out (some true) hl
      have h₃:=ih xs (by simpa using h) (ok && !(subtract (bits b a) (bits b c) false).2)
        ((subtract (bits b a) (bits b c) false).1.reverse++rev) (some false)
      have ht:=ticks_join (ticks_join h₁ h₂) h₃
      simpa [degreePairs,rawDiff,bits_length,List.reverse_append,List.append_assoc,Bool.and_assoc,
        Nat.mul_succ,show 1+(3*b+1)+((3*b+2)*qs.length+1)=(3*b+2)*qs.length+(3*b+2)+1 by omega] using ht

set_option linter.unusedSimpArgs false in
private theorem emitStep (ok b : Bool) (rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg (.emit ok) r [] (b::rev) out)=
      some (cfg (.emit ok) (some b) [] rev (b::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go,Function.update]
  funext k;cases k <;> rfl

theorem emit_run (ok : Bool) (rev out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) rev.length
      (cfg (.emit ok) r [] rev out)
      (cfg (.emit ok) z [] [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil => exact ⟨r,by simp;exact .nil _⟩
  | cons a as ih =>
    obtain ⟨z,hz⟩:=ih (a::out) (some a)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (emitStep ok a as out r) hz⟩

theorem rawDiff_length (b : ℕ) (q x : Degree) (h : q.length=x.length) :
    (rawDiff b q x).1.length=b*q.length := by
  induction q generalizing x with
  | nil => cases x <;> simp_all [rawDiff]
  | cons a qs ih =>
    cases x with
    | nil => simp at h
    | cons c xs =>
      have hd:=subtract_length (bits b a) (bits b c) (by simp [bits_length]) false
      simp only [rawDiff,List.length_append,hd,bits_length,List.length_cons,ih xs (by simpa using h)]
      rw [Nat.mul_succ,add_comm]

def input (b : ℕ) (q x : Degree) : Cfg := cfg (.next true) none (degreePairs b q x) [] []
def output (b : ℕ) (q x : Degree) : Cfg :=
  ⟨none,some (rawDiff b q x).2,owners [] [] (rawDiff b q x).1⟩

theorem encoded_subtract (b : ℕ) (q x : Degree) (h : q.length=x.length) :
    Ticks (TM2.step machine) ((4*b+2)*q.length+3) (input b q x) (output b q x) := by
  have h₁:=degree_run b q x h true [] [] none
  simp only [Bool.true_and,List.append_nil] at h₁
  obtain ⟨r,h₂⟩:=emit_run (rawDiff b q x).2 (rawDiff b q x).1.reverse [] (some false)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,rawDiff_length b q x h] at h₂
  have h₃ : TM2.step machine (cfg (.emit (rawDiff b q x).2) r [] [] (rawDiff b q x).1)=
    some (cfg (.done (rawDiff b q x).2) none [] [] (rawDiff b q x).1) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go]
  have h₄ : TM2.step machine (cfg (.done (rawDiff b q x).2) none [] [] (rawDiff b q x).1)=
    some (output b q x) := rfl
  have ht:=ticks_join (ticks_join (ticks_join h₁ h₂) (ticks_one h₃)) (ticks_one h₄)
  rw [show (4*b+2)*q.length+3=(3*b+2)*q.length+1+b*q.length+1+1 by ring]
  exact ht

end SharpSparseBases.Algorithm.Binary.AddressSubtract
