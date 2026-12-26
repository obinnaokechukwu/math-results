module
public import SharpSparseBases.AlgorithmMachineConditionalTM2
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler

/-! Actual unary-to-fixed-binary conversion. A token is spent for each
increment, ripple carry acts on literal bits, and each increment restores
the word order by a physical reverse pass. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryBinary
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

def inc : List Bool→Bool→List Bool × Bool
  | [],c=>([],c)
  | a::as,c=>
    let t:=inc as (a && c)
    (bx a c::t.1,t.2)

theorem inc_length (xs : List Bool) (c : Bool) : (inc xs c).1.length=xs.length := by
  induction xs generalizing c with
  | nil=>rfl
  | cons a as ih=>simp [inc,ih]

theorem inc_arithmetic (xs : List Bool) (c : Bool) :
    value (inc xs c).1+2^xs.length*(inc xs c).2.toNat=value xs+c.toNat := by
  induction xs generalizing c with
  | nil=>simp [inc,value]
  | cons a as ih=>
    have h:=ih (a&&c)
    cases a <;> cases c <;> simp [inc,bx,value,pow_succ',Nat.mul_assoc] at h ⊢ <;> omega

theorem inc_word (w n : ℕ) (h : n+1<2^w) :
    (inc (bits w n) true).1=bits w (n+1) := by
  have hn : n<2^w:=by omega
  have ha:=inc_arithmetic (bits w n) true
  have hl:=inc_length (bits w n) true
  have hv:=value_lt (inc (bits w n) true).1
  simp [bits_length,value_bits hn] at ha
  rw [hl,bits_length] at hv
  have hb : (inc (bits w n) true).2=false := by
    cases hc:(inc (bits w n) true).2
    · rfl
    · simp [hc] at ha;omega
  apply ConditionalMachine.value_word_inj
  · simp [hl,bits_length]
  · rw [value_bits h]
    simp [hb] at ha
    omega

inductive Bank | count | word | work deriving DecidableEq, Repr, Fintype
inductive Phase | next | carry (c : Bool) | restore | done deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .next=>.pop .count (fun _ x=>x) (.branch Option.isSome (go (.carry true)) (go .done))
  | .carry c=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .work (fun x=>bx (x.getD false) c) (.goto fun x=>.carry (x.getD false && c))) (go .restore))
  | .restore=>.pop .work (fun _ x=>x) (.branch Option.isSome (.push .word (fun x=>x.getD false) (go .restore)) (go .next))
  | .done=>.halt

def owners (count word work : List Bool) : Bank→List Bool
  | .count=>count | .word=>word | .work=>work

def cfg (p : Phase) (r : Reg) (count word work : List Bool) : Cfg:=⟨some p,r,owners count word work⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem carryStep (a c : Bool) (count word work : List Bool) (r : Reg) :
    TM2.step machine (cfg (.carry c) r count (a::word) work)=
      some (cfg (.carry (a&&c)) (some a) count word (bx a c::work)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem carryEnd (c : Bool) (count work : List Bool) (r : Reg) :
    TM2.step machine (cfg (.carry c) r count [] work)=some (cfg .restore none count [] work) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem carry_run (c : Bool) (count word work : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (word.length+1) (cfg (.carry c) r count word work)
      (cfg .restore none count [] ((inc word c).1.reverse++work)) := by
  induction word generalizing c work r with
  | nil=>exact ticks_one (carryEnd c count work r)
  | cons a as ih=>
    simpa [inc,List.reverse_cons,List.append_assoc] using
      Ticks.cons (carryStep a c count as work r) (ih (a&&c) (bx a c::work) (some a))

set_option linter.unusedSimpArgs false in
private theorem restoreStep (a : Bool) (count word work : List Bool) (r : Reg) :
    TM2.step machine (cfg .restore r count word (a::work))=
      some (cfg .restore (some a) count (a::word) work) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

theorem restore_run (count word work : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) work.length (cfg .restore r count word work)
      (cfg .restore z count (work.reverse++word) []) := by
  induction work generalizing word r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons a as ih=>
    obtain ⟨z,hz⟩:=ih (a::word) (some a)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreStep a count word as r) hz⟩

set_option linter.unusedSimpArgs false in
private theorem nextStep (x : Bool) (count word : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r (x::count) word [])=some (cfg (.carry true) (some x) count word []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

theorem one_increment (w n : ℕ) (count : List Bool) (x : Bool) (r : Reg) (h : n+1<2^w) :
    Ticks (TM2.step machine) (2*w+3) (cfg .next r (x::count) (bits w n) [])
      (cfg .next none count (bits w (n+1)) []) := by
  have h₁:=ticks_one (nextStep x count (bits w n) r)
  have h₂:=carry_run true count (bits w n) [] (some x)
  rw [inc_word w n h] at h₂
  simp only [bits_length,List.append_nil] at h₂
  obtain ⟨r₃,h₃⟩:=restore_run count [] (bits w (n+1)).reverse none
  simp only [List.length_reverse,bits_length,List.reverse_reverse,List.append_nil] at h₃
  have h₄ : TM2.step machine (cfg .restore r₃ count (bits w (n+1)) [])=
      some (cfg .next none count (bits w (n+1)) []) := by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
  have ht:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)
  convert ht using 1;omega

theorem convert_run (w n : ℕ) (count : List Bool) (r : Reg) (h : n+count.length<2^w) :
    Ticks (TM2.step machine) (count.length*(2*w+3)+2) (cfg .next r count (bits w n) [])
      ⟨none,none,owners [] (bits w (n+count.length)) []⟩ := by
  induction count generalizing n r with
  | nil=>
    have hh : TM2.step machine (cfg .next r [] (bits w n) [])=
      some (cfg .done none [] (bits w n) []) := by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
    have hh' : TM2.step machine (cfg .done none [] (bits w n) [])=some ⟨none,none,owners [] (bits w n) []⟩:=rfl
    simpa using ticks_join (ticks_one hh) (ticks_one hh')
  | cons x xs ih=>
    have h₁:=one_increment w n xs x r (by simp at h;omega)
    have h₂:=ih (n+1) none (by simp at h;omega)
    have ht:=ticks_join h₁ h₂
    simpa [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem encoded_convert (w n : ℕ) (r : Reg) (h : n<2^w) :
    Ticks (TM2.step machine) (n*(2*w+3)+2) (cfg .next r (List.replicate n true) (bits w 0) [])
      ⟨none,none,owners [] (bits w n) []⟩ := by
  simpa using convert_run w 0 (List.replicate n true) r (by simpa using h)

end SharpSparseBases.Algorithm.Binary.UnaryBinary
