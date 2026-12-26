module
public import SharpSparseBases.AlgorithmMachinePrefixHistogram
public import SharpSparseBases.AlgorithmMachineUnaryBinary
public import SharpSparseBases.AlgorithmMachineCompactCopy

/-! Consume one actual unary histogram counter, copy the physical zero
word, and use the actual ripple increment machine to produce a fixed
width count word in reversed order for the compact descriptor emitter. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.HistogramCountWord
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | table | template | copyWork | count (j : UnaryBinary.Bank) | out deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | read | copy (p : CompactCopy.Phase) | convert (p : UnaryBinary.Phase)
  | reverse (p : ReverseMove.Phase) | done | error deriving DecidableEq,Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def copySlot : CompactCopy.Bank→Bank | .source=>.template | .work=>.copyWork | .out=>.count .word
def copyLayout : Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def convertLayout : Layout UnaryBinary.Alphabet Alphabet:=⟨⟨Bank.count,fun _ _ h=>Bank.count.inj h⟩,fun _=>Equiv.refl Bool⟩
def reverseSlot : ReverseMove.Bank→Bank | .word=>.count .word | .out=>.out
def reverseLayout : Layout ReverseMove.Alphabet Alphabet:=⟨⟨reverseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .read=>.pop .table (fun _ x=>x) (.branch (fun x=>x=some true)
      (.push (.count .count) (fun _=>true) (.goto fun _=>.read))
      (.goto fun | some false=>.copy .take | _=>.error))
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.convert .next) (CompactCopy.machine p)
  | .convert p=>relocate convertLayout Phase.convert (fun _=>.reverse .move) (UnaryBinary.machine p)
  | .reverse p=>relocate reverseLayout Phase.reverse (fun _=>.done) (ReverseMove.machine p)
  | .done | .error=>.halt
def owners (table template count word out : List Bool):Bank→List Bool
  | .table=>table | .template=>template | .count j=>UnaryBinary.owners count word [] j
  | .out=>out | .copyWork=>[]
def cfg (p : Phase) (r : Reg) (table template count word out : List Bool):Cfg:=⟨some p,r,owners table template count word out⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤3 := by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | convert p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | reverse p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]
set_option linter.unusedSimpArgs false in
theorem read_run (n saved : ℕ) (table template : List Bool) (r : Reg):
    Ticks (TM2.step machine) (n+1)
      (cfg .read r (HistogramBump.counter n++table) template (List.replicate saved true) [] [])
      (cfg (.copy .take) (some false) table template (List.replicate (saved+n) true) [] []) := by
  induction n generalizing saved r with
  | zero=>
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,HistogramBump.counter,Function.update]
    funext j;cases j <;> rfl
  | succ n ih=>
    have h : TM2.step machine (cfg .read r (HistogramBump.counter (n+1)++table) template (List.replicate saved true) [] [])=
      some (cfg .read (some true) (HistogramBump.counter n++table) template (List.replicate (saved+1) true) [] []) := by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,HistogramBump.counter,List.replicate_succ,Function.update]
      funext j;cases j with
      | count j=>cases j <;> rfl
      | _=>rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (saved+1) (some true))

theorem encoded_count (w n : ℕ) (table : List Bool) (r : Reg) (hn : n<2^w):
    Ticks (TM2.step machine) (n+1+(2*w+3)+(n*(2*w+3)+2)+(w+2)+1)
      (cfg .read r (HistogramBump.counter n++table) (bits w 0) [] [] [])
      ⟨none,none,owners table (bits w 0) [] [] (bits w n).reverse⟩ := by
  let template:=bits w 0
  let count:=List.replicate n true
  have h:=read_run n 0 table template r
  simp only [Nat.zero_add,List.replicate_zero] at h
  have hc:=CompactCopy.encoded_copy template [] (some false)
  have hr : Related copyLayout Phase.copy (fun _=>.convert .next)
      (CompactCopy.cfg .take (some false) template [] [])
      (cfg (.copy .take) (some false) table template count [] []) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((owners table template count [] [] (copySlot j))).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.convert .next)
    CompactCopy.machine machine (fun _=>rfl) hc hr
  have hget (j : CompactCopy.Bank):u (copySlot j)=owners table template count template [] (copySlot j) := by
    have h:=congrFun huv j;change (u (copySlot j)).map id=_ at h
    rw [List.map_id] at h;cases j <;> first | exact h | simpa [copySlot,owners,CompactCopy.owners,UnaryBinary.owners] using h
  have he : u=owners table template count template [] := by
    funext j
    cases j with
    | template=>exact hget .source
    | copyWork=>exact hget .work
    | count j=>cases j <;> first | exact hget .out | (apply huf;intro k;cases k <;> intro h <;> cases h)
    | _=>apply huf;intro k;cases k <;> intro h <;> cases h
  subst u
  have hconv:=UnaryBinary.encoded_convert w n none hn
  have hR : Related convertLayout Phase.convert (fun _=>.reverse .move)
      (UnaryBinary.cfg .next none count template [])
      ⟨some (.convert .next),none,owners table template count template []⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j;change (UnaryBinary.owners count template [] j).map id=_;rw [List.map_id];rfl
  obtain ⟨v,hv,hvv,hvf⟩:=halt_to_next convertLayout Phase.convert (fun _=>.reverse .move)
    UnaryBinary.machine machine (fun _=>rfl) hconv hR
  have hv' : v=owners table template [] (bits w n) [] := by
    funext j;cases j with
    | count j=>have h:=congrFun hvv j;change (v (.count j)).map id=_ at h;simpa [owners] using h
    | _=>exact hvf _ (by intro k h;cases h)
  subst v
  have hm:=ReverseMove.encoded (bits w n) [] none
  have hr' : Related reverseLayout Phase.reverse (fun _=>.done)
      (ReverseMove.cfg (some .move) none (bits w n) [])
      ⟨some (.reverse .move),none,owners table template [] (bits w n) []⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((owners table template [] (bits w n) [] (reverseSlot j))).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨z,hz,hzv,hzf⟩:=halt_to_next reverseLayout Phase.reverse (fun _=>.done)
    ReverseMove.machine machine (fun _=>rfl) hm hr'
  have hget' (j : ReverseMove.Bank):z (reverseSlot j)=owners table template [] [] (bits w n).reverse (reverseSlot j) := by
    have h:=congrFun hzv j;change (z (reverseSlot j)).map id=_ at h
    rw [List.map_id] at h;cases j <;> first | exact h | simpa [owners,reverseSlot,ReverseMove.owners] using h
  have hz' : z=owners table template [] [] (bits w n).reverse := by
    funext j
    cases j with
    | out=>exact hget' .out
    | count j=>cases j <;> first | exact hget' .word | (apply hzf;intro k;cases k <;> intro h <;> cases h)
    | _=>apply hzf;intro k;cases k <;> intro h <;> cases h
  subst z
  have hlast : TM2.step machine ⟨some .done,none,owners table template [] [] (bits w n).reverse⟩=
      some ⟨none,none,owners table template [] [] (bits w n).reverse⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h hu) hv) hz) (ticks_one hlast)
  simpa [template,bits_length] using ht
end SharpSparseBases.Algorithm.Binary.HistogramCountWord
