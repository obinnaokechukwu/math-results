module
public import SharpSparseBases.AlgorithmMachineCrossSumPreserve

/-! Physical stable score selection. Both original score pairs are kept
through the charged comparison, then only the losing pair is drained.
The winner remains in its actual physical owners, with a finite flag.
No copying of a selected word in a transition. True comparison retains
the first (old) pair, including ties. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CrossSumChoose
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=CrossSumPreserve.Bank
abbrev Alphabet:=CrossSumPreserve.Alphabet
abbrev Register:=Option Bool
inductive Phase | compare (p : CrossSumPreserve.Phase) | choose
  | drain (keepOld : Bool) (second : Bool) | done (keepOld : Bool) | halted
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def layout : Layout CrossSumPreserve.Alphabet Alphabet :=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def loser (keepOld second : Bool):Bank :=
  .arg (if keepOld then (if second then .b else .a) else (if second then .d else .c))
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .compare p=>relocate layout Phase.compare (fun _=>.choose) (CrossSumPreserve.machine p)
  | .choose=>.pop (.ratio .out) (fun _ x=>x) (.goto fun x=>.drain (x.getD false) false)
  | .drain k s=>.pop (loser k s) (fun _ x=>x)
    (.branch Option.isSome (go (.drain k s)) (go (if s then .done k else .drain k true)))
  | .done k=>.load (fun _=>some k) (go .halted)
  | .halted=>.halt
def input (w newP newN oldP oldN:ℕ):Cfg :=
  ⟨some (.compare (.copy .a (.read false))),none,(CrossSumPreserve.input w newP newN oldP oldN).stk⟩
def active (p:Phase) (r:Register) (s:∀ k:Bank,List (Alphabet k)):Cfg:=⟨some p,r,s⟩
def terminalOwners (w newP newN oldP oldN:ℕ) (keepOld:Bool):∀ k:Bank,List (Alphabet k):=
  CrossSumPreserve.owners (if keepOld then [] else bits w newP) (if keepOld then [] else bits w newN)
    (if keepOld then bits w oldP else []) (if keepOld then bits w oldN else []) (fun _=>[]) [] []
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | compare p=>rw [machine,relocate_calls];exact CrossSumPreserve.stack_calls p
  | _=>decide +revert

set_option linter.unusedSimpArgs false in
theorem drain_one (k second:Bool) (s:∀ i:Bank,List (Alphabet i)) (r:Register) :
    Ticks (TM2.step machine) ((s (loser k second)).length+1) (active (.drain k second) r s)
       (active (if second then .done k else .drain k true) none (Function.update s (loser k second) [])) := by
  generalize hL:s (loser k second)=L
  induction L generalizing s r with
  | nil=>
    have he:Function.update s (loser k second) []=s:=by
      funext j
      by_cases h:j=loser k second
      · subst j;simp [hL]
      · exact Function.update_of_ne h _ _
    rw [he]
    exact ticks_one (by simp [machine,go,active,TM2.step,TM2.stepAux,hL])
  | cons x xs ih=>
    have h₁:TM2.step machine (active (.drain k second) r s)=
        some (active (.drain k second) (some x) (Function.update s (loser k second) xs)):=by
      simp [machine,go,active,TM2.step,TM2.stepAux,hL]
    have h₂:=ih (Function.update s (loser k second) xs) (some x) (by simp)
    simpa [Function.update_idem] using Ticks.cons h₁ h₂

def comparedOwners (w newP newN oldP oldN : ℕ) (keepOld : Bool) : ∀ k:Bank,List (Alphabet k) :=
  CrossSumPreserve.owners (bits w newP) (bits w newN) (bits w oldP) (bits w oldN)
    (CrossSumCompare.terminalOwners w newP newN oldP oldN keepOld) [] []
def afterFlag (w newP newN oldP oldN : ℕ) (keepOld : Bool) :=
  Function.update (comparedOwners w newP newN oldP oldN keepOld) (.ratio .out) []
def afterFirst (w newP newN oldP oldN : ℕ) (keepOld : Bool) :=
  Function.update (afterFlag w newP newN oldP oldN keepOld) (loser keepOld false) []
theorem afterFlag_length (w newP newN oldP oldN : ℕ) (keepOld : Bool) :
    (afterFlag w newP newN oldP oldN keepOld (loser keepOld false)).length=w := by
  cases keepOld <;> simp [afterFlag,comparedOwners,loser,CrossSumPreserve.owners,bits_length]
set_option linter.unusedSimpArgs false in
theorem afterFirst_length (w newP newN oldP oldN : ℕ) (keepOld : Bool) :
    (afterFirst w newP newN oldP oldN keepOld (loser keepOld true)).length=w := by
  cases keepOld <;> simp [afterFirst,afterFlag,comparedOwners,loser,CrossSumPreserve.owners,bits_length,Function.update]
set_option linter.unusedSimpArgs false in
theorem afterSecond_owners (w newP newN oldP oldN : ℕ) (keepOld : Bool) :
    Function.update (afterFirst w newP newN oldP oldN keepOld) (loser keepOld true) [] =
      terminalOwners w newP newN oldP oldN keepOld := by
    funext j
    cases keepOld <;> cases j with
    | arg o=>cases o <;> rfl
    | ratio j=>cases j with
      | add side k=>cases side <;> cases k <;> rfl
      | _=>rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem encoded_choose (w newP newN oldP oldN:ℕ)
    (h₁:newP+oldN<2^w) (h₂:oldP+newN<2^w) :
    let keepOld:=decide (newP+oldN≤oldP+newN)
    ∃ n≤38*w+42,Ticks (TM2.step machine) n (input w newP newN oldP oldN)
      (active (.done keepOld) none (terminalOwners w newP newN oldP oldN keepOld)) := by
  intro keepOld
  obtain ⟨n,hn,ht⟩:=CrossSumPreserve.encoded_preserved_compare w newP newN oldP oldN h₁ h₂
  let s:=comparedOwners w newP newN oldP oldN keepOld
  have hrel:Related layout Phase.compare (fun _=>.choose) (CrossSumPreserve.input w newP newN oldP oldN)
      (input w newP newN oldP oldN):=by
    refine ⟨rfl,rfl,?_⟩
    funext j;change (((input w newP newN oldP oldN).stk j).map id)=_
    rw [List.map_id_fun];rfl
  obtain ⟨u,hu,hv,_⟩:=halt_to_next layout Phase.compare (fun _=>.choose)
    CrossSumPreserve.machine machine (fun _=>rfl) ht hrel
  have he:u=s:=by
    funext j
    have h:=congrFun hv j
    change (u j).map id=s j at h
    rwa [List.map_id_fun] at h
  rw [he] at hu
  let t:=afterFlag w newP newN oldP oldN keepOld
  have hp:TM2.step machine (active .choose none s)=some (active (.drain keepOld false) (some keepOld) t):=by
    simp [machine,active,TM2.step,TM2.stepAux,s,t,afterFlag,comparedOwners,CrossSumPreserve.owners,CrossSumCompare.terminalOwners,CrossSumCompare.owners]
  have hd:=drain_one keepOld false t (some keepOld)
  let r:=afterFirst w newP newN oldP oldN keepOld
  have hd':=drain_one keepOld true r none
  have he₁:(t (loser keepOld false)).length=w:=afterFlag_length _ _ _ _ _ _
  have he₂:(r (loser keepOld true)).length=w:=afterFirst_length _ _ _ _ _ _
  rw [he₁] at hd
  rw [he₂] at hd'
  have he₃:Function.update r (loser keepOld true) []=terminalOwners w newP newN oldP oldN keepOld:=
    afterSecond_owners _ _ _ _ _ _
  rw [he₃] at hd'
  exact ⟨n+1+(w+1)+(w+1),by omega,ticks_join (ticks_join (ticks_join hu (ticks_one hp)) hd) hd'⟩

theorem encoded_choose_halt (w newP newN oldP oldN:ℕ)
    (h₁:newP+oldN<2^w) (h₂:oldP+newN<2^w) :
    let keepOld:=decide (newP+oldN≤oldP+newN)
    ∃ n≤38*w+44,Ticks (TM2.step machine) n (input w newP newN oldP oldN)
      ⟨none,some keepOld,terminalOwners w newP newN oldP oldN keepOld⟩ := by
  intro keepOld
  obtain ⟨n,hn,h⟩:=encoded_choose w newP newN oldP oldN h₁ h₂
  have h₁ : TM2.step machine (active (.done keepOld) none (terminalOwners w newP newN oldP oldN keepOld))=
    some (active .halted (some keepOld) (terminalOwners w newP newN oldP oldN keepOld)):=rfl
  have h₂ : TM2.step machine (active .halted (some keepOld) (terminalOwners w newP newN oldP oldN keepOld))=
    some ⟨none,some keepOld,terminalOwners w newP newN oldP oldN keepOld⟩:=rfl
  exact ⟨n+2,by omega,ticks_join h (Ticks.cons h₁ (ticks_one h₂))⟩

end SharpSparseBases.Algorithm.Binary.CrossSumChoose
