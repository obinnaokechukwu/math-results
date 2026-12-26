module
public import SharpSparseBases.AlgorithmMachineWeightedRawAttemptRearm
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedAttemptCopy
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Child:=WeightedRawAttempt.Bank
abbrev Bank:=FiniteFanout.Bank Child 8
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
abbrev Phase:=FiniteFanout.Phase 8
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
def num (i:Fin 38):Child:=.inventory (.ar (.source i))
def slots:Fin 8→Child:=![num 0,num 1,num 2,num 4,.inventory .tableI,.inventory .tableM,.inventory .tableY,.middle]
theorem slots_inj:Function.Injective slots:=by decide
def raw (R C N g:ℕ) (I M Y mid:List Bool):Fin 8→List Bool:=
  ![List.replicate R false,List.replicate C false,List.replicate N false,List.replicate g false,I,M,Y,mid]
def partialWords (B k t:ℕ) (out:List Bool):Child→List Bool
 | .inventory (.ar (.source i))=>if i=3 then List.replicate B false else if i=5 then List.replicate k false else []
 | .threshold=>List.replicate t false | .out=>out | _=>[]
def start:Phase:=.run (LocalRouteCopy.firstPhase 8)
def machine:=FiniteFanout.machine slots slots_inj id
def cfg (p:Option Phase) (s:Child→List Bool) (src:Fin 8→List Bool):Cfg:=FiniteFanout.cfg p none s src
theorem slot_empty (B k t:ℕ) (out:List Bool):∀ i,partialWords B k t out (slots i)=[]:=by intro i;fin_cases i <;> rfl
theorem slot_exact (R C N B g k t:ℕ) (I M Y mid out:List Bool):∀ i,
    (WeightedRawAttempt.input R C N B g k t I M Y mid out).stk (slots i)=raw R C N g I M Y mid i:=by intro i;fin_cases i <;> rfl
theorem other_exact (R C N B g k t:ℕ) (I M Y mid out:List Bool) (q:Child)
    (h:∀ i,q≠slots i):
    (WeightedRawAttempt.input R C N B g k t I M Y mid out).stk q=partialWords B k t out q:=by
  cases q with
  | inventory q=>
    cases q with
    | ar q=>
      cases q with
      | source i=>
        fin_cases i <;> first | rfl | exact (h 0 rfl).elim | exact (h 1 rfl).elim | exact (h 2 rfl).elim | exact (h 3 rfl).elim
      | _=>rfl
    | tableI=>exact (h 4 rfl).elim
    | tableM=>exact (h 5 rfl).elim
    | tableY=>exact (h 6 rfl).elim
    | ctx b=>cases b <;> rfl
    | scalar b=>cases b <;> rfl
    | _=>rfl
  | middle=>exact (h 7 rfl).elim
  | _=>rfl
theorem encoded (R C N B g k t:ℕ) (I M Y mid out:List Bool):
    let src:=raw R C N g I M Y mid
    Ticks (TM2.step machine) (LocalRouteCopy.priceFrom id 0 src+1)
      (cfg (some start) (partialWords B k t out) src)
      (cfg none (WeightedRawAttempt.input R C N B g k t I M Y mid out).stk src):=by
  intro src
  obtain ⟨z,h,hL,hV,hS,hF,hSrc,hWork⟩:=FiniteFanout.encoded_active slots slots_inj id
    (partialWords B k t out) src (by decide) (slot_empty B k t out)
  have he:z.stk=FiniteFanout.owners (WeightedRawAttempt.input R C N B g k t I M Y mid out).stk src:=by
    funext b
    cases b with
    | source i=>exact hSrc i
    | work=>exact hWork
    | child b=>
      by_cases hb:∃i,b=slots i
      · obtain ⟨i,rfl⟩:=hb;exact (hS i).trans (slot_exact R C N B g k t I M Y mid out i).symm
      · exact (hF b (fun i hi=>hb ⟨i,hi⟩)).trans (other_exact R C N B g k t I M Y mid out b (fun i hi=>hb ⟨i,hi⟩)).symm
  have hz:z=cfg (some .done) (WeightedRawAttempt.input R C N B g k t I M Y mid out).stk src:=by
    cases z with
    | mk p v s=>change p=some .done at hL;change v=none at hV;change s=_ at he;subst p;subst v;subst s;rfl
  rw [hz] at h
  exact ticks_join h (ticks_one (by rfl))
end SharpSparseBases.Algorithm.Binary.WeightedAttemptCopy
