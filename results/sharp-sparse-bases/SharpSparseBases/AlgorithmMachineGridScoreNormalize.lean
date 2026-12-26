module
public import SharpSparseBases.AlgorithmMachineGridScoreLoop
public import SharpSparseBases.AlgorithmMachineReverseMove
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridScoreNormalize
open Turing StackLinker CountedStackCompiler ConditionalTM2
inductive Bank | source (b:Bool) | temp | out
deriving DecidableEq,Fintype,Repr
inductive Phase | probe | reverse (b:Bool) (q:ReverseMove.Phase) | output (q:ReverseMove.Phase) | done
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def revSlot (b:Bool):ReverseMove.Bank→Bank
  | .word=>.source b | .out=>.temp
def outSlot:ReverseMove.Bank→Bank
  | .word=>.temp | .out=>.out
def revLayout (b:Bool):Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨revSlot b,by intro i j h;cases i <;> cases j <;> simp_all [revSlot]⟩,fun _=>Equiv.refl Bool⟩
def outLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨outSlot,by intro i j h;cases i <;> cases j <;> simp_all [outSlot]⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .probe=>.peek (.source false) (fun _ x=>x) (.goto fun r=>.reverse (!r.isSome) .move)
  | .reverse b q=>relocate (revLayout b) (.reverse b) (fun _=>.output .move) (ReverseMove.machine q)
  | .output q=>relocate outLayout .output (fun _=>.done) (ReverseMove.machine q)
  | .done=>.halt
def owners (x y temp out:List Bool):Bank→List Bool
  | .source false=>x | .source true=>y | .temp=>temp | .out=>out
def cfg (q:Option Phase) (r:Reg) (x y temp out:List Bool):Cfg:=⟨q,r,owners x y temp out⟩

theorem rev_run (b:Bool) (xs:List Bool) (r:Reg):
    Ticks (TM2.step machine) (xs.length+2)
      (cfg (some (.reverse b .move)) r (if b then [] else xs) (if b then xs else []) [] [])
      (cfg (some (.output .move)) none [] [] xs.reverse []):=by
  have hc:=ReverseMove.encoded xs [] r
  simp only [List.append_nil] at hc
  have hb:Related (revLayout b) (.reverse b) (fun _=>.output .move)
      (ReverseMove.cfg (some .move) r xs []) (cfg (some (.reverse b .move)) r (if b then [] else xs) (if b then xs else []) [] []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases b <;> cases k <;> simp [project,revLayout,revSlot,cfg,owners,ReverseMove.cfg,ReverseMove.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (revLayout b) (.reverse b) (fun _=>.output .move) ReverseMove.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.output .move)) none [] [] xs.reverse []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.output .move) at hq
    change r=none at hr
    subst q;subst r;congr 1;funext k
    have hs (j:ReverseMove.Bank):st (revSlot b j)=ReverseMove.owners [] xs.reverse j:=by
      have hh:=congrFun hproj j
      simp [project,revLayout,ReverseMove.cfg] at hh;exact hh
    cases k with
    | temp=>exact hs .out
    | out=>exact hf _ (by intro j;cases j <;> simp [revLayout,revSlot])
    | source c=>
      by_cases he:c=b
      · subst c;cases b <;> exact hs .word
      · have hh:=hf (.source c) (by intro j;cases j <;> simp [revLayout,revSlot,he])
        cases b <;> cases c <;> simp_all [cfg,owners]
  exact he ▸ hz
theorem out_run (xs:List Bool):
    Ticks (TM2.step machine) (xs.length+2)
      (cfg (some (.output .move)) none [] [] xs.reverse [])
      (cfg (some .done) none [] [] [] xs):=by
  have hc:=ReverseMove.encoded xs.reverse [] none
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at hc
  have hb:Related outLayout .output (fun _=>.done)
      (ReverseMove.cfg (some .move) none xs.reverse []) (cfg (some (.output .move)) none [] [] xs.reverse []):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,outLayout,outSlot,cfg,owners,ReverseMove.cfg,ReverseMove.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run outLayout .output (fun _=>.done) ReverseMove.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .done) none [] [] [] xs:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some .done at hq
    change r=none at hr
    subst q;subst r;congr 1;funext k
    have hs (j:ReverseMove.Bank):st (outSlot j)=ReverseMove.owners [] xs j:=by
      have hh:=congrFun hproj j
      simp [project,outLayout,ReverseMove.cfg] at hh;exact hh
    cases k with
    | temp=>exact hs .word
    | out=>exact hs .out
    | source b=>cases b <;> exact hf _ (by intro j;cases j <;> simp [outLayout,outSlot])
  exact he ▸ hz
theorem encoded (b:Bool) (xs:List Bool) (hne:xs≠[]) (r:Reg):
    Ticks (TM2.step machine) (2*xs.length+6)
      (cfg (some .probe) r (if b then [] else xs) (if b then xs else []) [] [])
      (cfg none none [] [] [] xs):=by
  let reg:Reg:=(if b then [] else xs).head?
  have h₁:TM2.step machine (cfg (some .probe) r (if b then [] else xs) (if b then xs else []) [] [])=
      some (cfg (some (.reverse b .move)) reg (if b then [] else xs) (if b then xs else []) [] []):=by
    cases b <;> cases xs <;> simp_all [TM2.step,TM2.stepAux,machine,cfg,owners,reg]
  have h₂:=rev_run b xs reg
  have h₃:=out_run xs
  have h₄:TM2.step machine (cfg (some .done) none [] [] [] xs)=some (cfg none none [] [] [] xs):=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_one h₁) h₂) h₃) (ticks_one h₄)
  convert ht using 1; omega

end SharpSparseBases.Algorithm.Binary.GridScoreNormalize
