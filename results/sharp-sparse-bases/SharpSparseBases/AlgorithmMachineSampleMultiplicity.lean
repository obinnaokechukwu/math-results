module
public import SharpSparseBases.AlgorithmMachineUnaryPowerTwo
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineReverseMove
import Mathlib.Tactic
/-! Actual guarded multiplicity 2^v. The source level word is copied,
the initial true token is pushed, and the physical power child returns
one populated bank. A real peek selects that bank and a paid move
produces the canonical multiplicity owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleMultiplicity
open Turing StackLinker CountedStackCompiler ConditionalTM2
inductive Bank | level | pow (k:UnaryPowerTwo.Bank) | saved | rev | out
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (p:CopyWord.Phase) | seed | pow (p:UnaryPowerTwo.Phase) | choose | move (side:Bool) (p:ReverseMove.Phase) | done
deriving DecidableEq,Repr,Fintype
instance:Inhabited Phase:=⟨.done⟩
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def copySlot:CopyWord.Bank→Bank
 | .source=>.level | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.pow .exp
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
 ⟨⟨copySlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def powLayout:Layout UnaryPowerTwo.Alphabet Alphabet:=
 ⟨⟨Bank.pow,fun _ _ e=>Bank.pow.inj e⟩,fun _=>Equiv.refl Bool⟩
def moveSlot (side:Bool):ReverseMove.Bank→Bank
 | .word=>.pow (.word side) | .out=>.out
def moveLayout (side:Bool):Layout ReverseMove.Alphabet Alphabet:=
 ⟨⟨moveSlot side,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .copy p=>relocate copyLayout Phase.copy (fun _=>.seed) (CopyWord.machine p)
 | .seed=>.push (.pow (.word false)) (fun _=>true) (.goto fun _=>.pow (.next false))
 | .pow p=>relocate powLayout Phase.pow (fun _=>.choose) (UnaryPowerTwo.machine p)
 | .choose=>.peek (.pow (.word false)) (fun _ x=>x) (.branch Option.isSome
     (.load (fun _=>none) (.goto fun _=>.move false .move)) (.goto fun _=>.move true .move))
 | .move side p=>relocate (moveLayout side) (Phase.move side) (fun _=>.done) (ReverseMove.machine p)
 | .done=>.halt
def owners (v:ℕ):Bank→List Bool | .level=>List.replicate v true | _=>[]
def input (v:ℕ):Cfg:=⟨some (.copy (.read false)),none,owners v⟩
theorem stack_calls (q:Phase):stackCalls (machine q)≤3:=by
  cases q with
  | copy q=>rw [machine,relocate_calls];exact CopyWord.stack_calls q
  | pow q=>rw [machine,relocate_calls];exact UnaryPowerTwo.stack_calls q
  | move side q=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls q).trans (by decide)
  | _=>simp [machine,stackCalls]
theorem encoded (v P:ℕ) (hP:2^v≤P):
    ∃n≤3*v+4+1+v*(P+2)+2+1+P+3,∃z,
      Ticks (TM2.step machine) n (input v) ⟨none,none,z⟩ ∧
      z .level=List.replicate v true ∧ z .out=List.replicate (2^v) true:=by
  obtain ⟨s,hS,hSP,hSF⟩:=halt_to_next copyLayout Phase.copy (fun _=>.seed)
    CopyWord.machine machine (fun _=>rfl) (CopyWord.encoded_forward_copy (List.replicate v true) none)
    (b:=input v) ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  have hs:s (.pow .exp)=List.replicate v true:=by
    have H:=congrFun hSP .forwardCopy;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hLev:s .level=List.replicate v true:=by
    have H:=congrFun hSP .source;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hEmpty (side:Bool):s (.pow (.word side))=[]:=hSF _ (by intro k e;cases k <;> cases e)
  let a:=Function.update s (.pow (.word false)) [true]
  have hSeed:Ticks (TM2.step machine) 1 (⟨some .seed,none,s⟩:Cfg)
    ⟨some (.pow (.next false)),none,a⟩:=ticks_one (by simp [machine,TM2.step,TM2.stepAux,a,hEmpty])
  obtain ⟨n,hn,b,hPow⟩:=UnaryPowerTwo.encoded_power v P hP
  obtain ⟨p,hPRun,hPP,hPF⟩:=halt_to_next powLayout Phase.pow (fun _=>.choose)
    UnaryPowerTwo.machine machine (fun _=>rfl) hPow
    (b:=⟨some (.pow (.next false)),none,a⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | exp=>
        change Function.update s (.pow (.word false)) [true] (.pow .exp)=_
        rw [Function.update_of_ne (by intro e;cases e)]
        exact hs
      | word k=>
        cases k with
        | false=>
          change Function.update s (.pow (.word false)) [true] (.pow (.word false))=[true]
          exact Function.update_self ..
        | true=>
          change Function.update s (.pow (.word false)) [true] (.pow (.word true))=[]
          rw [Function.update_of_ne (by intro e;cases e)]
          exact hEmpty true⟩
  have hp (side:Bool):p (.pow (.word side))=if side=b then List.replicate (2^v) true else []:=by
    have H:=congrFun hPP (.word side);change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hChoose:Ticks (TM2.step machine) 1 (⟨some .choose,none,p⟩:Cfg)
    ⟨some (.move b .move),none,p⟩:=by
    apply ticks_one
    cases b <;> simp [machine,TM2.step,TM2.stepAux,hp]
  have hOut:p .out=[]:=by
    show p .out=[]
    rw [hPF _ (by intro k e;cases e)]
    change a .out=[]
    exact (Function.update_of_ne (by intro e;cases e) ..).trans (hSF _ (by intro k e;cases k <;> cases e))
  have hWord:p (.pow (.word b))=List.replicate (2^v) true:=by simp [hp]
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (moveLayout b) (Phase.move b) (fun _=>.done)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded (List.replicate (2^v) true) [] none)
    (b:=⟨some (.move b .move),none,p⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];cases k <;> first | exact hWord | exact hOut⟩
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,none,z⟩:Cfg) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨_,?_,z,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hS hSeed) hPRun) hChoose) hZ) hStop,?_,?_⟩
  · simp only [List.length_replicate] at *
    omega
  · rw [hZF _ (by intro k e;cases k <;> cases e)]
    change p .level=_
    rw [hPF _ (by intro k e;cases e)]
    change Function.update s (.pow (.word false)) [true] .level=_
    rw [Function.update_of_ne (by intro e;cases e)]
    exact hLev
  · have H:=congrFun hZP .out;change List.map id _=_ at H;rw [List.map_id,List.reverse_replicate,List.append_nil] at H;exact H
end SharpSparseBases.Algorithm.Binary.SampleMultiplicity
