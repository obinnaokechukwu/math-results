module
public import SharpSparseBases.AlgorithmMachinePivotRestrictRequests
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic
/-! Actual preserving sample residual restriction. Two charged copies
of retained requests and live residual are consumed by the original
checked rank-preserving request restriction; original static owners
remain unchanged for all later rounds. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleRestrictedIncidence
open Turing StackLinker CountedStackCompiler ConditionalTM2 SharpSparseBases.Algorithm
inductive Bank | incidence | residual | saved | rev | child (k:PivotRestrictRequests.Bank)
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (side:Bool) (p:CopyWord.Phase) | run (p:PivotRestrictRequests.Phase) | done
deriving DecidableEq,Repr,Fintype
instance :Inhabited Phase:=⟨.done⟩
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def copySlot (side:Bool):CopyWord.Bank→Bank
 | .source=>if side then .residual else .incidence
 | .saved=>.saved | .reverseCopy=>.rev
 | .forwardCopy=>.child (if side then .mask else .input)
def copyLayout (side:Bool):Layout CopyWord.Alphabet Alphabet:=
 ⟨⟨copySlot side,by intro a b e;cases side <;> cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def childLayout:Layout PivotRestrictRequests.Alphabet Alphabet:=
 ⟨⟨Bank.child,fun _ _ e=>Bank.child.inj e⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .copy side p=>relocate (copyLayout side) (Phase.copy side)
    (fun _=>if side then .run .next else .copy true (.read false)) (CopyWord.machine p)
 | .run p=>relocate childLayout Phase.run (fun _=>.done) (PivotRestrictRequests.machine p)
 | .done=>.halt
def owners (inc res input mask out:List Bool):Bank→List Bool
 | .incidence=>inc | .residual=>res | .child .input=>input | .child .mask=>mask | .child .out=>out | _=>[]
def input (inc res:List Bool):Cfg:=⟨some (.copy false (.read false)),none,owners inc res [] [] []⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
 cases p with
 | copy side p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
 | run p=>rw [machine,relocate_calls];exact (PivotRestrictRequests.stack_calls p).trans (by decide)
 | done=>simp [machine,stackCalls]
theorem encoded_copy (inc res:List Bool):
    Ticks (TM2.step machine) (3*inc.length+4+3*res.length+4) (input inc res)
      ⟨some (.run .next),none,owners inc res inc res []⟩:=by
  obtain ⟨a,hA,hP,hF⟩:=halt_to_next (copyLayout false) (Phase.copy false) (fun _=>.copy true (.read false))
    CopyWord.machine machine (fun _=>rfl) (CopyWord.encoded_forward_copy inc none)
    (b:=input inc res) ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  have ha:a=owners inc res inc [] []:=by
    funext k;cases k with
    | incidence=>have H:=congrFun hP .source;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | saved=>have H:=congrFun hP .saved;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | rev=>have H:=congrFun hP .reverseCopy;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | child k=>cases k with
      | input=>have H:=congrFun hP .forwardCopy;change List.map id _=_ at H;rw [List.map_id] at H;exact H
      | _=>exact hF _ (by intro j e;cases j <;> cases e)
    | residual=>exact hF _ (by intro j e;cases j <;> cases e)
  rw [ha] at hA
  obtain ⟨b,hB,hBP,hBF⟩:=halt_to_next (copyLayout true) (Phase.copy true) (fun _=>.run .next)
    CopyWord.machine machine (fun _=>rfl) (CopyWord.encoded_forward_copy res none)
    (b:=⟨some (.copy true (.read false)),none,owners inc res inc [] []⟩)
    ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  have hb:b=owners inc res inc res []:=by
    funext k;cases k with
    | residual=>have H:=congrFun hBP .source;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | saved=>have H:=congrFun hBP .saved;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | rev=>have H:=congrFun hBP .reverseCopy;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | child k=>cases k with
      | mask=>have H:=congrFun hBP .forwardCopy;change List.map id _=_ at H;rw [List.map_id] at H;exact H
      | _=>exact hBF _ (by intro j e;cases j <;> cases e)
    | incidence=>exact hBF _ (by intro j e;cases j <;> cases e)
  rw [hb] at hB
  have H:=ticks_join hA hB
  exact H
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
theorem encoded_source (order:List (Recount.Label R N Z)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (r:Finset (Fin C)):
    let src:=Recount.recountWire (Recount.sourceRequests order inc)
    let res:=Bitmap.mask r
    let out:=Recount.recountWire (Recount.sourceRequests order (PivotRestrictRequests.restrictIncidence inc r))
    ∃t≤5*src.length+4*C+12,Ticks (TM2.step machine) t (input src res)
      ⟨none,none,owners src res [] [] out⟩:=by
  intro src res out
  have hCopy:=encoded_copy src res
  obtain ⟨n,hn,hRun⟩:=PivotRestrictRequests.encoded_source order inc r
  obtain ⟨z,hZ,hP,hF⟩:=halt_to_next childLayout Phase.run (fun _=>.done)
    PivotRestrictRequests.machine machine (fun _=>rfl) hRun
    (b:=⟨some (.run .next),none,owners src res src res []⟩)
    ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  have he:z=owners src res [] [] out:=by
    funext k
    cases k with
    | child k=>have H:=congrFun hP k;change List.map id _=_ at H;rw [List.map_id] at H;cases k <;> exact H
    | _=>exact hF _ (by intro j e;cases e)
  rw [he] at hZ
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,none,owners src res [] [] out⟩:Cfg)
    ⟨none,none,owners src res [] [] out⟩:=ticks_one rfl
  refine ⟨3*src.length+4+3*res.length+4+n+1,?_,ticks_join (ticks_join hCopy hZ) hStop⟩
  have hLen:res.length=C:=by simp [res,Bitmap.mask]
  change n≤2*src.length+C+3 at hn
  omega
end SharpSparseBases.Algorithm.Binary.SampleRestrictedIncidence
