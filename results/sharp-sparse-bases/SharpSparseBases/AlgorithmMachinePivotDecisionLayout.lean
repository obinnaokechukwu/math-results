module
public import SharpSparseBases.AlgorithmMachinePivotCoverageFromQueue
public import SharpSparseBases.AlgorithmMachinePivotHeadUnion
public import SharpSparseBases.AlgorithmMachinePivotQueueCount
public import SharpSparseBases.AlgorithmMachinePivotCostOperands
import Mathlib.Tactic
/-! Physical bank aliasing for one pivot decision. Only actual stack
instructions in the children modify the common owner words. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotDecisionLayout
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Cover:=PivotCoverageFromQueue.Bank
abbrev Cost:=PivotCostOperands.Bank
abbrev Head:=PivotHeadUnion.Bank
abbrev Count:=PivotQueueCount.Bank
abbrev Branch:=PivotBranch.Bank
inductive Bank | queue | quota | minus | oldU | newU | length | costAfter | scaledCost
  | cov (after:Bool) | count (b:Count) | cost (b:Cost) | cover (after:Bool) (b:Cover)
  | head (b:Head) | branch (b:Branch)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
inductive Phase | count (p:PivotQueueCount.Phase) | cost (p:PivotCostOperands.Phase)
  | cover (after:Bool) (p:PivotCoverageFromQueue.Phase) | head (p:PivotHeadUnion.Phase)
  | branch (p:PivotBranch.Phase) | resetCost | resetCover | done
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def coverQueue : Cover:=.power .original
def coverQuota : Cover:=.power (.miss (.wire (.word false)))
def coverMinus : Cover:=.power (.miss (.wire (.word true)))
def coverU : Cover:=.cover (.child (.cover (.read .data)))
def coverValue : Cover:=.cover (.child PivotCoverageLoop.totalSlot)
def countSlot : Count→Bank
  | .original=>.queue | .miss .word=>.length | b=>.count b
def costSlot : Cost→Bank
  | .inl .quota=>.quota | .inl .minus=>.minus | .inl .count=>.length
  | .inl .after=>.costAfter | .inl .scaled=>.scaledCost | b=>.cost b
def headSlot : Head→Bank
  | .parse .stream=>.queue | .original=>.oldU | .bitmap .out=>.newU | b=>.head b
def coverSlot (a:Bool) (b:Cover):Bank:=
  if b=coverQueue then .queue else if b=coverQuota then .quota else if b=coverMinus then .minus
  else if b=coverU then if a then .newU else .oldU
  else if b=coverValue then .cov a else .cover a b
def branchSlot : Branch→Bank
  | .ratio (.arg .a)=>.costAfter | .ratio (.arg .b)=>.cov true
  | .ratio (.arg .c)=>.scaledCost | .ratio (.arg .d)=>.cov false | b=>.branch b
def countInv : Bank→Count
  | .queue=>.original | .length=>.miss .word | .count b=>b | _=>.saved
def costInv : Bank→Cost
  | .quota=>.inl .quota | .minus=>.inl .minus | .length=>.inl .count
  | .costAfter=>.inl .after | .scaledCost=>.inl .scaled | .cost b=>b | _=>.inl .zero
def headInv : Bank→Head
  | .queue=>.parse .stream | .oldU=>.original | .newU=>.bitmap .out | .head b=>b | _=>.work
def coverInv : Bank→Cover
  | .queue=>coverQueue | .quota=>coverQuota | .minus=>coverMinus | .oldU|.newU=>coverU
  | .cov _=>coverValue | .cover _ b=>b | _=>.cover .seed
def branchInv : Bank→Branch
  | .costAfter=>.ratio (.arg .a) | .cov true=>.ratio (.arg .b)
  | .scaledCost=>.ratio (.arg .c) | .cov false=>.ratio (.arg .d) | .branch b=>b | _=>.saved
theorem count_inj:Function.Injective countSlot:=by
  apply Function.LeftInverse.injective (g:=countInv)
  intro k;cases k with | miss b=>cases b <;> rfl | _=>rfl
theorem cost_inj:Function.Injective costSlot:=by
  apply Function.LeftInverse.injective (g:=costInv)
  intro k;cases k with | inl b=>cases b <;> rfl | _=>rfl
theorem head_inj:Function.Injective headSlot:=by
  apply Function.LeftInverse.injective (g:=headInv)
  intro k;cases k with | parse b=>cases b <;> rfl | bitmap b=>cases b <;> rfl | _=>rfl
theorem cover_inj (a:Bool):Function.Injective (coverSlot a):=by
  apply Function.LeftInverse.injective (g:=coverInv)
  intro b
  by_cases h1:b=coverQueue
  · subst b;rfl
  · by_cases h2:b=coverQuota
    · subst b;rfl
    · by_cases h3:b=coverMinus
      · subst b;rfl
      · by_cases h4:b=coverU
        · subst b;cases a <;> rfl
        · by_cases h5:b=coverValue
          · subst b;rfl
          · simp [coverSlot,h1,h2,h3,h4,h5,coverInv]
theorem branch_inj:Function.Injective branchSlot:=by
  apply Function.LeftInverse.injective (g:=branchInv)
  intro k;cases k with
  | ratio b=>cases b with
    | arg x=>cases x <;> rfl
    | _=>rfl
  | _=>rfl
def layout {K:Type} (e:K↪Bank):Layout (fun _:K=>Bool) Alphabet:=⟨e,fun _=>Equiv.refl Bool⟩
def countLayout:=layout ⟨countSlot,count_inj⟩
def costLayout:=layout ⟨costSlot,cost_inj⟩
def headLayout:=layout ⟨headSlot,head_inj⟩
def coverLayout (a:Bool):=layout ⟨coverSlot a,cover_inj a⟩
def branchLayout:=layout ⟨branchSlot,branch_inj⟩
def coverNext (a:Bool):Phase:=if a then .branch (.positive (.scan false)) else .head .next
def machine:Phase→Stmt
  | .count p=>relocate countLayout Phase.count (fun _=>.resetCost) (PivotQueueCount.machine p)
  | .resetCost=>.load (fun _=>none) (.goto fun _=>.cost (.copy .base .take))
  | .cost p=>relocate costLayout Phase.cost (fun _=>.resetCover) (PivotCostOperands.machine false p)
  | .resetCover=>.load (fun _=>none) (.goto fun _=>.cover false (.power (.copy (.read false))))
  | .cover a p=>relocate (coverLayout a) (Phase.cover a) (fun _=>coverNext a) (PivotCoverageFromQueue.machine p)
  | .head p=>relocate headLayout Phase.head (fun _=>.cover true (.power (.copy (.read false)))) (PivotHeadUnion.machine p)
  | .branch p=>relocate branchLayout Phase.branch (fun _=>.done) (PivotBranch.machine p)
  | .done=>.halt
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | count p=>rw [machine,relocate_calls];exact PivotQueueCount.stack_calls p
  | cost p=>rw [machine,relocate_calls];exact (PivotCostOperands.stack_calls false p).trans (by decide)
  | cover a p=>rw [machine,relocate_calls];exact PivotCoverageFromQueue.stack_calls p
  | head p=>rw [machine,relocate_calls];exact (PivotHeadUnion.stack_calls p).trans (by decide)
  | branch p=>rw [machine,relocate_calls];exact (PivotBranch.stack_calls p).trans (by decide)
  | _=>decide
end SharpSparseBases.Algorithm.Binary.PivotDecisionLayout
