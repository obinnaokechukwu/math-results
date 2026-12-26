module
public import SharpSparseBases.AlgorithmMachineClearedFeedback
public import SharpSparseBases.AlgorithmMachineRawRationalRoundWidth
import Mathlib.Tactic
/-! Physical raw→feedback aliases. Raw current/residual are the initial
ping-pong owners, alternate output owners are separate and chosen by
finite side flag. Real cleared weights, D, retained incidence and zero
words alias their actual raw output banks, never generated as constants.
The generated candidate queue is a separate physical owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RoundRawHandoff
open Turing StackLinker
variable {d:ℕ}
abbrev Bank (d:ℕ):=RawRationalGlobal.Bank d ⊕ DynamicLoop.Bank
def maskKey (d:ℕ):RawRationalGlobal.Bank d:=.ready (.raw (RawRationalInput.maskSlot .mask))
def slot:DynamicLoop.Bank→Bank d
  | .inner .current=>.inl (maskKey d)
  | .inner (.list (.child (.static f)))=>.inl (RawRationalGlobal.trialSlot true f)
  | k=>.inr k
def back:Bank d→DynamicLoop.Bank
  | .inr k=>k
  | .inl (.ready (.raw (.masks .mask)))=>.inner .current
  | .inl (.ready (.raw (.masks .residual)))=>.inner (.list (.child (.static .residual)))
  | .inl (.ready (.raw (.incidence (.thin .output))))=>.inner (.list (.child (.static .incidence)))
  | .inl (.ready (.cost .D))=>.inner (.list (.child (.static .D)))
  | .inl (.ready (.cost .weights))=>.inner (.list (.child (.static .weights)))
  | .inl (.ready (.cost .zeroNum))=>.inner (.list (.child (.static .zeroNum)))
  | .inl (.ready (.cost .zeroCount))=>.inner (.list (.child (.static .zeroCount)))
  | _=>.inner .current
theorem slot_inverse:Function.LeftInverse (back (d:=d)) slot:=by
  intro k
  cases k with
  | inner k=>cases k with
    | list k=>cases k with
      | child k=>cases k with
        | static f=>cases f <;> rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl
  | _=>rfl
def layout (d:ℕ):Layout DynamicLoop.Alphabet (fun _:Bank d=>Bool):=
  ⟨⟨slot,slot_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def currentKey (d:ℕ) (side:Bool):Bank d:=slot (.inner (DynamicLoop.swap side .current))
def residualKey (d:ℕ) (side:Bool):Bank d:=slot (.inner (DynamicLoop.swap side DynamicRound.residualBank))
def candidateKey (d:ℕ):Bank d:=slot (.inner (.list .queue))
theorem current_alternate (d:ℕ):currentKey d false≠currentKey d true:=by intro e;cases e
theorem residual_alternate (d:ℕ):residualKey d false≠residualKey d true:=by intro e;cases e
theorem static_cost_preserved (d:ℕ) (side:Bool) (f:TrialEvaluate.Field) (hf:f≠.residual):
    slot (d:=d) (.inner (DynamicLoop.swap side (.list (.child (.static f)))))=.inl (RawRationalGlobal.trialSlot true f):=by
  cases side <;> cases f <;> first | rfl | exact False.elim (hf rfl)
def scratchQueue (boxes:List (List Bool)):DynamicLoop.Bank→List Bool
  | .inner (.list .queue)=>TrialList.queueWire boxes
  | _=>[]
theorem initial_project (z:RawRationalGlobal.Bank d→List Bool) (scratch:DynamicLoop.Bank→List Bool)
    (current:List Bool) (boxes:List (List Bool)) (static:TrialEvaluate.Field→List Bool)
    (hcurrent:z (maskKey d)=current)
    (hstatic:∀f,z (RawRationalGlobal.trialSlot true f)=static f)
    (hscratch:scratch=scratchQueue boxes):
    project (layout d) (Sum.elim z scratch)=DynamicLoop.owners false
      (DynamicRound.base current [] (TrialList.queueWire boxes) static) []:=by
  subst scratch
  funext k;change List.map id _=_;rw [List.map_id]
  cases k with
  | inner k=>cases k with
    | current=>exact hcurrent
    | list k=>cases k with
      | child k=>cases k with
        | static f=>exact hstatic f
        | build k=>cases k <;> rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl
  | _=>rfl
end SharpSparseBases.Algorithm.Binary.RoundRawHandoff
