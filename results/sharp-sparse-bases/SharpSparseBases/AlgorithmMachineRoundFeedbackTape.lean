module
public import SharpSparseBases.AlgorithmMachineRoundFeedbackSource
public import SharpSparseBases.AlgorithmMachineClassRawTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace RoundFeedbackFiniteInstances
noncomputable section
deriving instance Fintype for RatioCompare.Phase
deriving instance Fintype for RatioPreserve.Phase
deriving instance Fintype for ChooseField.Phase
deriving instance Fintype for BestScan.Phase
deriving instance Fintype for TrialList.Phase
deriving instance Fintype for Round.Phase
deriving instance Fintype for DynamicRound.Phase
deriving instance Fintype for RoundFeedbackKernel.Phase
end
end RoundFeedbackFiniteInstances
namespace RoundFeedbackKernel
open Turing Turing.TM2to1 CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | seed side=>cases side <;> decide
  | run side q=>rw [machine,relocate_calls];exact DynamicRound.stack_calls q
  | drain side q=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls slots q).trans (by decide)
  | done side=>cases side <;> decide
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have H:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩
theorem input_bound (side:Bool) (w D:ℕ) (boxes:List (List Bool)) (current residual:List Bool)
    (weights:List ℕ) (requests:List Recount.Request) (h:∀b∈boxes,b.length=weights.length):
    Bounded (DynamicLoop.owners side (DynamicRound.base current [] (TrialList.queueWire boxes)
      (TrialEvaluate.staticWords w D weights requests residual)) [])
      (DynamicRound.inputSize w weights.length residual.length (Recount.recountWire requests).length
      (WeightScan.rawWeights w weights).length boxes.length current.length):=by
  let static:=TrialEvaluate.staticWords w D weights requests residual
  have hBase (b:DynamicRound.Bank):
      (DynamicRound.base current [] (TrialList.queueWire boxes) static b).length≤
        (DynamicRound.base current [false] (TrialList.queueWire boxes) static b).length:=by
    cases b with
    | list b=>cases b with
      | child b=>cases b with
        | build b=>cases b <;> simp [DynamicRound.base,TrialList.owners,TrialEvaluate.initialOwners]
        | _=>exact Nat.le_refl _
      | _=>exact Nat.le_refl _
    | _=>exact Nat.le_refl _
  intro k
  cases k with
  | inner k=>
    exact (hBase (DynamicLoop.swap side k)).trans (DynamicRound.input_bound w D boxes current residual weights requests h (DynamicLoop.swap side k))
  | _=>simp [DynamicLoop.owners]
def priceBound (u M K C I W B:ℕ):ℕ:=1+DynamicRound.limit u M K C I W B B K+(2*(2*u+1)+3)+1
def tapeClock (u M K C I W B:ℕ):ℕ:=
  let n:=priceBound u M K C I W B
  n*(1+4*(2*(DynamicRound.inputSize (2*u+1) K C I W B K+4*n)+3))
theorem clock_bound (u M D:ℕ) (current residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (B T:ℕ) (hK:current.length=weights.length) (hres:requests.length=residual.length) (hT:T≤B):
    1+DynamicRound.clock u M D current.length residual.length B T residual weights requests+(2*(2*u+1)+3)+1≤
      priceBound u M weights.length residual.length (Recount.recountWire requests).length
        (WeightScan.rawWeights (2*u+1) weights).length B:=by
  have hp:TrialList.oneClock (2*u+1) D weights.length residual weights requests≤
      1+4*weights.length+4+TrialEvaluate.limit (2*u+1) weights.length residual.length
        (Recount.recountWire requests).length (WeightScan.rawWeights (2*u+1) weights).length:=by
    unfold TrialList.oneClock;exact Nat.add_le_add_left (TrialEvaluate.clock_le (2*u+1) D weights.length weights requests residual hres) _
  have h1:=Nat.mul_le_mul_left B hp
  have h2:Round.roundClock u M T weights.length residual.length≤Round.roundClock u M B weights.length residual.length:=by
    unfold Round.roundClock BestScan.scanClock
    gcongr
  unfold priceBound DynamicRound.limit DynamicRound.clock TrialList.limit
  rw [hK]
  omega
theorem encoded_kernel_one_tape (side:Bool) (u M D:ℕ) (boxes:List (List Bool)) (current residual nextBox nextResidual:List Bool)
    (weights:List ℕ) (requests:List Recount.Request) (a:BestScan.Record) (n:ℕ)
    (h:∀b∈boxes,b.length=weights.length) (hK:current.length=weights.length)
    (hprice:n≤DynamicRound.limit u M weights.length residual.length (Recount.recountWire requests).length
      (WeightScan.rawWeights (2*u+1) weights).length boxes.length boxes.length current.length)
    (ht:Ticks (TM2.step DynamicRound.machine) n
      (DynamicRound.state (some (.evaluate .next)) none (DynamicRound.base current [false] (TrialList.queueWire boxes)
        (TrialEvaluate.staticWords (2*u+1) D weights requests residual)))
      (DynamicRound.state none none (DynamicRound.terminalOwners (2*u+1) a nextBox nextResidual
        (TrialEvaluate.staticWords (2*u+1) D weights requests residual)))) :
    let K:=weights.length
    let C:=residual.length
    let I:=(Recount.recountWire requests).length
    let W:=(WeightScan.rawWeights (2*u+1) weights).length
    let B:=boxes.length
    let static:=TrialEvaluate.staticWords (2*u+1) D weights requests residual
    let start:=cfg (some (.seed side)) none (DynamicLoop.owners side (DynamicRound.base current [] (TrialList.queueWire boxes) static) [])
    let last:=cfg none none (DynamicLoop.owners (!side) (DynamicRound.base nextBox [] [] (Function.update static .residual nextResidual)) [])
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤tapeClock u M K C I W B,
      TrCfg last z ∧ Ticks (TM1.step (tr machine)) t (packedTape (DynamicRound.inputSize (2*u+1) K C I W B K) start) z:=by
  intro K C I W B static start last
  have hT:=encoded_kernel side n (2*u+1) current (TrialList.queueWire boxes) nextBox nextResidual static a ht
  have hb:=input_bound side (2*u+1) D boxes current residual weights requests h
  rw [hK] at hb hprice
  change n≤DynamicRound.limit u M K C I W B B K at hprice
  have hN:1+n+(2*(2*u+1)+3)+1≤priceBound u M K C I W B:=by unfold priceBound;omega
  obtain ⟨z,t,ht',hrel,hRun⟩:=translate_run machine hT (packedTape_related _ _ hb) _ 4 hb stack_calls
  refine ⟨z,t,ht'.trans ?_,hrel,hRun⟩
  dsimp [tapeClock]
  rw [Nat.mul_comm (1+n+(2*(2*u+1)+3)+1) 4]
  gcongr
end RoundFeedbackKernel
end SharpSparseBases.Algorithm.Binary
