module
public import SharpSparseBases.AlgorithmMachineWeightedTrialInventory
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixRepeatTape
public import SharpSparseBases.AlgorithmMachineUnaryHornerCircuitBound
public import SharpSparseBases.AlgorithmMachineWeightedScaleSource
public import SharpSparseBases.AlgorithmMachineWeightedRawAttemptSource
public import SharpSparseBases.AlgorithmMachineGreedyRowsTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
open Turing Turing.TM2to1 CountedStackCompiler StackLinker ConditionalTM2
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1000
namespace ScoreMagnitude
deriving instance Fintype for Phase
end ScoreMagnitude
namespace DescriptorInitialScoreLink
deriving instance Fintype for Phase
theorem stack_calls (gen:DescriptorFamilies.Phase→DescriptorFamilies.Stmt) (hgen:∀p,stackCalls (gen p)≤6) (p:Phase):stackCalls (machine gen p)≤6:=by
  cases p with
  | gen p=>rw [machine,relocate_calls];exact hgen p
  | den p=>rw [machine,relocate_calls];exact (OnesWire.stack_calls p).trans (by decide)
  | score p=>rw [machine,relocate_calls];exact (ScoreMagnitude.stack_calls p).trans (by decide)
  | done=>simp [machine,stackCalls]
end DescriptorInitialScoreLink
namespace DescriptorInitialPair
deriving instance Fintype for Phase
theorem stack_calls (jg kg:DescriptorFamilies.Phase→DescriptorFamilies.Stmt) (kp:SPhase)
    (hj:∀p,stackCalls (jg p)≤6) (hk:∀p,stackCalls (kg p)≤6) (p:Phase):stackCalls (machine jg kg kp p)≤6:=by
  cases p with
  | j p=>rw [machine,relocate_calls];exact DescriptorInitialScoreLink.stack_calls jg hj p
  | k b p=>rw [machine,relocate_calls];exact DescriptorInitialScoreLink.stack_calls kg hk p
  | scale b p=>rw [machine,relocate_calls];exact (WeightedScale.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]
end DescriptorInitialPair
namespace DescriptorInitialTerms
theorem k_calls (p:DescriptorFamilies.Phase):stackCalls (kMachine p)≤6:=by
  cases p with
  | pair p=>rw [kMachine,relocate_calls];exact DescriptorFamilies.rank_consumer_calls _ _ _ _ (DescriptorTupleLoop.stack_calls _ _ _ _) p
  | _=>simp [kMachine,stackCalls]
end DescriptorInitialTerms
namespace DescriptorInitialPreparedRun
deriving instance Fintype for Phase
theorem stack_calls (g k:ℕ) (p:Phase):stackCalls (machine g k p)≤6:=by
  cases p with
  | fan p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
  | pair p=>rw [machine,relocate_calls];exact DescriptorInitialPair.stack_calls _ _ _ (fun q=>DescriptorFamilies.stack_calls (decide (0<g*k)) true false true true q) DescriptorInitialTerms.k_calls p
  | done=>simp [machine,stackCalls]
end DescriptorInitialPreparedRun
namespace DescriptorPrefixPreparedRun
deriving instance Fintype for Phase
theorem stack_calls (nz jp jnz ps hs:Bool) (p:Phase):stackCalls (machine nz jp jnz ps hs p)≤6:=by
  cases p with
  | fan p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
  | «prefix» p=>rw [machine,relocate_calls];exact DescriptorPrefixRepeat.stack_calls _ _ _ _ _ p
  | done=>simp [machine,stackCalls]
end DescriptorPrefixPreparedRun
namespace DescriptorPrefixFlags
deriving instance Fintype for Phase
theorem stack_calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | scanJ b p=>rw [machine,relocate_calls];exact (WordNonzero.stack_calls p).trans (by decide)
  | scanCommon b c p=>rw [machine,relocate_calls];exact (WordNonzero.stack_calls p).trans (by decide)
  | «prefix» b c d p=>rw [machine,relocate_calls];exact DescriptorPrefixPreparedRun.stack_calls _ _ _ _ _ p
  | _=>simp [machine,stackCalls]
end DescriptorPrefixFlags
namespace DescriptorPrefixGuarded
deriving instance Fintype for Phase
theorem stack_calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | scanJ b p=>rw [machine,relocate_calls];exact (WordNonzero.stack_calls p).trans (by decide)
  | scanCommon b c p=>rw [machine,relocate_calls];exact (WordNonzero.stack_calls p).trans (by decide)
  | «prefix» b c d p=>
    rw [machine];split
    · rw [relocate_calls];exact DescriptorPrefixPreparedRun.stack_calls _ _ _ _ _ p
    · simp [stackCalls]
  | _=>simp [machine,stackCalls]
end DescriptorPrefixGuarded
namespace WeightedPrefixJoin
deriving instance Fintype for Bank
deriving instance Fintype for Phase
instance:Inhabited Phase:=⟨.done⟩
theorem stack_calls (g k:ℕ) (p:Phase):stackCalls (machine g k p)≤6:=by
  cases p with
  | initial p=>rw [machine,relocate_calls];exact DescriptorInitialPreparedRun.stack_calls _ _ p
  | «prefix» p=>rw [machine,relocate_calls];exact DescriptorPrefixFlags.stack_calls p
  | done=>simp [machine,stackCalls]
end WeightedPrefixJoin
namespace WeightedTrialPrefix
deriving instance Fintype for Phase
instance:Inhabited Phase:=⟨.done⟩
theorem stack_calls (g k:ℕ) (p:Phase):stackCalls (machine g k p)≤6:=by
  cases p with
  | initial p=>rw [machine,relocate_calls];exact DescriptorInitialPreparedRun.stack_calls _ _ p
  | «prefix» p=>rw [machine,relocate_calls];exact DescriptorPrefixGuarded.stack_calls p
  | done=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (g k:ℕ):∃ S,TM1.Supports (tr (machine g k)) S:=by
  have h:TM2.Supports (machine g k) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+6*(2*(L+6*T)+3))
theorem ordinary_run (g k:ℕ) (a b:Cfg) (n L T:ℕ) (h:Ticks (TM2.step (machine g k)) n a b) (hn:n≤T) (hB:Bounded a.stk L):
    ∃ z:TapeCfg WeightedPrefixJoin.Alphabet Phase WeightedPrefixJoin.Register,∃ t≤tapeClock L T,TrCfg b z ∧ Ticks (TM1.step (tr (machine g k))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hB) _ 6 hB (stack_calls g k)
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold tapeClock
  rw [Nat.mul_comm n 6]
  gcongr
end WeightedTrialPrefix
namespace WeightedTrialInventory
deriving instance Fintype for Bank
deriving instance Fintype for Phase
instance:Inhabited Phase:=⟨.done⟩
theorem gate_calls {S:ℕ} (route:Fin 3→Fin S) (dst:Fin S) (p:UnaryHornerGate.Phase):stackCalls (UnaryHornerGate.machine route dst p)≤4:=by
  cases p with
  | copy p=>rw [UnaryHornerGate.machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
  | «calc» p=>rw [UnaryHornerGate.machine,relocate_calls];exact (LocalUnaryAddress.stack_calls p).trans (by decide)
  | drain p=>rw [UnaryHornerGate.machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by decide)
  | done=>simp [UnaryHornerGate.machine,stackCalls]
theorem circuit_calls (p:UnaryHornerCircuit.Phase 30):stackCalls (UnaryHornerCircuit.machine DescriptorArithmeticCircuit.gates p)≤4:=by
  cases p with
  | gate i p=>rw [UnaryHornerCircuit.machine,relocate_calls];exact gate_calls _ _ p
  | done=>simp [UnaryHornerCircuit.machine,stackCalls]
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | ar p=>rw [machine,relocate_calls];exact circuit_calls p
  | ctx p=>rw [machine,relocate_calls];exact (DescriptorContextProvision.stack_calls p).trans (by decide)
  | scalar p=>rw [machine,relocate_calls];exact DescriptorScalarProvision.stack_calls p
  | _=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def priceP (U:ℕ):ℕ:=1+UnaryHornerCircuit.clock 30 U+
    DescriptorContextProvision.priceP (UnaryHornerCircuit.growth 30 U)+DescriptorScalarProvision.priceP (UnaryHornerCircuit.growth 30 U)+1
theorem price_bound (R C N B g k U:ℕ) (hR:R≤U) (hC:C≤U) (hN:N≤U) (hB:B≤U) (hg:g≤U) (hk:k≤U) (hU:1≤U):
    price R C N B g k≤priceP U:=by
  have hV:=DescriptorArithmeticCircuit.encoded_value_bound R C N B g k U hR hC hN hB hg hk hU
  have ha:=DescriptorArithmeticCircuit.encoded_price_bound R C N B g k U hR hC hN hB hg hk hU
  have hc:=DescriptorContextProvision.price_bound _ _ hV
  have hs:=DescriptorScalarProvision.price_bound _ _ hV
  dsimp only [price,priceP]
  change UnaryHornerCircuit.priceFrom DescriptorArithmeticCircuit.gates 0 (DescriptorArithmeticCircuit.seed R C N B g k)≤UnaryHornerCircuit.clock 30 U at ha
  change DescriptorContextProvision.price (DescriptorArithmeticCircuit.values R C N B g k)≤DescriptorContextProvision.priceP (UnaryHornerCircuit.growth 30 U) at hc
  change DescriptorScalarProvision.price (DescriptorArithmeticCircuit.values R C N B g k)≤DescriptorScalarProvision.priceP (UnaryHornerCircuit.growth 30 U) at hs
  omega
end WeightedTrialInventory

namespace GreedyBox
deriving instance Fintype for Phase
end GreedyBox
namespace WeightedGreedyPrepared
deriving instance Fintype for Phase
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | fan p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
  | greedy p=>rw [machine,relocate_calls];exact GreedyBox.stack_calls p
  | done=>simp [machine,stackCalls]
end WeightedGreedyPrepared
namespace WeightedTrialMask
deriving instance Fintype for Bank
deriving instance Fintype for Phase
theorem stack_calls (g k:ℕ) (p:Phase):stackCalls (machine g k p)≤6:=by
  cases p with
  | trial p=>rw [machine,relocate_calls];exact WeightedTrialPrefix.stack_calls _ _ p
  | greedy p=>rw [machine,relocate_calls];exact (WeightedGreedyPrepared.stack_calls p).trans (by decide)
  | branch b=>cases b <;> simp [machine,stackCalls]
  | done=>simp [machine,stackCalls]
end WeightedTrialMask
namespace WeightedTrialQueue
deriving instance Fintype for Bank
deriving instance Fintype for Phase
theorem stack_calls (g k:ℕ) (p:Phase):stackCalls (machine g k p)≤6:=by
  cases p with
  | trial p=>rw [machine,relocate_calls];exact WeightedTrialMask.stack_calls _ _ p
  | field p=>rw [machine,relocate_calls];exact (FieldEmit.stack_calls p).trans (by decide)
  | branch b=>cases b <;> simp [machine,stackCalls]
  | _=>simp [machine,stackCalls]
end WeightedTrialQueue
namespace WeightedRawAttempt
deriving instance Fintype for Bank
deriving instance Fintype for Phase
instance:Inhabited Phase:=⟨.done⟩
theorem stack_calls (g k:ℕ) (p:Phase):stackCalls (machine g k p)≤6:=by
  cases p with
  | inventory p=>rw [machine,relocate_calls];exact (WeightedTrialInventory.stack_calls p).trans (by decide)
  | queue p=>rw [machine,relocate_calls];exact WeightedTrialQueue.stack_calls _ _ p
  | done=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (g k:ℕ):∃ S,TM1.Supports (tr (machine g k)) S:=by
  have h:TM2.Supports (machine g k) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
end WeightedRawAttempt
end
end SharpSparseBases.Algorithm.Binary
