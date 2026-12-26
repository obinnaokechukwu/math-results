module
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesCandidateSource
public import SharpSparseBases.AlgorithmMachineDescriptorTupleTape
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace DescriptorRadixInit
deriving instance Fintype for Phase
end DescriptorRadixInit
namespace DescriptorRankStream
deriving instance Fintype for Phase
end DescriptorRankStream
namespace DescriptorRankConsumer
deriving instance Fintype for Phase
end DescriptorRankConsumer
namespace PenaltyEval
deriving instance Fintype for Phase
end PenaltyEval
namespace DescriptorDynamicWeight
deriving instance Fintype for Phase
end DescriptorDynamicWeight
namespace PenaltyTupleCore
deriving instance Fintype for Phase
end PenaltyTupleCore
namespace PenaltyTupleLoop
deriving instance Fintype for Phase
end PenaltyTupleLoop
namespace DescriptorFamilyLayout
deriving instance Fintype for Bank
end DescriptorFamilyLayout
namespace DescriptorFamilies
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
deriving instance Fintype for Phase
instance :Inhabited Phase:=⟨.done⟩
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open DescriptorFamilyLayout
theorem rank_init_calls {K:ℕ} (route:Fin K→Fin 4) (p:DescriptorRadixInit.Phase K):
    stackCalls (DescriptorRadixInit.machine route p)≤3:=by
  cases p with
  | copy p=>rw [DescriptorRadixInit.machine,relocate_calls];exact FiniteFanout.calls _ _ _ _
  | pop | done=>simp [DescriptorRadixInit.machine,stackCalls]
theorem rank_stream_calls {K:ℕ} (route:Fin K→Fin 4) (p:DescriptorRankStream.Phase K):
    stackCalls (DescriptorRankStream.machine route p)≤3:=by
  cases p with
  | init p=>rw [DescriptorRankStream.machine,relocate_calls];exact rank_init_calls route p
  | enumerate p=>rw [DescriptorRankStream.machine,relocate_calls];exact UnaryTupleLoop.stack_calls p
  | done=>simp [DescriptorRankStream.machine,stackCalls]
theorem rank_consumer_calls {K:ℕ} {B P:Type} [DecidableEq B] (stream:B) (route:Fin K→Fin 4) (start:P)
    (consume:P→TM2.Stmt (fun _:B=>Bool) P Register) (h:∀p,stackCalls (consume p)≤6)
    (p:DescriptorRankConsumer.Phase K P):
    stackCalls (DescriptorRankConsumer.machine stream route start consume p)≤6:=by
  cases p with
  | rank p=>rw [DescriptorRankConsumer.machine,relocate_calls];exact (rank_stream_calls route p).trans (by decide)
  | consume p=>rw [DescriptorRankConsumer.machine,relocate_calls];exact h p
  | done=>simp [DescriptorRankConsumer.machine,stackCalls]
theorem mark_penalty_calls (p:CellMarkPenalty.Phase):stackCalls (CellMarkPenalty.machine p)≤4:=by
  cases p with
  | read d p=>rw [CellMarkPenalty.machine,relocate_calls];exact MarkedRowRead.stack_calls p
  | test p=>rw [CellMarkPenalty.machine,relocate_calls];exact (PenaltyFlag.stack_calls p).trans (by decide)
  | done=>simp [CellMarkPenalty.machine,stackCalls]
theorem penalty_eval_calls (p:PenaltyEval.Phase):stackCalls (PenaltyEval.machine p)≤4:=by
  cases p with
  | setup p=>rw [PenaltyEval.machine,relocate_calls];exact (FiniteFanout.calls _ _ _ _).trans (by decide)
  | child p=>rw [PenaltyEval.machine,relocate_calls];exact mark_penalty_calls p
  | clear f p=>rw [PenaltyEval.machine,relocate_calls];exact (FiniteDrain.stack_calls _ _).trans (by decide)
  | _=>simp [PenaltyEval.machine,stackCalls]
theorem dynamic_weight_calls (nz jp jnz:Bool) (p:DescriptorDynamicWeight.Phase):stackCalls (DescriptorDynamicWeight.machine nz jp jnz p)≤4:=by
  cases p with
  | penalty p=>
    cases p <;> first | (rw [DescriptorDynamicWeight.machine,relocate_calls];exact penalty_eval_calls _) | simp [DescriptorDynamicWeight.machine,stackCalls]
    all_goals simp
  | weight p=>
    cases p <;> first | (rw [DescriptorDynamicWeight.machine,relocate_calls];exact (DescriptorWeightSelect.stack_calls _).trans (by decide)) | simp [DescriptorDynamicWeight.machine,stackCalls]
    all_goals simp
  | done=>simp [DescriptorDynamicWeight.machine,stackCalls]
theorem penalty_core_calls (nz jp jnz:Bool) (p:PenaltyTupleCore.Phase):stackCalls (PenaltyTupleCore.machine nz jp jnz p)≤6:=by
  cases p with
  | parse p=>rw [PenaltyTupleCore.machine,relocate_calls];exact (DescriptorTupleLoad.stack_calls _ _ _).trans (by decide)
  | weight p=>
    cases p <;> first | (rw [PenaltyTupleCore.machine,relocate_calls];exact (dynamic_weight_calls nz jp jnz _).trans (by decide)) | simp [PenaltyTupleCore.machine,stackCalls]
    all_goals simp
  | job s p=>rw [PenaltyTupleCore.machine,relocate_calls];exact DescriptorTupleEmit.stack_calls _ _ _ _ _
  | _=>simp [PenaltyTupleCore.machine,stackCalls]
theorem penalty_loop_calls (nz jp jnz:Bool) (p:PenaltyTupleLoop.Phase):stackCalls (PenaltyTupleLoop.machine nz jp jnz p)≤6:=by
  cases p with
  | cycle p=>rw [PenaltyTupleLoop.machine,relocate_calls];exact penalty_core_calls nz jp jnz p
  | _=>simp [PenaltyTupleLoop.machine,stackCalls]
theorem stack_calls (nz jp jnz ps hs:Bool) (p:Phase):stackCalls (machine nz jp jnz ps hs p)≤6:=by
  cases p with
  | pair p=>rw [machine,relocate_calls];exact rank_consumer_calls _ _ _ _ (DescriptorTupleLoop.stack_calls _ _ _ _) p
  | penalty p=>rw [machine,relocate_calls];exact rank_consumer_calls _ _ _ _ (penalty_loop_calls nz jp jnz) p
  | hit p=>rw [machine,relocate_calls];exact rank_consumer_calls _ _ _ _ (DescriptorTupleLoop.stack_calls _ _ _ _) p
  | done=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (nz jp jnz ps hs:Bool):∃ S,TM1.Supports (tr (machine nz jp jnz ps hs)) S:=by
  have h:TM2.Supports (machine nz jp jnz ps hs) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+6*(2*(L+6*T)+3))
theorem ordinary_run (nz jp jnz ps hs:Bool) (a b:Cfg) (n L T:ℕ)
    (h:Ticks (TM2.step (machine nz jp jnz ps hs)) n a b) (hn:n≤T) (hB:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤tapeClock L T, TrCfg b z ∧ Ticks (TM1.step (tr (machine nz jp jnz ps hs))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hB) _ 6 hB (stack_calls nz jp jnz ps hs)
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold tapeClock
  rw [Nat.mul_comm n 6]
  gcongr
end DescriptorFamilies
end
end SharpSparseBases.Algorithm.Binary
