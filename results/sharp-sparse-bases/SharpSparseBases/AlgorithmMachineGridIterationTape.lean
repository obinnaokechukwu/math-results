module
public import SharpSparseBases.AlgorithmMachineGridRawAllSource
public import SharpSparseBases.AlgorithmMachineGridIterationOccupancy
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace GridIterationDictionary
private def gridCode : GridWordMulAdd.Phase→ReverseMove.Phase ⊕ MulAdd.Phase ⊕ Unit
  | .rev p=>.inl p | .calcWord p=>.inr (.inl p) | .done=>.inr (.inr ())
private theorem gridInj:Function.Injective gridCode:=by intro a b h;cases a <;> cases b <;> simp_all [gridCode]
local instance : Finite GridWordMulAdd.Phase:=Finite.of_injective gridCode gridInj
local instance : Fintype GridWordMulAdd.Phase:=Fintype.ofFinite _
deriving instance Fintype for GridOnlineStep.Phase
deriving instance Fintype for GridAtomScale.Phase
deriving instance Fintype for GridOnlineRetire.Phase
deriving instance Fintype for GridScaleOnlineJoin.Phase
deriving instance Fintype for GridDynamicJob.Phase
deriving instance Fintype for GridRankRouteJoin.Phase
deriving instance Fintype for GridJobScoreJoin.Phase
deriving instance Fintype for GridJobRearm.PhaseN
deriving instance Fintype for GridJobIteration.PhaseN
end GridIterationDictionary

namespace GridJobIteration
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker GridDynamicOwners
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
instance {d J P M:ℕ}:Inhabited (Phase d J P M):=⟨.done false⟩
theorem grid_word_calls (p:GridWordMulAdd.Phase):stackCalls (GridWordMulAdd.machine p)≤3:=by
  cases p with
  | rev p=>rw [GridWordMulAdd.machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | calcWord p=>rw [GridWordMulAdd.machine,relocate_calls];exact MulAdd.stack_calls p
  | done=>simp [GridWordMulAdd.machine,stackCalls]
theorem online_calls (b:Bool) (p:GridOnlineStep.Phase):stackCalls (GridOnlineStep.machine b p)≤3:=by
  cases p with
  | copy k p=>rw [GridOnlineStep.machine,relocate_calls];exact CompactCopy.stack_calls p
  | mul k p=>rw [GridOnlineStep.machine,relocate_calls];exact grid_word_calls p
  | _=>simp [GridOnlineStep.machine,stackCalls]
theorem scale_calls (m:GridAtomScale.Mode) (p:GridAtomScale.Phase):stackCalls (GridAtomScale.machine m p)≤3:=by
  cases p with
  | copy b p=>rw [GridAtomScale.machine,relocate_calls];exact CompactCopy.stack_calls p
  | mul b p=>rw [GridAtomScale.machine,relocate_calls];exact grid_word_calls p
  | _=>simp [GridAtomScale.machine,stackCalls]
theorem retire_calls (b:Bool) (p:GridOnlineRetire.Phase):stackCalls (GridOnlineRetire.machine b p)≤3:=by
  cases p with
  | run p=>rw [GridOnlineRetire.machine,relocate_calls];exact online_calls b p
  | _=>simp [GridOnlineRetire.machine,stackCalls]
theorem scale_online_calls (m:GridAtomScale.Mode) (b:Bool) (p:GridScaleOnlineJoin.Phase):stackCalls (GridScaleOnlineJoin.machine m b p)≤3:=by
  cases p with
  | scale p=>rw [GridScaleOnlineJoin.machine,relocate_calls];exact scale_calls m p
  | fold p=>rw [GridScaleOnlineJoin.machine,relocate_calls];exact retire_calls b p
  | done=>simp [GridScaleOnlineJoin.machine,stackCalls]
theorem lookup_calls (p:GridSupportLookup.Phase):stackCalls (GridSupportLookup.machine p)≤3:=by
  cases p with
  | lookup p=>rw [GridSupportLookup.machine,relocate_calls];exact UnaryRecordLookup.stack_calls p
  | _=>simp [GridSupportLookup.machine,stackCalls]
theorem init_one_calls (p:GridSupportOccurrenceInit.Phase):stackCalls (GridSupportOccurrenceInit.machine p)≤3:=by
  cases p with
  | read p=>rw [GridSupportOccurrenceInit.machine,relocate_calls];exact lookup_calls p
  | copy p=>rw [GridSupportOccurrenceInit.machine,relocate_calls];exact CompactCopy.stack_calls p
  | _=>simp [GridSupportOccurrenceInit.machine,stackCalls]
theorem init_calls {D L:ℕ} (axis:Fin L→Fin D) (p:GridSupportInitLoop.Phase L):stackCalls (GridSupportInitLoop.machine axis p)≤3:=by
  cases p with
  | run j f p=>rw [GridSupportInitLoop.machine,relocate_calls];exact init_one_calls p
  | _=>simp [GridSupportInitLoop.machine,stackCalls]
theorem pair_check_calls (p:GridPairCheck.Phase):stackCalls (GridPairCheck.machine p)≤2:=by
  cases p with
  | cmp v p=>rw [GridPairCheck.machine,relocate_calls];exact UnaryEqual.stack_calls p
  | done=>simp [GridPairCheck.machine,stackCalls]
theorem pair_loop_calls {L P:ℕ} (pairs:Fin P→GridPairLoop.Pair L) (p:GridPairLoop.Phase P):stackCalls (GridPairLoop.machine pairs p)≤2:=by
  cases p with
  | test i b p=>rw [GridPairLoop.machine,relocate_calls];exact pair_check_calls p
  | _=>simp [GridPairLoop.machine,stackCalls]
theorem occurrence_step_calls {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (p:GridOccurrenceStep.Phase P J K):
    stackCalls (GridOccurrenceStep.machine hj hk route flag pairs p)≤4:=by
  cases p with
  | atom p=>rw [GridOccurrenceStep.machine,relocate_calls];exact LocalRoutedAtom.stack_calls hj hk route flag p
  | check b p=>rw [GridOccurrenceStep.machine,relocate_calls];exact (pair_loop_calls pairs p).trans (by decide)
  | count a b=>cases a <;> cases b <;> simp [GridOccurrenceStep.machine,stackCalls]
  | done=>simp [GridOccurrenceStep.machine,stackCalls]
theorem occurrence_loop_calls {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (p:GridOccurrenceLoop.Phase L P J K):
    stackCalls (GridOccurrenceLoop.machine hj hk route flag pairs p)≤4:=by
  cases p with
  | entry p=>rw [GridOccurrenceLoop.machine,relocate_calls];exact occurrence_step_calls hj hk route flag pairs p
  | advance p=>rw [GridOccurrenceLoop.machine,relocate_calls];exact (LocalOdometer.stack_calls p).trans (by decide)
  | after b=>cases b <;> simp [GridOccurrenceLoop.machine,stackCalls]
  | done=>simp [GridOccurrenceLoop.machine,stackCalls]
theorem occurrence_binary_calls {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (p:GridOccurrenceBinary.Phase L P J K):
    stackCalls (GridOccurrenceBinary.machine hj hk route flag pairs p)≤4:=by
  cases p with
  | loop p=>rw [GridOccurrenceBinary.machine,relocate_calls];exact occurrence_loop_calls hj hk route flag pairs p
  | convert b p=>rw [GridOccurrenceBinary.machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | done=>simp [GridOccurrenceBinary.machine,stackCalls]
theorem dynamic_calls {d J P:ℕ} (hj:0<J) (flag:Bool) (pairs:Fin P→GridPairLoop.Pair (L d J)) (p:GridDynamicJob.Phase d J P):
    stackCalls (GridDynamicJob.machine hj flag pairs p)≤4:=by
  cases p with
  | init p=>rw [GridDynamicJob.machine,relocate_calls];exact (init_calls _ p).trans (by decide)
  | parse p=>cases p <;> simp [GridDynamicJob.machine,relocate_calls,GridFlagParse.machine,stackCalls]
  | occ f p=>rw [GridDynamicJob.machine,relocate_calls];exact occurrence_binary_calls _ _ _ _ _ _
  | done=>simp [GridDynamicJob.machine,stackCalls]
theorem rank_route_calls {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (p:GridRankRouteJoin.Phase d J P):
    stackCalls (GridRankRouteJoin.machine rt hj flag pairs p)≤4:=by
  cases p with
  | route p=>rw [GridRankRouteJoin.machine,relocate_calls];exact (LocalRouteCopy.stack_calls rt p).trans (by decide)
  | job p=>rw [GridRankRouteJoin.machine,relocate_calls];exact dynamic_calls hj flag pairs p
  | done=>simp [GridRankRouteJoin.machine,stackCalls]
theorem job_score_calls {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool) (p:GridJobScoreJoin.Phase d J P):
    stackCalls (GridJobScoreJoin.machine rt hj geom pairs mode sign p)≤4:=by
  cases p with
  | job p=>rw [GridJobScoreJoin.machine,relocate_calls];exact rank_route_calls rt hj geom pairs p
  | score p=>rw [GridJobScoreJoin.machine,relocate_calls];exact (scale_online_calls mode sign p).trans (by decide)
  | done=>simp [GridJobScoreJoin.machine,stackCalls]
theorem rearm_calls {d J M:ℕ} (p:GridJobRearm.Phase d J M):
    stackCalls (GridJobRearm.machine p)≤3:=by
  cases p with
  | clear p=>rw [GridJobRearm.machine,relocate_calls];exact (FiniteDrain.stack_calls _ _).trans (by decide)
  | copy b p=>rw [GridJobRearm.machine,relocate_calls];exact CompactCopy.stack_calls p
  | done=>simp [GridJobRearm.machine,stackCalls]
theorem stack_calls {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool) (p:Phase d J P M):
    stackCalls (machine rt hj geom pairs mode sign p)≤4:=by
  cases p with
  | job b p=>rw [machine,relocate_calls];exact job_score_calls rt hj geom pairs mode sign p
  | rearm b p=>rw [machine,relocate_calls];exact (rearm_calls p).trans (by decide)
  | advance b p=>rw [machine,relocate_calls];exact (LocalOdometer.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]
private theorem stmt_support {d J P M:ℕ} (p:Stmt d J P M):TM2.SupportsStmt Finset.univ p:=by
  induction p with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool):
    ∃ S,TM1.Supports (tr (machine rt hj geom pairs mode sign)) S:=by
  have h:TM2.Supports (machine rt hj geom pairs mode sign) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+4*(2*(L+4*T)+3))
theorem ordinary_run {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool) (a b:Cfg d J P M) (n L T:ℕ)
    (h:Ticks (TM2.step (machine rt hj geom pairs mode sign)) n a b) (hn:n≤T) (hB:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet (Phase d J P M) Reg,∃ t≤tapeClock L T,TrCfg b z ∧
      Ticks (TM1.step (tr (machine rt hj geom pairs mode sign))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hB) _ 4 hB (stack_calls rt hj geom pairs mode sign)
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold tapeClock
  rw [Nat.mul_comm n 4]
  gcongr
end GridJobIteration
end
end SharpSparseBases.Algorithm.Binary
