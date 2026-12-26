module
public import SharpSparseBases.AlgorithmMachineGridRawAllTape
public import SharpSparseBases.AlgorithmMachineGridWithinAllSource
public import SharpSparseBases.AlgorithmMachineGridCrossAllSource
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace GridDynamicIterationDictionary
deriving instance Fintype for GridGeometryAlias.PrefixPhase
deriving instance Fintype for GridDynamicGeomLoop.PhaseN
deriving instance Fintype for GridDynamicCrossLoop.PhaseN
end GridDynamicIterationDictionary

open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker GridDynamicOwners
open CountedTapeShuttle (TapeCfg)

namespace GridJobIteration
theorem cycle_calls {d J P M:ℕ} (rt:Fin (J*K d)→Fin M) (hj:0<J) (geom:Bool)
    (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool) (p:Phase d J P M):
    stackCalls (cycleMachine rt hj geom pairs mode sign p)≤4:=by
  cases p with
  | job b p=>rw [cycleMachine,relocate_calls];exact job_score_calls rt hj geom pairs mode sign p
  | rearm b p=>rw [cycleMachine,relocate_calls];exact (rearm_calls p).trans (by decide)
  | advance b p=>rw [cycleMachine,relocate_calls];exact (LocalOdometer.stack_calls p).trans (by decide)
  | _=>simp [cycleMachine,stackCalls]
end GridJobIteration
namespace GridGeometryAlias
theorem prefix_calls {d J M:ℕ} {G P:Type} (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (child:P→TM2.Stmt (fun _ : G=>Bool) P Reg) (h:∀p,stackCalls (child p)≤4) (q:PrefixPhase P):
    stackCalls (prefixMachine (d:=d) (J:=J) which hinj child q)≤4:=by
  cases q with
  | run p=>rw [prefixMachine,relocate_calls];exact h p
  | done=>simp [prefixMachine,stackCalls]
end GridGeometryAlias
namespace GridDynamicGeomLoop
instance {d J P M:ℕ} {GP:Type}:Inhabited (Phase d J P M GP):=⟨.done false⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem stack_calls {d J M P:ℕ} {G GP:Type} (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (gm:GP→TM2.Stmt (fun _ : G=>Bool) GP Reg) (gs:GP) (hg:∀p,stackCalls (gm p)≤4)
    (rt:Fin (J*K d)→Fin M) (hj:0<J) (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool)
    (p:Phase d J P M GP):stackCalls (machine which hinj gm gs rt hj pairs mode sign p)≤4:=by
  cases p with
  | geom b q=>rw [machine,relocate_calls];exact GridGeometryAlias.prefix_calls _ _ _ hg q
  | work b flag q=>rw [machine,relocate_calls];exact GridJobIteration.cycle_calls rt hj flag pairs mode sign q
  | _=>simp [machine,stackCalls]
private theorem stmt_support {d J M P:ℕ} {G GP:Type} [Fintype GP] (q:Stmt d J P M G GP):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support {d J M P:ℕ} {G GP:Type} [DecidableEq G] [Fintype G] [Fintype GP] (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j) (gm:GP→TM2.Stmt (fun _ : G=>Bool) GP Reg) (gs:GP)
    (rt:Fin (J*K d)→Fin M) (hj:0<J) (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool):
    ∃ S,TM1.Supports (tr (machine which hinj gm gs rt hj pairs mode sign)) S:=by
  have h:TM2.Supports (machine which hinj gm gs rt hj pairs mode sign) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
theorem ordinary_run {d J M P:ℕ} {G GP:Type} [DecidableEq G] [Fintype G] [Fintype GP] (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j) (gm:GP→TM2.Stmt (fun _ : G=>Bool) GP Reg) (gs:GP) (hg:∀p,stackCalls (gm p)≤4)
    (rt:Fin (J*K d)→Fin M) (hj:0<J) (pairs:Fin P→GridPairLoop.Pair (L d J)) (mode:GridAtomScale.Mode) (sign:Bool)
    (a b:Cfg d J P M G GP) (n L T:ℕ) (h:Ticks (TM2.step (machine which hinj gm gs rt hj pairs mode sign)) n a b)
    (hn:n≤T) (hB:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet (Phase d J P M GP) Reg,∃ t≤GridJobIteration.tapeClock L T,TrCfg b z ∧
      Ticks (TM1.step (tr (machine which hinj gm gs rt hj pairs mode sign))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hB) _ 4 hB (stack_calls which hinj gm gs hg rt hj pairs mode sign)
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold GridJobIteration.tapeClock
  rw [Nat.mul_comm n 4]
  gcongr
end GridDynamicGeomLoop

namespace GridDynamicCrossLoop
instance {d a P:ℕ}:Inhabited (Phase d a P):=⟨.done false⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem distinct_calls {K P:ℕ} (pairs:Fin P→GridPairLoop.Pair K) (p:GridDistinctLoop.Phase P):
    stackCalls (GridDistinctLoop.machine pairs p)≤4:=by
  cases p with
  | test j ok q=>rw [GridDistinctLoop.machine,relocate_calls];exact (UnaryEqual.stack_calls q).trans (by decide)
  | done=>simp [GridDistinctLoop.machine,stackCalls]
theorem guard_calls (p:GridCrossMode.Phase):stackCalls (GridCrossMode.machine p)≤4:=by
  cases p with
  | eq p=>rw [GridCrossMode.machine,relocate_calls];exact (UnaryEqual.stack_calls p).trans (by decide)
  | zero e p=>rw [GridCrossMode.machine,relocate_calls];cases p <;> simp [GridZeroWord.machine,stackCalls]
  | done=>simp [GridCrossMode.machine,stackCalls]
theorem stack_calls {d a P:ℕ} (axis:Fin d) (hj:0<J a) (pairs:Fin P→GridPairLoop.Pair (L d (J a))) (p:Phase d a P):
    stackCalls (machine axis hj pairs p)≤4:=by
  cases p with
  | geom b q=>rw [machine,relocate_calls];exact GridGeometryAlias.prefix_calls _ _ _ (distinct_calls _) q
  | guard b geom q=>rw [machine,relocate_calls];exact guard_calls q
  | work b geom vanish q=>rw [machine,relocate_calls];exact GridJobIteration.cycle_calls _ _ _ _ _ _ q
  | _=>simp [machine,stackCalls]
private theorem stmt_support {d a P:ℕ} (q:Stmt d a P):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support {d a P:ℕ} (axis:Fin d) (hj:0<J a) (pairs:Fin P→GridPairLoop.Pair (L d (J a))):
    ∃ S,TM1.Supports (tr (machine axis hj pairs)) S:=by
  have h:TM2.Supports (machine axis hj pairs) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
theorem ordinary_run {d a P:ℕ} (axis:Fin d) (hj:0<J a) (pairs:Fin P→GridPairLoop.Pair (L d (J a)))
    (x y:Cfg d a P) (n L T:ℕ) (h:Ticks (TM2.step (machine axis hj pairs)) n x y) (hn:n≤T) (hB:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet (Phase d a P) Reg,∃ t≤GridJobIteration.tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr (machine axis hj pairs))) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hB) _ 4 hB (stack_calls axis hj pairs)
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold GridJobIteration.tapeClock
  rw [Nat.mul_comm n 4]
  gcongr
end GridDynamicCrossLoop
end
end SharpSparseBases.Algorithm.Binary
