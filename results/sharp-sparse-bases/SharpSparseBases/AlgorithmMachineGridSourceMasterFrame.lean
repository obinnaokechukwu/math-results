module
public import SharpSparseBases.AlgorithmMachineGridSourceMaster
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open Turing ConditionalTM2 StackLinker GridDynamicOwners GridJobs GridLocalPlan GridOnline GridSharedScore
open GridJobIteration
def stageM (d a:ℕ):Fin (d+2)→ℕ:=
  Fin.cases (1+1*(d+1)) (Fin.cases (1+2*(d+1)) (fun _=>2+a*(d+(d+1))))
def stageRadix {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (d+2)):Fin (stageM d a i)→ℕ:=
  Fin.cases (motive:=fun i=>Fin (stageM d a i)→ℕ) (blockRadix b R N 1 1)
    (Fin.cases (motive:=fun j=>Fin (stageM d a j.succ)→ℕ) (blockRadix b R N 1 2)
      (fun _=>rankedBlockRadix (crossRadix b N) R 2 a)) i
def cap {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (d+2)):ℕ:=
  LocalOdometer.capacity (LocalOdometer.initialState (stageRadix b R N a i))
def stageFrame {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (d+2))
    (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool) (support:Fin d→List ℕ) (k:ℕ) (p:Bool):
    Banks d a i→List Bool:=
  let rr:=stageRadix b R N a
  Fin.cases (motive:=fun i=>Banks d a i→List Bool)
    (owners p (cycleOwners (J:=1) w B RT s rad data support (rr 0) k) (LocalOdometer.iterate (LocalOdometer.initialState (rr 0)) k).2)
    (Fin.cases (motive:=fun j=>Banks d a j.succ→List Bool)
      (GridGeometryAlias.owners
        (owners p (cycleOwners (J:=2) w B RT s rad data support (rr (0:Fin (d+1)).succ) k)
          (LocalOdometer.iterate (LocalOdometer.initialState (rr (0:Fin (d+1)).succ)) k).2)
        GridGeometryAlias.withinWhich (fun _=>[]))
      (fun j=>GridCrossGuardAlias.owners (GridGeometryAlias.owners
        (owners p (cycleOwners (J:=a*2) w B RT s rad data support (rr j.succ.succ) k)
          (LocalOdometer.iterate (LocalOdometer.initialState (rr j.succ.succ)) k).2)
        (GridGeometryAlias.crossWhich j) (fun _=>[])))) i
theorem shared_frame {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (d+2))
    (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool) (support:Fin d→List ℕ)
    (n:ℕ) (p q:Bool) (k:Banks d a i) (j:Shared d) (h:selectors i p k=some j):
    stageFrame b R N a i w B RT s rad data support n q k=sharedWords w B RT s rad data support (p ^^ q) j:=by
  induction i using Fin.cases with
  | zero=>
    change GridSharedScore.select p k=some j at h
    rw [←(select_spec p k j).mp h]
    exact cycle_home w B RT s rad data support _ n q p j
  | succ i=>induction i using Fin.cases with
    | zero=>
      change withinSelect p k=some j at h
      cases k with
      | inr k=>simp [withinSelect] at h
      | inl k=>
        change GridSharedScore.select p k=some j at h
        rw [←(select_spec p k j).mp h]
        exact cycle_home w B RT s rad data support _ n q p j
    | succ i=>
      change crossSelect p k=some j at h
      cases k with
      | inr k=>simp [crossSelect] at h
      | inl k=>cases k with
        | inr k=>simp [crossSelect] at h
        | inl k=>
          change GridSharedScore.select p k=some j at h
          rw [←(select_spec p k j).mp h]
          exact cycle_home w B RT s rad data support _ n q p j

end SharpSparseBases.Algorithm.Binary.GridSourceMaster
