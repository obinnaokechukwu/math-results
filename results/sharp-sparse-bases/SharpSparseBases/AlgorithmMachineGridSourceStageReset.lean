module
public import SharpSparseBases.AlgorithmMachineGridSourceMasterFrame
public import SharpSparseBases.AlgorithmMachineGridCursorReset
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open GridJobs GridOnline GridDynamicOwners GridSharedScore GridJobIteration
theorem stage_pos {d a R N:ℕ} {b:Fin d→ℕ}
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin (d+2)) (j:Fin (stageM d a i)):
    0<stageRadix b R N a i j:=by
  induction i using Fin.cases with
  | zero=>exact hr j
  | succ i=>induction i using Fin.cases with
    | zero=>exact hw j
    | succ i=>exact hc j
theorem base_reset {d J M:ℕ} (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool) (support:Fin d→List ℕ)
    (r:Fin M→ℕ) (p:Bool) (hr:∀j,0<r j) (hc:0<LocalOdometer.capacity (LocalOdometer.initialState r)):
    let n:=LocalOdometer.capacity (LocalOdometer.initialState r)
    owners p (cycleOwners (J:=J) w B RT s rad data support r n) (LocalOdometer.iterate (LocalOdometer.initialState r) n).2=
      owners p (cycleOwners (J:=J) w B RT s rad data support r 0) (LocalOdometer.initialState r).2:=by
  dsimp only
  unfold cycleOwners
  rw [LocalOdometer.iterate_reset r hr hc]
  rfl

theorem stageFrame_reset {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (d+2))
    (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool) (support:Fin d→List ℕ)
    (p:Bool) (hr:∀j,0<stageRadix b R N a i j) (hc:0<cap b R N a i):
    stageFrame b R N a i w B RT s rad data support (cap b R N a i) p=
      stageFrame b R N a i w B RT s rad data support 0 p:=by
  induction i using Fin.cases with
  | zero=>exact base_reset (J:=1) w B RT s rad data support _ p hr hc
  | succ i=>induction i using Fin.cases with
    | zero=>exact (congrArg (fun x=>GridGeometryAlias.owners x GridGeometryAlias.withinWhich (fun _=>[])) (base_reset (J:=2) w B RT s rad data support _ p hr hc))
    | succ i=>exact (congrArg (fun x=>GridCrossGuardAlias.owners (GridGeometryAlias.owners x (GridGeometryAlias.crossWhich i) (fun _=>[]))) (base_reset (J:=a*2) w B RT s rad data support _ p hr hc))
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
