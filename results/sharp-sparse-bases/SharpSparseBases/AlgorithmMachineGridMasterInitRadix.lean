module
public import SharpSparseBases.AlgorithmMachineGridMasterInitialShape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open GridDynamicOwners GridJobs GridJobIteration GridSharedScore
inductive InputRad (d:ℕ) | row | last | count (i:Fin d)
deriving DecidableEq,Fintype,Repr
def radixValue {d:ℕ} (b:Fin d→ℕ) (R N:ℕ):InputRad d→ℕ
  | .row=>R | .last=>N | .count i=>b i
def pointInput (d:ℕ):Fin (d+1)→InputRad d:=Fin.lastCases .last .count
def blockInput (d P J:ℕ):Fin (P+J*(d+1))→InputRad d:=
  Fin.addCases (fun _=>.row) (fun k=>pointInput d (finProdFinEquiv.symm k).2)
def crossInput (d:ℕ):Fin (d+(d+1))→InputRad d:=Fin.addCases .count (pointInput d)
def crossBlockInput (d a:ℕ):Fin (2+a*(d+(d+1)))→InputRad d:=
  Fin.addCases (fun _=>.row) (fun k=>crossInput d (finProdFinEquiv.symm k).2)
def stageInput (d a:ℕ) (i:Fin (d+2)):Fin (stageM d a i)→InputRad d:=
  Fin.cases (motive:=fun i=>Fin (stageM d a i)→InputRad d) (blockInput d 1 1)
    (Fin.cases (motive:=fun j=>Fin (stageM d a j.succ)→InputRad d) (blockInput d 1 2) (fun _=>crossBlockInput d a)) i
theorem pointInput_exact {d:ℕ} (b:Fin d→ℕ) (R N:ℕ) (i:Fin (d+1)):
    radixValue b R N (pointInput d i)=pointRadix b N i:=by
  refine Fin.lastCases ?_ (fun i=>?_) i <;> simp [radixValue,pointInput,pointRadix]
theorem blockInput_exact {d:ℕ} (b:Fin d→ℕ) (R N P J:ℕ) (i:Fin (P+J*(d+1))):
    radixValue b R N (blockInput d P J i)=blockRadix b R N P J i:=by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i
  · simp [blockInput,blockRadix,radixValue]
  · simpa only [blockInput,blockRadix,Fin.addCases_right] using pointInput_exact b R N (finProdFinEquiv.symm i).2
theorem crossInput_exact {d:ℕ} (b:Fin d→ℕ) (R N:ℕ) (i:Fin (d+(d+1))):
    radixValue b R N (crossInput d i)=crossRadix b N i:=by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i
  · simp [crossInput,crossRadix,radixValue]
  · simpa only [crossInput,crossRadix,Fin.addCases_right] using pointInput_exact b R N i
theorem crossBlockInput_exact {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (2+a*(d+(d+1)))):
    radixValue b R N (crossBlockInput d a i)=rankedBlockRadix (crossRadix b N) R 2 a i:=by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i
  · simp [crossBlockInput,rankedBlockRadix,radixValue]
  · simpa only [crossBlockInput,rankedBlockRadix,Fin.addCases_right] using crossInput_exact b R N (finProdFinEquiv.symm i).2
theorem stageInput_exact {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (d+2)) (j:Fin (stageM d a i)):
    radixValue b R N (stageInput d a i j)=stageRadix b R N a i j:=by
  induction i using Fin.cases with
  | zero=>exact blockInput_exact b R N 1 1 j
  | succ i=>induction i using Fin.cases with
    | zero=>exact blockInput_exact b R N 1 2 j
    | succ i=>exact crossBlockInput_exact b R N a j
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
