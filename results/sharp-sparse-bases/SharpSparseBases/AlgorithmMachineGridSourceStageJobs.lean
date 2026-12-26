module
public import SharpSparseBases.AlgorithmMachineGridSourceMasterFrame
public import SharpSparseBases.AlgorithmMachineGridAllJobs
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open GridJobs GridOnline GridDynamicOwners GridJobIteration
variable {d a R N:ℕ} {b:Fin d→ℕ}
noncomputable def stageJobs (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin (d+2)):
    List (Job (Fin R) (Fin N) b a):=
  Fin.cases (rawJobs b R N a hr) (Fin.cases (withinJobs b R N a hw) (fun j=>crossJobs b R N a j hc)) i
theorem stage_length (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin (d+2)):
    (stageJobs hr hw hc i).length=cap b R N a i:=by
  induction i using Fin.cases with
  | zero=>exact rawJobs_length hr
  | succ i=>induction i using Fin.cases with
    | zero=>exact withinJobs_length hw
    | succ i=>exact crossJobs_length i hc
theorem stage_flatten (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):
    (List.ofFn (stageJobs hr hw hc)).flatten=allJobs b R N a hr hw hc:=by
  unfold allJobs
  rw [List.ofFn_succ,List.ofFn_succ]
  simp only [List.flatten_cons,List.append_assoc]
  congr 2
  rw [List.flatMap_def,List.map_ofFn]
  rfl
def prefixParity (caps:Fin (d+2)→ℕ) (i:ℕ):Bool:=
  ((List.ofFn (fun j=>parityAt (caps j))).take i).foldl (fun a b=>a ^^ b) false
theorem prefixParity_next (caps:Fin (d+2)→ℕ) (i:Fin (d+2)):
    prefixParity caps (i.val+1)=(prefixParity caps i.val ^^ parityAt (caps i)):=by
  unfold prefixParity
  rw [List.take_succ_eq_append_getElem (by simp only [List.length_ofFn];exact i.isLt),List.foldl_append]
  simp only [List.getElem_ofFn,List.foldl_cons,List.foldl_nil]
variable {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
noncomputable def prefixState (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (j:ℕ):State:=
  ((((List.ofFn (stageJobs hr hw hc)).take j).flatten).map (rawAtom F S base B RT)).foldl step zero
theorem prefixState_next (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin (d+2)):
    prefixState F S base B RT hr hw hc (i.val+1)=
      ((stageJobs hr hw hc i).map (rawAtom F S base B RT)).foldl step (prefixState F S base B RT hr hw hc i.val):=by
  unfold prefixState
  rw [List.take_succ_eq_append_getElem (by simp only [List.length_ofFn];exact i.isLt),List.flatten_append,List.map_append,List.foldl_append]
  simp only [List.getElem_ofFn,List.flatten_cons,List.flatten_nil,List.append_nil]
theorem prefixState_final (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):
    prefixState F S base B RT hr hw hc (d+2)=((allJobs b R N a hr hw hc).map (rawAtom F S base B RT)).foldl step zero:=by
  unfold prefixState
  rw [List.take_of_length_le (by simp),stage_flatten]
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
