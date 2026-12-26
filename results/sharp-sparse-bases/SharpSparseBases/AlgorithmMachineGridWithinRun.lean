module
public import SharpSparseBases.AlgorithmMachineGridIterationRun
public import SharpSparseBases.AlgorithmMachineGridCursorJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 GridJobs GridDynamicOwners GridLocalPlan GridOnline
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

noncomputable def withinJobs (b:Fin d→ℕ) (R N a:ℕ) (hr:∀i,0<blockRadix b R N 1 2 i):List (Job (Fin R) (Fin N) b a):=
  List.ofFn (fun i=>.inr (.inl (withinCursor b R N hr i)))
noncomputable def withinState (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (hr:∀i,0<blockRadix b R N 1 2 i) (s:State) (i:ℕ):State:=
  (((withinJobs b R N a hr).take i).map (rawAtom F S base B RT)).foldl step s

omit [∀i,Fintype (Z i)] in
theorem withinState_next (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (hr:∀i,0<blockRadix b R N 1 2 i) (s:State)
    (i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2)))):
    step (withinState (a:=a) F S base B RT hr s i.val) (rawAtom (a:=a) F S base B RT (.inr (.inl (withinCursor b R N hr i))))=
      withinState (a:=a) F S base B RT hr s (i.val+1):=by
  unfold withinState
  have h:i.val<(withinJobs b R N a hr).length:=by simp [withinJobs]
  rw [List.take_succ_eq_append_getElem h,List.map_append,List.foldl_append]
  simp [withinJobs]

theorem withinJobs_length (hr:∀i,0<blockRadix b R N 1 2 i):
    (withinJobs b R N a hr).length=LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2)):=by
  simp [withinJobs]

-- All raw jobs have the same finite pair dictionary, independent of ranks.
theorem within_pairs_eq (q:WithinIndex (Fin R) (Fin N) b) (q':WithinIndex (Fin R) (Fin N) b):
    pairs (a:=a) (.inr (.inl q))=pairs (a:=a) (.inr (.inl q')):=rfl

end SharpSparseBases.Algorithm.Binary.GridJobIteration
