module
public import SharpSparseBases.AlgorithmMachineGridIterationRun
public import SharpSparseBases.AlgorithmMachineGridCursorJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 GridJobs GridDynamicOwners GridLocalPlan GridOnline
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

noncomputable def rawJobs (b:Fin d→ℕ) (R N a:ℕ) (hr:∀i,0<blockRadix b R N 1 1 i):List (Job (Fin R) (Fin N) b a):=
  List.ofFn (fun i=>.inl (rawCursor b R N hr i))
noncomputable def rawState (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (hr:∀i,0<blockRadix b R N 1 1 i) (s:State) (i:ℕ):State:=
  (((rawJobs b R N a hr).take i).map (rawAtom F S base B RT)).foldl step s

omit [∀i,Fintype (Z i)] in
theorem rawState_next (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (hr:∀i,0<blockRadix b R N 1 1 i) (s:State)
    (i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1)))):
    step (rawState (a:=a) F S base B RT hr s i.val) (rawAtom (a:=a) F S base B RT (.inl (rawCursor b R N hr i)))=
      rawState (a:=a) F S base B RT hr s (i.val+1):=by
  unfold rawState
  have h:i.val<(rawJobs b R N a hr).length:=by simp [rawJobs]
  rw [List.take_succ_eq_append_getElem h,List.map_append,List.foldl_append]
  simp [rawJobs]

theorem rawJobs_length (hr:∀i,0<blockRadix b R N 1 1 i):
    (rawJobs b R N a hr).length=LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1)):=by
  simp [rawJobs]

-- All raw jobs have the same finite pair dictionary, independent of ranks.
theorem raw_pairs_eq (q:RawIndex (Fin R) (Fin N) b) (q':RawIndex (Fin R) (Fin N) b):
    pairs (a:=a) (.inl q)=pairs (a:=a) (.inl q'):=rfl

end SharpSparseBases.Algorithm.Binary.GridJobIteration
