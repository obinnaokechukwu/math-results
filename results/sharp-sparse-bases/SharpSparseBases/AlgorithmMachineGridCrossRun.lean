module
public import SharpSparseBases.AlgorithmMachineGridIterationRun
public import SharpSparseBases.AlgorithmMachineGridCursorJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open GridJobs GridOnline
variable {d a R N:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]

noncomputable def crossJobs (b:Fin d→ℕ) (R N a:ℕ) (axis:Fin d) (hr:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):List (Job (Fin R) (Fin N) b a):=
  List.ofFn (fun i=>let z:=crossCursor b R N a hr i; .inr (.inr (z.1,z.2.1,axis,z.2.2)))
noncomputable def crossState (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (axis:Fin d) (hr:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (s:State) (i:ℕ):State:=
  (((crossJobs b R N a axis hr).take i).map (rawAtom F S base B RT)).foldl step s

theorem crossState_next (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (axis:Fin d) (hr:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (s:State)
    (i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a)))):
    let z:=crossCursor b R N a hr i
    step (crossState (a:=a) F S base B RT axis hr s i.val) (rawAtom (a:=a) F S base B RT (.inr (.inr (z.1,z.2.1,axis,z.2.2))))=
      crossState (a:=a) F S base B RT axis hr s (i.val+1):=by
  dsimp only
  unfold crossState
  have h:i.val<(crossJobs b R N a axis hr).length:=by simp [crossJobs]
  rw [List.take_succ_eq_append_getElem h,List.map_append,List.foldl_append]
  simp [crossJobs]

theorem crossJobs_length (axis:Fin d) (hr:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):
    (crossJobs b R N a axis hr).length=LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a)):=by
  simp [crossJobs]

theorem cross_pairs_eq (q q':CrossJobIndex (Fin R) (Fin N) b a):
    pairs (.inr (.inr q))=pairs (.inr (.inr q')):=rfl

end SharpSparseBases.Algorithm.Binary.GridJobIteration
