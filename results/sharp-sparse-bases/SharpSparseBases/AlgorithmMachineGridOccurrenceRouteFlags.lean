module
public import SharpSparseBases.AlgorithmMachineGridOccurrenceSourcePlan
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open GridLocalPlan
universe u
variable {d a:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u} {S:GridSupports Z b}

def routeFromFlags (L J d:ℕ) (f:Fin L→Bool) (occ:Fin J→Fin d→Fin L):
    Fin (J*(d+2))→Fin (L+constCount L J) :=
  fun c=>let z:Fin J×Fin (d+2):=finProdFinEquiv.symm c
    let refs:=rowSource L J z.1::
      (List.ofFn (fun i:Fin d=>
        let j:=occ z.1 i
        if f j then Fin.natAdd L (Fin.castAdd (J*2) j) else Fin.castAdd (constCount L J) j) ++ [lastSource L J z.1])
    refs[z.2.val]'(by simp [refs];have:=z.2.isLt;omega)

theorem route_flags_exact {q:Job X Y b a} (p:OccPlan S q sizes):
    routeFromFlags (arity q*d) (arity q) d (fun i=>(p.fixed (finProdFinEquiv.symm i)).isSome)
      (fun j i=>finProdFinEquiv (j,i))=occRoute p:=by
  funext c
  unfold routeFromFlags occRoute
  have he (j:Fin (arity q)) (i:Fin d):
      (if (p.fixed (finProdFinEquiv.symm (finProdFinEquiv (j,i)))).isSome then
        Fin.natAdd (arity q*d) (Fin.castAdd (arity q*2) (finProdFinEquiv (j,i)))
      else Fin.castAdd (constCount (arity q*d) (arity q)) (finProdFinEquiv (j,i)))=occSlot p (j,i):=by
    unfold occSlot
    rw [Equiv.symm_apply_apply]
  simp only [occRefs]
  simp_rw [he]

end SharpSparseBases.Algorithm.Binary.GridJobs
