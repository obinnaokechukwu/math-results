module
public import SharpSparseBases.AlgorithmMachineDescriptorHitLoop
public import SharpSparseBases.AlgorithmMachineDescriptorPairedLoop
import Mathlib.Tactic

/-! Exact descending physical index and prepended packet ordering.
Each family reads its generated reverse descriptor order and emits
the canonical increasing numerical source indices. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorIndexedJobs
open RawScoreLoop

def jobsFrom {α:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α)):
    ℕ→List (CoefficientTerm α)→List Job
  | _,[]=>[]
  | n,t::ts=>sourceJob b T W M V pre ss t n::jobsFrom b T W M V pre ss (n+1) ts
theorem length_eq {α:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α)) (n:ℕ) (ts:List (CoefficientTerm α)):
    (jobsFrom b T W M V pre ss n ts).length=ts.length:=by
  induction ts generalizing n with
  | nil=>rfl
  | cons t ts ih=>simp [jobsFrom,ih]
theorem append_eq {α:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α)) (n:ℕ) (xs ys:List (CoefficientTerm α)):
    jobsFrom b T W M V pre ss n (xs++ys)=jobsFrom b T W M V pre ss n xs++jobsFrom b T W M V pre ss (n+xs.length) ys:=by
  induction xs generalizing n with
  | nil=>simp [jobsFrom]
  | cons t xs ih=>simp [jobsFrom,ih,Nat.add_assoc,Nat.add_comm]
theorem get_eq {α:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α)) (n:ℕ) (ts:List (CoefficientTerm α))
    (i:ℕ) (hi:i<ts.length):
    (jobsFrom b T W M V pre ss n ts)[i]'(by rw [length_eq];exact hi)=sourceJob b T W M V pre ss ts[i] (n+i):=by
  induction ts generalizing n i with
  | nil=>simp at hi
  | cons t ts ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      have h:=ih (n+1) i (by simp at hi;omega)
      simpa [jobsFrom,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
theorem sourceJobs_eq {α:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α)) (ts:List (CoefficientTerm α)):
    sourceJobs b T W M V pre ss ts=jobsFrom b T W M V pre ss 0 ts:=by
  apply List.ext_getElem (by simp [sourceJobs,length_eq])
  intro i hi hj
  have hi':i<ts.length:=by simpa [sourceJobs] using hi
  simp only [sourceJobs,List.getElem_ofFn]
  rw [get_eq _ _ _ _ _ _ _ _ _ _ hi',Nat.zero_add];rfl

/-- Generic prepend traversal, using exact absolute indices, for any
actual source descriptor list. -/
def emitRev {α D:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α)) (term:D→CoefficientTerm α):
    List D→ℕ→List Bool→List Bool
  | [],_,wire=>wire
  | d::ds,idx,wire=>emitRev b T W M V pre ss term ds (idx-1) ((sourceJob b T W M V pre ss (term d) idx).wire++wire)
theorem emitRev_eq {α D:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α)) (term:D→CoefficientTerm α)
    (xs:List D) (off:ℕ) (wire:List Bool):
    emitRev b T W M V pre ss term xs (off+xs.length-1) wire=
      (jobsFrom b T W M V pre ss off (xs.reverse.map term)).flatMap Job.wire++wire:=by
  induction xs generalizing off wire with
  | nil=>rfl
  | cons d ds ih=>
    have he:off+(d::ds).length-1=off+ds.length:=by simp
    rw [he,emitRev,ih,List.reverse_cons,List.map_append,List.map_singleton,append_eq,List.flatMap_append]
    simp [jobsFrom,List.length_map,List.length_reverse,List.append_assoc]
theorem hit_emit_eq {R N B:ℕ} (I:Fin R→Finset (Fin N)) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N)) (V:ℕ)
    (xs:List (Fin R)) (idx:ℕ) (wire:List Bool):
    DescriptorHitLoop.emit I k u pre V xs idx wire=
      emitRev (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) (fun x=>hitScoreTerm (I x) k u) xs idx wire:=by
  induction xs generalizing idx wire with
  | nil=>rfl
  | cons x xs ih=>simp [DescriptorHitLoop.emit,DescriptorHitLoop.hitJob,emitRev,ih]
theorem paired_emit_eq {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (k:ℕ) (u:ℚ)
    (pre:List (ColumnToken B N)) (V:ℕ) (xs:List (DescriptorPairedLoop.Triple R C)) (idx:ℕ) (wire:List Bool):
    DescriptorPairedLoop.emit I marks k u pre V xs idx wire=
      emitRev (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length)
        (fun p=>pairedScoreTerm (I p.2.1) (WeightedGreedy.markColumns (I p.2.1) (marks p.2.1) p.1)
          (I p.2.2) (WeightedGreedy.markColumns (I p.2.2) (marks p.2.2) p.1) k u) xs idx wire:=by
  induction xs generalizing idx wire with
  | nil=>rfl
  | cons x xs ih=>simp [DescriptorPairedLoop.emit,DescriptorPairedLoop.pairJob,emitRev,ih]
end SharpSparseBases.Algorithm.Binary.DescriptorIndexedJobs
