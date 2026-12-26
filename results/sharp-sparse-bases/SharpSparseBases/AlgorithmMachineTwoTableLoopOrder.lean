module
public import SharpSparseBases.AlgorithmMachineTwoTableLoopSource
public import SharpSparseBases.AlgorithmMachineTwoScoreSource

/-! Every literal source target and row, or ordered row pair, is visited
exactly once by the physical odometer. Reversed stream order does not
change either signed score sum. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableLoopSource
open LocalOdometer (State iterate initialState capacity)
open TwoCountJobs TwoTableJob
open scoped BigOperators
variable {N R r p:ℕ} {Z:Fin 0→Type}

def count (pair:Bool) (R r:ℕ):ℕ:=capacity (initialState (rad pair R r))
theorem count_first (hR:0<R) (hr:0<r):count false R r=R*r:=by
  rw [count,LocalOdometer.initial_capacity _ (rad_pos false hR hr)]
  simp [rad,List.ofFn_succ]
theorem count_pair (hR:0<R) (hr:0<r):count true R r=R*R*r:=by
  rw [count,LocalOdometer.initial_capacity _ (rad_pos true hR hr)]
  simp [rad,List.ofFn_succ,Nat.mul_assoc]

def firstIndex (hR:0<R) (hr:0<r) (n:Fin (count false R r)):Fin r×Fin R :=
  (targetRank false hR hr n.val,xRank false hR hr n.val)
def pairIndex (hR:0<R) (hr:0<r) (n:Fin (count true R r)):Fin r×Fin R×Fin R :=
  (targetRank true hR hr n.val,xRank true hR hr n.val,yRank true hR hr n.val)

theorem first_surjective (hR:0<R) (hr:0<r):Function.Surjective (firstIndex hR hr):=by
  intro q;rcases q with ⟨c,x⟩
  let d:∀ i:Fin 3,Fin (rad false R r i):=fun i=>
    ⟨![x.val,0,c.val] i,by fin_cases i <;> simp [rad,x.isLt,c.isLt]⟩
  obtain ⟨n,hn,_⟩:=LocalOdometer.exhaustive_digits (rad false R r) (rad_pos false hR hr) d
  refine ⟨⟨n,hn.1⟩,?_⟩
  apply Prod.ext
  · apply Fin.ext;exact hn.2 2
  · apply Fin.ext;exact hn.2 0
theorem pair_surjective (hR:0<R) (hr:0<r):Function.Surjective (pairIndex hR hr):=by
  intro q;rcases q with ⟨c,x,y⟩
  let d:∀ i:Fin 3,Fin (rad true R r i):=fun i=>
    ⟨![y.val,x.val,c.val] i,by fin_cases i <;> simp [rad,y.isLt,x.isLt,c.isLt]⟩
  obtain ⟨n,hn,_⟩:=LocalOdometer.exhaustive_digits (rad true R r) (rad_pos true hR hr) d
  refine ⟨⟨n,hn.1⟩,?_⟩
  apply Prod.ext
  · apply Fin.ext;exact hn.2 2
  · apply Prod.ext
    · apply Fin.ext;exact hn.2 1
    · apply Fin.ext;exact hn.2 0
noncomputable def firstEquiv (hR:0<R) (hr:0<r):Fin (count false R r)≃(Fin r×Fin R):=
  Equiv.ofBijective (firstIndex hR hr) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨first_surjective hR hr,by simp [count_first hR hr,Nat.mul_comm]⟩)
noncomputable def pairEquiv (hR:0<R) (hr:0<r):Fin (count true R r)≃(Fin r×Fin R×Fin R):=
  Equiv.ofBijective (pairIndex hR hr) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨pair_surjective hR hr,by simp [count_pair hR hr,Nat.mul_comm]⟩)

def generatedJobs (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):List RawScoreLoop.Job :=
  (List.ofFn fun n:Fin (count pair R r)=>jobAt pair a B V l k weight T pre hR hr n.val).reverse
theorem accumulated_wire (f:ℕ→RawScoreLoop.Job) (n:ℕ) (out:List Bool):
    accumulate (fun j=>(f j).wire) n out=
      (List.ofFn fun j:Fin n=>f j.val).reverse.flatMap RawScoreLoop.Job.wire++out:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [accumulate,ih,List.ofFn_succ']
    simp [List.reverse_append,List.append_assoc]

private theorem flatten_sum {A:Type} (xs:List (List A)) (f:A→ℕ):
    (xs.flatten.map f).sum=(xs.map fun ys=>(ys.map f).sum).sum :=by
  induction xs <;> simp_all [List.sum_append]

theorem first_sums (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (f:RawScoreLoop.Job→ℕ):
    ((generatedJobs false true B V l k weight T pre hR hr).map f).sum=
      ((TwoScoreSource.firstJobs B V l k weight (occurrenceCount pre) (actualTwoRows T)).map f).sum :=by
  simp only [generatedJobs,List.map_reverse,List.sum_reverse,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  have h:=Fintype.sum_equiv (firstEquiv hR hr)
    (fun n=>f (jobAt false true B V l k weight T pre hR hr n.val))
    (fun q:Fin r×Fin R=>f (job B V l k weight true (occurrenceCount pre) (.first (columnKindOfRow (row T q.2) q.1))))
    (by intro n;rfl)
  rw [h,Fintype.sum_prod_type]
  simp [TwoScoreSource.firstJobs,actualTwoRows,List.map_flatten,List.map_ofFn,List.sum_ofFn,
    Function.comp_def]
  rfl

theorem pair_sums (a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (f:RawScoreLoop.Job→ℕ):
    ((generatedJobs true a B V l k weight T pre hR hr).map f).sum=
      ((TwoScoreSource.pairJobs B V l k weight a (occurrenceCount pre) (actualTwoPairs T)).map f).sum :=by
  simp only [generatedJobs,List.map_reverse,List.sum_reverse,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  have h:=Fintype.sum_equiv (pairEquiv hR hr)
    (fun n=>f (jobAt true a B V l k weight T pre hR hr n.val))
    (fun q:Fin r×Fin R×Fin R=>f (job B V l k weight a (occurrenceCount pre)
      (.pair (columnKindOfRow (row T q.2.1) q.1) (columnKindOfRow (row T q.2.2) q.1))))
    (by intro n;rfl)
  rw [h,Fintype.sum_prod_type]
  simp [TwoScoreSource.pairJobs,actualTwoPairs,List.map_ofFn,List.sum_ofFn,Fintype.sum_prod_type,
    Function.comp_def]
  rfl

theorem generated_valid (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ j,occurrenceCount pre j+l≤B)
    (hk:k≤B+1) (hV:width N B≤V) (hweight:weight<2^V):
    ∀ j∈generatedJobs pair a B V l k weight T pre hR hr,j.Valid [1]:=by
  intro j hj
  rw [generatedJobs,List.mem_reverse,List.mem_ofFn] at hj
  obtain ⟨n,rfl⟩:=hj
  exact valid_job B V l k weight a (occurrenceCount pre) (kindAt pair T hR hr n.val) hN hf hk hV hweight

theorem generated_stream (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool):
    actualJobs pair a B V l k weight T pre hR hr out (count pair R r) TwoFrameRearm.outBank=
      (generatedJobs pair a B V l k weight T pre hR hr).flatMap RawScoreLoop.Job.wire++out:=by
  rw [jobs_stream,accumulated_wire];rfl
end SharpSparseBases.Algorithm.Binary.TwoTableLoopSource
