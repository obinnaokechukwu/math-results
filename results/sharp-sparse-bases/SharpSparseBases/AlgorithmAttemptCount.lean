module
public import SharpSparseBases.AlgorithmSourceCounts
import Mathlib.Tactic

/-! The threshold enumeration attempts every entry, including those whose
actual checkedCandidate returns none. This is a source list count, not a
machine cost for evaluating a candidate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

def thresholdAttempts (r mult:ℕ) : List (ℕ×ℕ×ℕ) :=
  (List.range r).flatMap fun l0=>
    let l:=l0+1
    (List.range (min l r-1)).flatMap fun k0=>
      let k:=k0+2
      (List.range (2*mult*k)).map fun t0=>(l,k,t0+1)

theorem thresholdAttempts_length (r mult:ℕ) (hm:mult≤r) :
    (thresholdAttempts r mult).length≤2*r^4 := by
  unfold thresholdAttempts
  apply (flatMap_length_bound _ _ (r*(2*r^2)) ?_).trans
  · simp;ring_nf;exact le_rfl
  · intro l hl
    apply (flatMap_length_bound _ _ (2*r^2) ?_).trans
    · simp only [List.length_range]
      exact Nat.mul_le_mul_right _ (by omega)
    · intro k hk
      have hk':k+2≤r:=by have :=List.mem_range.mp hk;omega
      simp only [List.length_map,List.length_range,pow_two]
      nlinarith [Nat.mul_le_mul hm hk']

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
  [∀i,Nonempty (Z i)]

/-- This is the literal same precomputation and two early skips as the
executed sampledLengthsTrial function, with attempted threshold numbers
recorded rather than filtered by success. -/
def actualSampleAttempts (order:∀i,List (Z i)) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A v:ℕ)
    (remaining:Finset (Fin C)) (b:Fin d→ℕ) : List (ℕ×ℕ×ℕ) :=
  let r:=remaining.card
  let F:=dyadicClass (restrictRemaining E remaining) v
  let mult:=2^v
  let P:=32*A*(v+1)^2
  let T:=r*∏i,b i
  let T0:=T/(mult*P)
  let a:=8*(d+2)
  let B:ℚ:=((T/(2*ceilRoot (4*(d+2)) globalN):ℕ):ℚ)^a
  if F=∅ ∨ T0=0 then [] else
    let g:=gridChoose (fun s=>order s.1) (slotsOrder b) F fullGridSupport
      (fullGridSeed (fun i _=>seed i)) a B ((R:ℚ)*T)
    let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    if goodRows S T0=∅ then [] else thresholdAttempts r mult

omit [∀i,Nonempty (Z i)] in
theorem actualSampleAttempts_length (order:∀i,List (Z i)) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A v:ℕ)
    (remaining:Finset (Fin C)) (b:Fin d→ℕ) :
    (actualSampleAttempts order seed E globalN A v remaining b).length≤2*remaining.card^4 := by
  unfold actualSampleAttempts
  dsimp only
  split
  · simp
  rename_i hclass
  have hne:(dyadicClass (restrictRemaining E remaining) v).Nonempty:=by
    by_contra! h
    exact hclass (Or.inl h)
  split
  · simp
  · exact thresholdAttempts_length _ _ (class_exponent_le_current E remaining hne)

omit [∀i,Nonempty (Z i)] in
theorem sampledLengthsTrial_attempts_bound (order:∀i,List (Z i)) (horder:∀i z,z∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A v:ℕ)
    (remaining:Finset (Fin C)) (b:Fin d→ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) :
    (sampledLengthsTrial order horder seed E globalN A v remaining b hN costMid costLast).length≤
      (actualSampleAttempts order seed E globalN A v remaining b).length := by
  unfold sampledLengthsTrial actualSampleAttempts
  dsimp only
  split
  · simp
  · split
    · simp
    · unfold thresholdAttempts
      simp only [List.length_flatMap]
      apply List.sum_le_sum
      intro l0 hl0
      apply List.sum_le_sum
      intro k0 hk0
      rw [List.length_map]
      exact List.length_filterMap_le _ _

omit [∀i,Nonempty (Z i)] in
theorem allSampleAttempts_bound (order:∀i,List (Z i)) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ)
    (remaining:Finset (Fin C)) :
    ((List.range (remaining.card+1)).flatMap fun v=>
      (lengthOrders d remaining.card).flatMap fun b=>actualSampleAttempts order seed E globalN A v remaining b).length≤
      (remaining.card+1)*remaining.card^d*(2*remaining.card^4) := by
  apply (flatMap_length_bound _ _ (remaining.card^d*(2*remaining.card^4)) ?_).trans
  · simp only [List.length_range];ring_nf;exact le_rfl
  · intro v hv
    apply (flatMap_length_bound _ _ (2*remaining.card^4) ?_).trans
    · rw [lengthOrders_length]
    · intro b hb
      exact actualSampleAttempts_length order seed E globalN A v remaining b

/-- Explicit pivot parameter list prior to any candidate success filter. -/
def pivotTrialKeys (order:∀i,List (Z i)) (r:ℕ) : List (ℕ×GridTuple Z×Fin R×ℕ) :=
  (List.range (r+1)).flatMap fun v=>
    (enumeratePi d Z order).flatMap fun z=>
    (List.ofFn fun p:Fin R=>p).flatMap fun p=>
    (List.range (R-1)).map fun s=>(v,z,p,s+1)

omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem pivotTrialKeys_length (order:∀i,List (Z i)) (r:ℕ):
    (pivotTrialKeys (R:=R) order r).length=(r+1)*((∏i,(order i).length)*(R*(R-1))) := by
  simp [pivotTrialKeys,List.length_flatMap,enumeratePi_length,List.map_ofFn,List.sum_ofFn,Finset.sum_const,
    List.sum_replicate,mul_assoc,mul_comm,mul_left_comm]

/-- Every raw single-cell trial parameter before checking nonempty marks. -/
def singleTrialKeys (order:∀i,List (Z i)) : List (GridCell (Fin R) (Fin N) Z) :=
  (List.ofFn fun x:Fin R=>x).flatMap fun x=>
    (enumeratePi d Z order).flatMap fun z=>
    (List.ofFn fun y:Fin N=>(x,z,y))

omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem singleTrialKeys_length (order:∀i,List (Z i)):
    (singleTrialKeys (R:=R) (N:=N) order).length=R*(∏i,(order i).length)*N := by
  simp [singleTrialKeys,List.length_flatMap,enumeratePi_length,List.map_ofFn,List.sum_ofFn,Finset.sum_const,
    mul_comm,mul_left_comm]

omit [∀i,Nonempty (Z i)] in
theorem sourceAttempt_count_bound (order:∀i,List (Z i)) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ)
    (remaining:Finset (Fin C)) :
    ((List.range (remaining.card+1)).flatMap fun v=>
      (lengthOrders d remaining.card).flatMap fun b=>actualSampleAttempts order seed E globalN A v remaining b).length+
      (pivotTrialKeys (R:=R) order remaining.card).length+
      (singleTrialKeys (R:=R) (N:=N) order).length≤sourceCandidateBound d R N remaining.card (∏i,(order i).length) := by
  rw [pivotTrialKeys_length,singleTrialKeys_length]
  exact Nat.add_le_add_right (Nat.add_le_add_right (allSampleAttempts_bound order seed E globalN A remaining) _) _

end SharpSparseBases.Algorithm
