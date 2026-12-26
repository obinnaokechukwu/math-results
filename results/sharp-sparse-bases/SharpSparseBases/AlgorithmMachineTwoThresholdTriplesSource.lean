module
public import SharpSparseBases.AlgorithmMachineTwoThresholdTriples
public import SharpSparseBases.AlgorithmTwoDirectTrials

/-! Literal direct H2 finite trial parameters, not the weighted
2*g*k threshold range. The actual nested machine computes every
1≤T≤k≤B≤r with k≥2, in the source enumeration order (reverse
record stream for subsequent prepend). -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoThresholdTriples
open SharpSparseBases.Algorithm
def tripleRecord (z:ℕ×ℕ×ℕ):List Bool:=record z.1 z.2.1 z.2.2
def tList (l k n t:ℕ):List (ℕ×ℕ×ℕ):=(List.range' t n).map (fun q=>(l,k,q))
def kList (l n k:ℕ):List (ℕ×ℕ×ℕ):=
  (List.range' k n).flatMap (fun q=>tList l q q 1)
def lList (n l:ℕ):List (ℕ×ℕ×ℕ):=
  (List.range' l n).flatMap (fun q=>kList q (q-1) 2)
def directAttempts (r:ℕ):List (ℕ×ℕ×ℕ):=lList r 1
theorem tCollect_fold (l k n t:ℕ) (tail:List Bool):
    tCollect l k n t tail=(tList l k n t).foldl (fun acc z=>tripleRecord z++acc) tail:=by
  induction n generalizing t tail with
  | zero=>rfl
  | succ n ih=>rw [tCollect,tList,List.range'_succ,List.map_cons,List.foldl_cons,←tList,←ih];rfl
theorem kCollect_fold (l mult n k:ℕ) (tail:List Bool):
    kCollect l mult n k tail=(kList l n k).foldl (fun acc z=>tripleRecord z++acc) tail:=by
  induction n generalizing k tail with
  | zero=>rfl
  | succ n ih=>rw [kCollect,kList,List.range'_succ,List.flatMap_cons,List.foldl_append,←kList,←tCollect_fold,←ih]
theorem lCollect_fold (mult n l:ℕ) (tail:List Bool):
    lCollect mult n l tail=(lList n l).foldl (fun acc z=>tripleRecord z++acc) tail:=by
  induction n generalizing l tail with
  | zero=>rfl
  | succ n ih=>rw [lCollect,lList,List.range'_succ,List.flatMap_cons,List.foldl_append,←lList,←kCollect_fold,←ih]
theorem fold_reverse (zs:List (ℕ×ℕ×ℕ)) (tail:List Bool):
    zs.foldl (fun acc z=>tripleRecord z++acc) tail=zs.reverse.flatMap tripleRecord++tail:=by
  induction zs generalizing tail with
  | nil=>rfl
  | cons z zs ih=>simp [List.foldl_cons,ih,List.reverse_cons,List.flatMap_append,List.append_assoc]
theorem attemptsWire_exact (r mult:ℕ):attemptsWire r mult=(directAttempts r).reverse.flatMap tripleRecord++[false]:=by
  rw [attemptsWire,lCollect_fold,fold_reverse,directAttempts]
theorem range'_map (a n:ℕ):List.range' a n=(List.range n).map (fun q=>q+a):=by
  apply List.ext_getElem
  · simp
  · intro j hj h'
    simp [Nat.add_comm]
theorem directAttempts_eq (r:ℕ):directAttempts r=
    (List.range r).flatMap fun b=>((List.range b).flatMap fun k=>
      (List.range (k+2)).map fun t=>(b+1,k+2,t+1)):=by
  unfold directAttempts lList
  rw [range'_map,List.flatMap_map]
  apply List.flatMap_congr
  intro b hb
  simp only [Nat.add_sub_cancel,kList]
  rw [range'_map,List.flatMap_map]
  congr 1
  funext k
  simp only [tList]
  rw [range'_map,List.map_map]
  rfl
theorem attempts_source {R r N:ℕ} (T:TwoTable R r N):
    (directAttempts r).filterMap (fun z=>directSampleTrial T z.2.1 z.1 z.2.2)=directSampleTrials T:=by
  rw [directAttempts_eq]
  unfold directSampleTrials
  rw [List.filterMap_flatMap]
  apply List.flatMap_congr
  intro b hb
  dsimp only
  rw [List.filterMap_flatMap,List.range_succ_eq_map,List.flatMap_cons]
  simp only [Nat.zero_add,show 0+1<2 by decide,ite_eq_left,List.nil_append]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro k hk
  simp only [Nat.succ_eq_add_one]
  have h:¬k+1+1<2:=by omega
  rw [ite_eq_right h,List.filterMap_map]
  rfl
open Turing ConditionalTM2
theorem encoded_source_attempts (r:ℕ):
    ∃m≤r*lClock (r+1) 0+2,Ticks (TM2.step machine) m
      (cfg (some .lNext) none r 0 0 1 2 1 0 0 [] [false])
      (cfg none none 0 0 0 (r+1) 2 1 0 0 [] ((directAttempts r).reverse.flatMap tripleRecord++[false])):=by
  rw [←attemptsWire_exact]
  exact encoded_attempts r 0
end SharpSparseBases.Algorithm.Binary.TwoThresholdTriples
