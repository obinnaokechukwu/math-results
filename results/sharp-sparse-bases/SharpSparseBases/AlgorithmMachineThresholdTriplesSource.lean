module
public import SharpSparseBases.AlgorithmMachineThresholdTriples
public import SharpSparseBases.AlgorithmAttemptCount
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ThresholdTriples
open SharpSparseBases.Algorithm

def tripleRecord (z:ℕ×ℕ×ℕ):List Bool:=record z.1 z.2.1 z.2.2
def tList (l k n t:ℕ):List (ℕ×ℕ×ℕ):=(List.range' t n).map (fun q=>(l,k,q))
def kList (l mult n k:ℕ):List (ℕ×ℕ×ℕ):=
  (List.range' k n).flatMap (fun q=>tList l q (2*q*mult) 1)
def lList (mult n l:ℕ):List (ℕ×ℕ×ℕ):=
  (List.range' l n).flatMap (fun q=>kList q mult (q-1) 2)

theorem tCollect_fold (l k n t:ℕ) (tail:List Bool):
    tCollect l k n t tail=(tList l k n t).foldl (fun acc z=>tripleRecord z++acc) tail:=by
  induction n generalizing t tail with
  | zero=>rfl
  | succ n ih=>rw [tCollect,tList,List.range'_succ,List.map_cons,List.foldl_cons,←tList,←ih];rfl

theorem kCollect_fold (l mult n k:ℕ) (tail:List Bool):
    kCollect l mult n k tail=(kList l mult n k).foldl (fun acc z=>tripleRecord z++acc) tail:=by
  induction n generalizing k tail with
  | zero=>rfl
  | succ n ih=>
    rw [kCollect,kList,List.range'_succ,List.flatMap_cons,List.foldl_append,←kList,←tCollect_fold,←ih]

theorem lCollect_fold (mult n l:ℕ) (tail:List Bool):
    lCollect mult n l tail=(lList mult n l).foldl (fun acc z=>tripleRecord z++acc) tail:=by
  induction n generalizing l tail with
  | zero=>rfl
  | succ n ih=>
    rw [lCollect,lList,List.range'_succ,List.flatMap_cons,List.foldl_append,←lList,←kCollect_fold,←ih]

theorem range'_map (a n:ℕ):List.range' a n=(List.range n).map (fun q=>q+a):=by
  apply List.ext_getElem
  · simp
  · intro j hj h'
    simp [Nat.add_comm]

theorem lList_eq_attempts (r mult:ℕ):lList mult r 1=thresholdAttempts r mult:=by
  unfold lList thresholdAttempts
  rw [range'_map,List.flatMap_map]
  apply List.flatMap_congr
  intro l hl
  have hL:l+1≤r:=by have H:=List.mem_range.mp hl;omega
  simp only [min_eq_left hL,kList]
  rw [range'_map,List.flatMap_map]
  congr 1
  funext k
  simp only [tList]
  rw [range'_map,List.map_map]
  have he:2*(k+2)*mult=2*mult*(k+2):=by ring
  rw [he]
  rfl

theorem fold_reverse (zs:List (ℕ×ℕ×ℕ)) (tail:List Bool):
    zs.foldl (fun acc z=>tripleRecord z++acc) tail=zs.reverse.flatMap tripleRecord++tail:=by
  induction zs generalizing tail with
  | nil=>rfl
  | cons z zs ih=>simp [List.foldl_cons,ih,List.reverse_cons,List.flatMap_append,List.append_assoc]

theorem attemptsWire_exact (r mult:ℕ):attemptsWire r mult=(thresholdAttempts r mult).reverse.flatMap tripleRecord++[false]:=by
  rw [attemptsWire,lCollect_fold,lList_eq_attempts,fold_reverse]

open Turing ConditionalTM2
theorem encoded_source_attempts (r mult:ℕ):
    ∃m≤r*lClock (r+1) mult+2,Ticks (TM2.step machine) m
      (cfg (some .lNext) none r 0 0 1 2 1 mult 0 [] [false])
      (cfg none none 0 0 0 (r+1) 2 1 mult 0 [] ((thresholdAttempts r mult).reverse.flatMap tripleRecord++[false])):=by
  rw [←attemptsWire_exact]
  exact encoded_attempts r mult

end SharpSparseBases.Algorithm.Binary.ThresholdTriples
