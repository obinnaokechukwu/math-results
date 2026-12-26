module
public import SharpSparseBases.AlgorithmMachineOdometer
import Mathlib.Tactic

/-! Exact finite mixed-radix enumeration order for the physical odometer.
No key list is used to define the counter transition. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Odometer

def advance : ℕ→List Digit→List Digit
  | 0,ds=>ds
  | n+1,ds=>advance n (nextDigits ds).2

def trace : ℕ→List Digit→List (List Digit)
  | 0,_=>[]
  | n+1,ds=>ds::trace n (nextDigits ds).2

theorem advance_add (m n : ℕ) (ds : List Digit) : advance (m+n) ds=advance n (advance m ds) := by
  induction m generalizing ds with
  | zero=>simp [advance]
  | succ m ih=>rw [Nat.succ_add,advance,advance,ih]

theorem trace_add (m n : ℕ) (ds : List Digit) : trace (m+n) ds=trace m ds++trace n (advance m ds) := by
  induction m generalizing ds with
  | zero=>simp [advance,trace]
  | succ m ih=>rw [Nat.succ_add,trace,trace,advance,ih];rfl

theorem advance_digit_block (r u : ℕ) (ds : List Digit) :
    advance (r+1) ((r,u)::ds)=(r+u,0)::(nextDigits ds).2 := by
  induction r generalizing u with
  | zero=>simp [advance,nextDigits]
  | succ r ih=>rw [show r+1+1=(r+1)+1 by omega,advance,nextDigits,ih];congr 2; omega

theorem trace_digit_block (r u : ℕ) (ds : List Digit) :
    trace (r+1) ((r,u)::ds)=(List.range (r+1)).map (fun i=>(r-i,u+i)::ds) := by
  induction r generalizing u with
  | zero=>simp [trace]
  | succ r ih=>
    rw [trace,nextDigits,ih,@List.range_succ_eq_map (r+1)]
    simp only [List.map_cons,List.map_map,Nat.sub_zero,Nat.add_zero,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i _
    congr 2 <;> omega

theorem trace_digit_repeated (n c : ℕ) (ds : List Digit) :
    trace (n*(c+1)) ((c,0)::ds) =
      (trace n ds).flatMap (fun tail=>(List.range (c+1)).map fun i=>(c-i,i)::tail) := by
  induction n generalizing ds with
  | zero=>simp [trace]
  | succ n ih=>
    rw [Nat.succ_mul,Nat.add_comm,trace_add,trace_digit_block,advance_digit_block]
    simp only [Nat.add_zero,zero_add,trace,List.flatMap_cons]
    rw [ih]

theorem advance_digit_repeated (n c : ℕ) (ds : List Digit) :
    advance (n*(c+1)) ((c,0)::ds)=(c,0)::advance n ds := by
  induction n generalizing ds with
  | zero=>simp [advance]
  | succ n ih=>
    rw [Nat.succ_mul,Nat.add_comm,advance_add,advance_digit_block]
    simp only [Nat.add_zero]
    rw [ih,advance]

theorem degrees_append_single (caps : Degree) (c : ℕ) :
    degrees (caps++[c])=(degrees caps).flatMap (fun q=>(List.range (c+1)).map fun i=>q++[i]) := by
  induction caps with
  | nil=>
    simp [degrees]
    induction List.range (c+1) with
    | nil=>rfl
    | cons i is ih=>simp [ih]
  | cons a as ih=>
    simp only [List.cons_append,degrees,ih,List.map_flatMap,List.flatMap_assoc]
    apply List.flatMap_congr
    intro i _
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro q _
    simp [List.map_map,Function.comp_def]

theorem trace_source_order (caps : Degree) :
    (trace (degrees caps).length (initialDigits caps)).map currentDegree=degrees caps := by
  induction caps using List.reverseRecOn with
  | nil=>rfl
  | append_singleton caps c ih=>
    have hlen : (degrees (caps++[c])).length=(degrees caps).length*(c+1) := by
      simp [degrees_length,List.prod_append]
    rw [hlen]
    simp only [initialDigits,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons]
    rw [trace_digit_repeated,List.map_flatMap]
    simp only [List.map_map,Function.comp_def,currentDegree,List.map_cons,List.reverse_cons]
    change List.flatMap (fun a=>List.map (fun x=>currentDegree a++[x]) (List.range (c+1))) (trace (degrees caps).length (initialDigits caps)) = _
    rw [←List.flatMap_map currentDegree (fun a=>List.map (fun x=>a++[x]) (List.range (c+1))),ih,degrees_append_single]

theorem advance_full_cycle (caps : Degree) :
    advance (degrees caps).length (initialDigits caps)=initialDigits caps := by
  induction caps using List.reverseRecOn with
  | nil=>rfl
  | append_singleton caps c ih=>
    have hlen : (degrees (caps++[c])).length=(degrees caps).length*(c+1) := by
      simp [degrees_length,List.prod_append]
    rw [hlen]
    simp only [initialDigits,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons]
    rw [advance_digit_repeated]
    exact congrArg ((c,0)::·) ih

end SharpSparseBases.Algorithm.Binary.Odometer
