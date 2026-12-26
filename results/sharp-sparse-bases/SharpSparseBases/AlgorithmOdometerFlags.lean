module
public import SharpSparseBases.AlgorithmOdometerOrder
import Mathlib.Tactic

/-! Exact overflow flag sequence: every true transition precedes the single
final false flag. The physical loop therefore needs no supplied count. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Odometer

def flags : ℕ→List Digit→List Bool
  | 0,_=>[]
  | n+1,ds=>(nextDigits ds).1::flags n (nextDigits ds).2

theorem flags_add (m n : ℕ) (ds : List Digit) : flags (m+n) ds=flags m ds++flags n (advance m ds) := by
  induction m generalizing ds with
  | zero=>simp [flags,advance]
  | succ m ih=>rw [Nat.succ_add,flags,flags,advance,ih];rfl

theorem flags_digit_block (r u : ℕ) (ds : List Digit) :
    flags (r+1) ((r,u)::ds)=List.replicate r true++[(nextDigits ds).1] := by
  induction r generalizing u with
  | zero=>rfl
  | succ r ih=>rw [flags,nextDigits,ih,List.replicate_succ];rfl

theorem flags_digit_repeated (n c : ℕ) (ds : List Digit) :
    flags (n*(c+1)) ((c,0)::ds) =
      (flags n ds).flatMap (fun b=>List.replicate c true++[b]) := by
  induction n generalizing ds with
  | zero=>simp [flags]
  | succ n ih=>
    rw [Nat.succ_mul,Nat.add_comm,flags_add,flags_digit_block,advance_digit_block]
    simp only [Nat.add_zero,flags,List.flatMap_cons]
    rw [ih]

private theorem flags_true_blocks (n c : ℕ) :
    (List.replicate n true).flatMap (fun b=>List.replicate c true++[b])=
      List.replicate (n*(c+1)) true := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.replicate_succ,List.flatMap_cons,ih,←List.replicate_succ',
      ←List.replicate_add,Nat.succ_mul,Nat.add_comm]

theorem degrees_length_pos (caps : Degree) : 0<(degrees caps).length := by
  rw [degrees_length]
  induction caps with
  | nil=>simp
  | cons c cs ih=>simp at *

theorem flags_source_cycle (caps : Degree) :
    flags (degrees caps).length (initialDigits caps)=List.replicate ((degrees caps).length-1) true++[false] := by
  induction caps using List.reverseRecOn with
  | nil=>rfl
  | append_singleton caps c ih=>
    have hlen : (degrees (caps++[c])).length=(degrees caps).length*(c+1) := by
      simp [degrees_length,List.prod_append]
    rw [hlen]
    simp only [initialDigits,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons]
    rw [flags_digit_repeated]
    change (flags (degrees caps).length (initialDigits caps)).flatMap (fun b=>List.replicate c true++[b])=_
    rw [ih,List.flatMap_append,flags_true_blocks,List.flatMap_singleton,←List.append_assoc,←List.replicate_add]
    congr 2
    have hp:=degrees_length_pos caps
    obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [hd,Nat.succ_mul]
    simp

end SharpSparseBases.Algorithm.Binary.Odometer
