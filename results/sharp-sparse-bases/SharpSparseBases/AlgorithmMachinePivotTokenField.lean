module
public import SharpSparseBases.AlgorithmMachineInitialMaskField
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotTokenField
open Turing InitialMaskField
open ConditionalTM2 (Ticks ticks_join ticks_one)

theorem read_word (b:Bool) (xs saved mask tail:List Bool) (r:Register):
 Ticks (TM2.step (machine b)) (xs.length+1)
  (cfg (some (.read false)) r xs saved mask tail)
  (cfg (some .restore) none [] (xs.reverse++saved) (List.replicate xs.length b++mask) (List.replicate xs.length false++tail)):=by
 induction xs generalizing saved mask tail r with
 | nil=>exact ticks_one (readEnd b false saved mask tail r)
 | cons x xs ih=>
   have h:=ticks_join (ticks_one (readStep b false x xs saved mask tail r)) (ih (x::saved) (b::mask) (false::tail) (some x))
   have eq (v:Bool) (l:List Bool):List.replicate xs.length v++v::l=List.replicate (xs.length+1) v++l:=by rw [List.replicate_succ',List.append_assoc];rfl
   rw [eq b mask,eq false tail] at h
   simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
theorem restore_word (b:Bool) (xs saved mask tail:List Bool) (r:Register):
 Ticks (TM2.step (machine b)) (saved.length+1)
  (cfg (some .restore) r xs saved mask tail)
  (cfg (some .done) none (saved.reverse++xs) [] mask tail):=by
 induction saved generalizing xs r with
 | nil=>exact ticks_one (restoreEnd b xs mask tail r)
 | cons x saved ih=>
   simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using (ticks_join
     (ticks_one (restoreStep b x xs saved mask tail r)) (ih (x::xs) (some x)))
theorem encoded (b:Bool) (xs mask:List Bool):
 Ticks (TM2.step (machine b)) (2*xs.length+3)
  (cfg (some (.read true)) none xs [] mask [])
  (cfg none none xs [] (List.replicate xs.length b++mask) (List.replicate (xs.length-1) false)):=by
 cases xs with
 | nil=>
   have h:=ticks_join (ticks_join (ticks_one (readEnd b true [] mask [] none)) (ticks_one (restoreEnd b [] mask [] none))) (ticks_one (show TM2.step (machine b) (cfg (some .done) none [] [] mask [])=some (cfg none none [] [] mask []) from rfl))
   exact h
 | cons x xs=>
   have h1:=ticks_one (readStep b true x xs [] mask [] none)
   have h2:=read_word b xs [x] (b::mask) [] (some x)
   have h3:=restore_word b [] (xs.reverse++[x]) (List.replicate xs.length b++b::mask) (List.replicate xs.length false) none
   simp only [List.append_nil,List.length_reverse,List.length_append,List.length_singleton,List.reverse_append,List.reverse_reverse,List.reverse_singleton,List.singleton_append] at h2 h3
   have h4:TM2.step (machine b) (cfg (some .done) none (x::xs) [] (List.replicate xs.length b++b::mask) (List.replicate xs.length false))=
     some (cfg none none (x::xs) [] (List.replicate xs.length b++b::mask) (List.replicate xs.length false)):=rfl
   have h:=ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)
   have he:List.replicate xs.length b++b::mask=List.replicate (xs.length+1) b++mask:=by rw [List.replicate_succ',List.append_assoc];rfl
   rw [he] at h
   change Ticks (TM2.step (machine b)) (2*(xs.length+1)+3) _ _
   convert h using 1
   all_goals first | omega | simp
end SharpSparseBases.Algorithm.Binary.PivotTokenField
