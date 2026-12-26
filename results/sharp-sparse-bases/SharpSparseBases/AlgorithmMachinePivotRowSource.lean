module
public import SharpSparseBases.AlgorithmMachinePivotRowLoop
public import SharpSparseBases.AlgorithmMachinePivotIntersectionSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRowLoop
open SharpSparseBases.Algorithm WeightedGreedy
open LocalGridLookup LocalGridMembership
open PivotIntersectionScan
open scoped BigOperators
variable {d R N:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
omit [∀i,DecidableEq (Z i)] in
theorem initial_digit_eq (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z):
    digitAt (Fin.last (d+1)) (baseDigits b rz z) 0=baseDigits b rz z:=by
  rw [←base_last b rz z]
  funext j;by_cases h:j=Fin.last (d+1) <;> simp [digitAt,Function.update,h]

theorem score_source (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p x:Fin R):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F) (dims d R N b)
    scoreAt 0 (Fin.last (d+1)) rad (baseDigits b rz z) p.val x.val N data=pivotIntersection F z p x:=by
  intro rad data
  unfold scoreAt
  rw [initial_digit_eq b rz z]
  apply count_eq_intersection 0 (Fin.last (d+1)) rad (baseDigits b rz z) (rowAt p.val x.val) data F z p x
  intro k hk side
  unfold PivotCellPair.valueAt
  have h:=exact_source_cell b rz F z p x k hk side
  change data[LocalDense.address (List.ofFn rad) (List.ofFn (PivotCellPair.queryDigits 0
    (advanceDigits (Fin.last (d+1)) (baseDigits b rz z) k) (rowAt p.val x.val) side))]?=some _ at h
  rw [h]
  rfl

theorem row_collect_source (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p:Fin R):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F) (dims d R N b)
    collect 0 (Fin.last (d+1)) rad (baseDigits b rz z) p.val N data R 0 [false]=
      ((List.ofFn fun x:Fin R=>List.replicate (pivotIntersection F z p x) true).reverse.flatMap
        (fun word=>true::FieldParse.wire word))++[false]:=by
  intro rad data
  rw [collect_eq,←List.range_eq_range']
  have hmap:(List.range R).map (fun j=>List.replicate (scoreAt 0 (Fin.last (d+1)) rad (baseDigits b rz z) p.val j N data) true)=
      List.ofFn (fun x:Fin R=>List.replicate (pivotIntersection F z p x) true):=by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      have hj:j<R:=by simpa using h2
      rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      exact congrArg (fun n=>List.replicate n true) (score_source b rz F z p ⟨j,hj⟩)
  have hfold (xs:List ℕ) (tail:List Bool):
      xs.foldl (fun acc j=>pushScore (scoreAt 0 (Fin.last (d+1)) rad (baseDigits b rz z) p.val j N data) acc) tail=
      (xs.map (fun j=>List.replicate (scoreAt 0 (Fin.last (d+1)) rad (baseDigits b rz z) p.val j N data) true)).reverse.flatMap
        (fun word=>true::FieldParse.wire word)++tail:=by
    induction xs generalizing tail with
    | nil=>rfl
    | cons j js ih=>
      rw [List.foldl_cons,ih]
      simp [pushScore,List.reverse_cons,List.flatMap_append,List.append_assoc]
  rw [hfold,hmap]


theorem source_lookup_clock (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p x:Fin R) (k:ℕ) (hk:k<N)
    (side:Bool) (U:ℕ) (hR:R≤U) (hN:N≤U) (hb:∀j,b j≤U):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F) (dims d R N b)
    let digit:=digitAt (Fin.last (d+1)) (baseDigits b rz z) k
    PivotCellPair.lookupClock 0 ⟨0,by omega⟩ rad digit (rowAt p.val x.val) side≤pairClockBound (d+2) U data.length:=by
  intro rad data digit
  have hRads:∀j,rad j≤U:=by
    intro j
    have h:rad j∈List.ofFn rad:=List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [show List.ofFn rad=dims d R N b from rad_list d R N b] at h
    simp [dims] at h
    rcases h with h|h|h
    · simpa [h] using hR
    · obtain ⟨j,hj⟩:=h;rw [←hj];exact hb j
    · simpa [h] using hN
  have hDigs:∀j,digit j≤U:=by
    intro j;have hbase:=base_le b rz z U hb j
    by_cases he:j=Fin.last (d+1)
    · simp [digit,digitAt,he];omega
    · simpa [digit,digitAt,Function.update,he] using hbase
  have hRow:rowAt p.val x.val side≤U:=by cases side <;> simp [rowAt] <;> omega
  have hlook:=exact_source_cell b rz F z p x k hk side
  have hD:advanceDigits (Fin.last (d+1)) (baseDigits b rz z) k=digit:=by
    unfold digit
    simp [advanceDigits,digitAt,base_last]
  rw [hD] at hlook
  change data[LocalDense.address (List.ofFn rad) (List.ofFn (PivotCellPair.queryDigits 0 digit (rowAt p.val x.val) side))]?=some _ at hlook
  have hQ:data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits 0 digit (rowAt p.val x.val) side))]?.isSome:=by
    rw [hlook];rfl
  exact lookupClock_bound 0 (by omega) rad digit (rowAt p.val x.val) data side U hRads hDigs hRow hQ

open Turing ConditionalTM2
theorem encoded_source_rows (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p:Fin R) (U:ℕ)
    (hR:R≤U) (hN:N≤U) (hb:∀j,b j≤U):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F) (dims d R N b)
    let base:=baseDigits b rz z
    let axis:Fin (d+2):=0
    let last:=Fin.last (d+1)
    let W:=pairClockBound (d+2) U data.length
    let i:Fin (d+2):=⟨0,by omega⟩
    ∃t≤R*rowClock N W+2,Ticks (TM2.step (machine axis last i)) t
      (cfg axis last (some .next) none rad base p.val 0 0 data R N 0 0 [false])
      (cfg axis last none none rad base p.val R 0 data 0 N 0 0
        (((List.ofFn fun x:Fin R=>List.replicate (pivotIntersection F z p x) true).reverse.flatMap
          (fun word=>true::FieldParse.wire word))++[false])):=by
  intro rad data base axis last W i
  have hne:last≠axis:=by intro he;have H:=congrArg Fin.val he;simp [last,axis] at H
  have hq:∀j<R,∀k<N,∀side,data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits axis (digitAt last base k) (rowAt p.val j) side))]?.isSome:=by
    intro j hj k hk side
    have H:=exact_source_cell b rz F z p ⟨j,hj⟩ k hk side
    have hD:advanceDigits last base k=digitAt last base k:=by
      change Function.update base last (base last+k)=_
      rw [show base last=0 from base_last b rz z,Nat.zero_add]
      rfl
    change data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits axis (advanceDigits last base k) (rowAt p.val j) side))]?=some _ at H
    rw [hD] at H
    rw [H]
    rfl
  have hW:∀j<R,∀k<N,∀side,PivotCellPair.lookupClock axis i rad (digitAt last base k) (rowAt p.val j) side≤W:=by
    intro j hj k hk side
    exact source_lookup_clock b rz F z p ⟨j,hj⟩ k hk side U hR hN hb
  obtain ⟨t,ht,h⟩:=encoded_rows axis last hne (by omega) rad base p.val data R N W hq hW
  rw [row_collect_source b rz F z p] at h
  exact ⟨t,ht,h⟩

end SharpSparseBases.Algorithm.Binary.PivotRowLoop
