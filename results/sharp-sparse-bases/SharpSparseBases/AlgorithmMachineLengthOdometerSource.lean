module
public import SharpSparseBases.AlgorithmMachineLengthOdometerLoop
public import SharpSparseBases.AlgorithmMachineCapacityUnary
public import SharpSparseBases.AlgorithmMachineLocalUnaryInvariant
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LengthOdometerLoop
open SharpSparseBases.Algorithm LocalOdometer Turing ConditionalTM2
open scoped BigOperators
def actualLengths (d r j:ℕ):Fin d→ℕ:=fun i=>((iterate (initialState (fun _:Fin d=>r)) j).2 i.rev).length+1

theorem actualLengths_range (d r j:ℕ) (hr:0<r) (i:Fin d):
    1≤actualLengths d r j i ∧ actualLengths d r j i≤r:=by
  have h:=iterate_radix (initialState (fun _:Fin d=>r)) j i.rev
  rw [initial_radix _ (fun _=>hr)] at h
  unfold radix at h
  unfold actualLengths
  omega

theorem actualLengths_unique (d r:ℕ) (hr:0<r) (b:Fin d→ℕ)
    (hb:∀i,1≤b i ∧ b i≤r):
    ∃! j:ℕ,j<r^d ∧ actualLengths d r j=b:=by
  let rad:Fin d→ℕ:=fun _=>r
  let x:(i:Fin d)→Fin (rad i):=fun i=>⟨r-b i.rev,by have:= (hb i.rev).1;dsimp [rad];omega⟩
  have hc:capacity (initialState rad)=r^d:=by
    rw [CapacityUnary.capacity_product rad (fun _=>hr)]
    simp [rad,List.ofFn_const]
  have H:=exhaustive_digits rad (fun _=>hr) x
  rw [hc] at H
  obtain ⟨j,hj,huniq⟩:=H
  refine ⟨j,⟨hj.1,?_⟩,?_⟩
  · funext i
    have h:=iterate_radix (initialState rad) j i.rev
    rw [initial_radix rad (fun _=>hr)] at h
    have hL:=hj.2 i.rev
    simp [x,Fin.rev_rev] at hL
    have hR:= (hb i).2
    unfold actualLengths radix at *
    change ((iterate (initialState rad) j).2 i.rev).length+1=b i
    change ((iterate (initialState rad) j).1 i.rev).length+((iterate (initialState rad) j).2 i.rev).length+1=r at h
    omega
  · intro k hk
    apply huniq k
    refine ⟨hk.1,fun i=>?_⟩
    have h:=iterate_radix (initialState rad) k i
    rw [initial_radix rad (fun _=>hr)] at h
    have hB:=congrFun hk.2 i.rev
    simp [actualLengths,Fin.rev_rev] at hB
    change ((iterate (initialState rad) k).2 i).length+1=b i.rev at hB
    unfold radix at h
    change ((iterate (initialState rad) k).1 i).length+((iterate (initialState rad) k).2 i).length+1=r at h
    dsimp [x]
    omega

theorem all_source_lengths (d r:ℕ) (hr:0<r) (b:Fin d→ℕ):
    b∈lengthOrders d r ↔ ∃!j:ℕ,j<r^d ∧ actualLengths d r j=b:=by
  constructor
  · intro hb
    apply actualLengths_unique d r hr b
    unfold lengthOrders at hb
    have H:∀i,b i∈(List.range r).map (·+1):=(enumeratePi_mem _ _).mp hb
    intro i
    obtain ⟨k,hk,he⟩:=List.mem_map.mp (H i)
    have hk':k<r:=List.mem_range.mp hk
    omega
  · rintro ⟨j,⟨_,rfl⟩,_⟩
    exact lengthOrders_complete d r _ (actualLengths_range d r j hr)


def sourceRecord {d:ℕ} (b:Fin d→ℕ):List Bool:=
  true::(List.ofFn fun i=>FieldParse.wire (List.replicate (b i) false)).flatten

theorem actual_record (d r j:ℕ):
    record (iterate (initialState (fun _:Fin d=>r)) j)=sourceRecord (actualLengths d r j):=by
  let s:=iterate (initialState (fun _:Fin d=>r)) j
  have he:(LengthTupleEncode.fields s.2).reverse=
    List.ofFn fun i=>FieldParse.wire (List.replicate (actualLengths d r j i) false):=by
    apply List.ext_getElem (by simp [LengthTupleEncode.fields])
    intro k h1 h2
    have hk:k<d:=by simpa using h2
    let i:Fin d:=⟨k,hk⟩
    rw [List.getElem_reverse,List.getElem_ofFn]
    change (LengthTupleEncode.fields s.2)[(LengthTupleEncode.fields s.2).length-1-k]'_=_
    simp only [LengthTupleEncode.fields,List.length_ofFn,List.getElem_ofFn]
    have hi:(⟨d-1-k,by omega⟩:Fin d)=i.rev:=by apply Fin.ext; simp [i,Fin.val_rev];omega
    rw [hi]
    have hcanon: s.2 i.rev=List.replicate (s.2 i.rev).length false:=(iterate_canonical (fun _:Fin d=>r) j i.rev).2
    change FieldParse.wire (false::s.2 i.rev)=FieldParse.wire (List.replicate ((s.2 i.rev).length+1) false)
    rw [List.replicate_succ,←hcanon]
  unfold record sourceRecord
  rw [he]

def actualOrder (d r:ℕ):List (Fin d→ℕ):=(List.range (r^d)).reverse.map (actualLengths d r)
theorem actualOrder_perm (d r:ℕ) (hr:0<r):List.Perm (actualOrder d r) (lengthOrders d r):=by
  have hsource:(lengthOrders d r).Nodup:=by
    unfold lengthOrders
    apply enumeratePi_nodup
    intro i
    apply List.Nodup.map (by intro x y h;change x+1=y+1 at h;omega)
    exact List.nodup_range
  have hactual:(actualOrder d r).Nodup:=by
    unfold actualOrder
    apply List.Nodup.map_on ?_ (List.nodup_reverse.mpr List.nodup_range)
    intro j hj k hk he
    rw [List.mem_reverse,List.mem_range] at hj hk
    obtain ⟨l,hl,hu⟩:=actualLengths_unique d r hr (actualLengths d r j) (actualLengths_range d r j hr)
    exact (hu j ⟨hj,rfl⟩).trans (hu k ⟨hk,he.symm⟩).symm
  apply List.perm_of_nodup_nodup_toFinset_eq hactual hsource
  ext b
  simp only [List.mem_toFinset,actualOrder,List.mem_map,List.mem_reverse,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact lengthOrders_complete d r _ (actualLengths_range d r j hr)
  · intro h
    obtain ⟨j,⟨hj,hj'⟩,_⟩:=(all_source_lengths d r hr b).mp h
    exact ⟨j,hj,hj'⟩

theorem outputFrom_exact (d r j n:ℕ) (tail:List Bool):
    outputFrom (fun _:Fin d=>r) j n tail=
      ((List.range' j n).reverse.map (fun k=>sourceRecord (actualLengths d r k))).flatten++tail:=by
  induction n generalizing j tail with
  | zero=>simp [outputFrom]
  | succ n ih=>
    rw [outputFrom,ih,actual_record,List.range'_succ,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

theorem encoded_source_all (d r:ℕ) (hr:0<r):
    ∃n≤r^d*stageClock d r+1,Ticks (TM2.step machine) n
      (cfg (some (.emit (LengthTupleEncode.start d))) none (initialState (fun _:Fin d=>r)) [false])
      (cfg none (some true) (iterate (initialState (fun _:Fin d=>r)) (r^d))
        ((actualOrder d r).flatMap sourceRecord++[false])):=by
  obtain ⟨n,hn,h⟩:=encoded_all (fun _:Fin d=>r) (fun _=>hr) r (fun _=>le_rfl)
  have hc:capacity (initialState (fun _:Fin d=>r))=r^d:=by
    rw [CapacityUnary.capacity_product _ (fun _=>hr)]
    simp [List.ofFn_const]
  rw [hc] at hn h
  rw [outputFrom_exact,←List.range_eq_range'] at h
  simp only [actualOrder,List.flatMap_def,List.map_map,Function.comp_def]
  exact ⟨n,hn,h⟩

end SharpSparseBases.Algorithm.Binary.LengthOdometerLoop
