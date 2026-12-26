module
public import SharpSparseBases.AlgorithmMachineDescriptorRanks
public import SharpSparseBases.AlgorithmMachineUnaryTupleRead
import Mathlib.Tactic

/-! The physical tuple output is an exact finite enumeration with
multiplicity one. Reading reverse-record order still traverses every
literal source descriptor once. The source sums may use that order
without changing values. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorEnumeration
open LocalOdometer

def tupleAt {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (n:Fin (capacity (initialState r))):
    ∀j,Fin (r j):=
  fun j=>⟨((iterate (initialState r) n.val).1 j).length,by
    have h:=iterate_radix (initialState r) n.val j
    rw [initial_radix r hr] at h
    unfold radix at h
    omega⟩
theorem tupleAt_inj {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i):Function.Injective (tupleAt r hr):=by
  intro a b h
  obtain ⟨n,hn,hu⟩:=exhaustive_digits r hr (tupleAt r hr a)
  have ha:a.val<capacity (initialState r) ∧ ∀j,((iterate (initialState r) a.val).1 j).length=(tupleAt r hr a j).val:=
    ⟨a.isLt,fun _=>rfl⟩
  have hb:b.val<capacity (initialState r) ∧ ∀j,((iterate (initialState r) b.val).1 j).length=(tupleAt r hr a j).val:=
    ⟨b.isLt,fun j=>congrArg (fun f=>(f j).val) h.symm⟩
  exact Fin.ext ((hu _ ha).trans (hu _ hb).symm)
theorem tupleAt_surj {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i):Function.Surjective (tupleAt r hr):=by
  intro x
  obtain ⟨n,hn,_⟩:=exhaustive_digits r hr x
  refine ⟨⟨n,hn.1⟩,?_⟩
  funext j;apply Fin.ext;exact hn.2 j

def tuples {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i):List (∀j,Fin (r j)):=
  (List.ofFn (tupleAt r hr)).reverse
theorem tuples_nodup {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i):(tuples r hr).Nodup:=by
  rw [tuples,List.nodup_reverse,List.nodup_ofFn]
  exact tupleAt_inj r hr
theorem tuples_mem {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (x:∀j,Fin (r j)):x∈tuples r hr:=by
  rw [tuples,List.mem_reverse]
  obtain ⟨n,rfl⟩:=tupleAt_surj r hr x
  exact List.mem_ofFn.mpr ⟨n,rfl⟩
theorem tuples_perm {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (xs:List (∀j,Fin (r j)))
    (hn:xs.Nodup) (hm:∀x,x∈xs):(tuples r hr).Perm xs:=by
  apply (List.perm_ext_iff_of_nodup (tuples_nodup r hr) hn).mpr
  intro x
  exact ⟨fun _=>hm x,fun _=>tuples_mem r hr x⟩

def payload {K:ℕ} {r:Fin K→ℕ} (x:∀j,Fin (r j)):List Bool:=
  UnaryTupleEmit.payload (fun j=>List.replicate (x j).val false)
theorem actual_payload {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (n:Fin (capacity (initialState r))):
    UnaryTupleEmit.payload (iterate (initialState r) n.val).1=payload (tupleAt r hr n):=by
  have he:(iterate (initialState r) n.val).1=fun j=>List.replicate (tupleAt r hr n j).val false:=by
    funext j
    exact (iterate_canonical r n.val j).1
  unfold payload
  rw [he]

theorem emitN_eq (f:ℕ→List Bool) (start n:ℕ) (out:List Bool):
    UnaryTupleLoop.emitN f start n out=((List.range' start n).reverse.flatMap f)++out :=by
  induction n generalizing start out with
  | zero=>rfl
  | succ n ih=>
    rw [UnaryTupleLoop.emitN,ih,List.range'_succ,List.reverse_cons,List.flatMap_append]
    simp [List.append_assoc]
theorem actual_wire {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (out:List Bool):
    let Cn:=capacity (initialState r)
    let f:=fun m=>UnaryTupleEmit.payload (iterate (initialState r) m).1
    UnaryTupleLoop.emitN f 0 Cn out=(tuples r hr).flatMap payload++out :=by
  intro Cn f
  rw [emitN_eq,←List.range_eq_range']
  unfold tuples
  -- map the actual finite indices before reversing and then emit their exact records.
  have he:(List.ofFn (tupleAt r hr)).reverse.flatMap payload=
      (List.range Cn).reverse.flatMap f:=by
    rw [List.ofFn_eq_map]
    rw [←List.map_reverse]
    simp only [List.flatMap_map]
    have hmap:((List.finRange Cn).reverse.map Fin.val)=(List.range Cn).reverse:=by
      rw [List.map_reverse]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi hj; simp [List.finRange]
    rw [←hmap,List.flatMap_map]
    apply congrArg (fun q:Fin (capacity (initialState r))→List Bool=>(List.finRange Cn).reverse.flatMap q)
    funext n
    exact (actual_payload r hr n).symm
  rw [he]
end SharpSparseBases.Algorithm.Binary.DescriptorEnumeration
