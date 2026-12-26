module
public import SharpSparseBases.AlgorithmMachineSingleMaskEnum
public import SharpSparseBases.AlgorithmMachineLocalRankBijection
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SingleMaskEnum
open LocalOdometer (Banks State initialState iterate capacity)

theorem emitFrom_eq {K:ℕ} (i:Fin K) (L H:Banks K) (tail:List Bool) :
    CellMask.emitFrom i L H tail=
      (((List.ofFn fun j=>AxisOneHot.oneHot (L j).length (H j).length).drop i.val).reverse.flatten++tail) := by
  rw [CellMask.emitFrom]
  have hi:i.val<(List.ofFn fun j=>AxisOneHot.oneHot (L j).length (H j).length).length:=by simp
  rw [List.drop_eq_getElem_cons hi,List.getElem_ofFn,List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
  by_cases h:i.val+1<K
  · rw [dite_eq_left h,emitFrom_eq ⟨i.val+1,h⟩]
    simp [List.append_assoc]
  · rw [dite_eq_right h]
    have he:(List.ofFn fun j=>AxisOneHot.oneHot (L j).length (H j).length).drop (i.val+1)=[]:=by
      apply List.drop_eq_nil_iff.mpr
      simp;omega
    rw [he]
    simp
termination_by K-i.val
decreasing_by omega

theorem emit_eq {K:ℕ} (L H:Banks K) (tail:List Bool) :
    CellMask.emit L H tail=
      (List.ofFn fun j=>AxisOneHot.oneHot (L j).length (H j).length).reverse.flatten++tail := by
  by_cases h:0<K
  · simp [CellMask.emit,h,emitFrom_eq]
  · have hK:K=0:=by omega
    subst K
    simp [CellMask.emit]

def digitMask {K:ℕ} (r:Fin K→ℕ) (x:∀i,Fin (r i)):List Bool :=
  (List.ofFn fun i=>AxisOneHot.oneHot (x i).val (r i-(x i).val-1)).reverse.flatten

theorem maskAt_digits {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (n:ℕ)
    (x:∀i,Fin (r i))
    (hx:∀j,((iterate (initialState r) n).1 j).length=(x j).val) :
    maskAt r n=digitMask r x := by
  unfold maskAt digitMask
  rw [emit_eq,List.append_nil]
  have H: (List.ofFn (fun j=>AxisOneHot.oneHot ((iterate (initialState r) n).1 j).length
        ((iterate (initialState r) n).2 j).length)) =
      List.ofFn (fun i=>AxisOneHot.oneHot (x i).val (r i-(x i).val-1)) := by
    congr 1
    funext j
    rw [hx]
    have h:=LocalOdometer.iterate_radix (initialState r) n j
    rw [LocalOdometer.initial_radix r hr] at h
    unfold LocalOdometer.radix at h
    rw [hx] at h
    have he:((iterate (initialState r) n).2 j).length=r j-(x j).val-1:=by omega
    rw [he]
  rw [H]

theorem exhaustive_masks {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (x:∀i,Fin (r i)) :
    digitMask r x∈allMasks r := by
  obtain ⟨n,⟨hn,hx⟩,_⟩:=LocalOdometer.exhaustive_digits r hr x
  exact List.mem_map.mpr ⟨n,List.mem_range.mpr hn,maskAt_digits r hr n x hx⟩

theorem maskAt_has_digits {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (n:ℕ) :
    ∃x:∀i,Fin (r i),maskAt r n=digitMask r x := by
  let x:∀i,Fin (r i):=fun j=>⟨((iterate (initialState r) n).1 j).length,by
    have h:=LocalOdometer.iterate_radix (initialState r) n j
    rw [LocalOdometer.initial_radix r hr] at h
    unfold LocalOdometer.radix at h
    omega⟩
  exact ⟨x,maskAt_digits r hr n x (fun j=>rfl)⟩

theorem allMasks_exact {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (mask:List Bool):
    mask∈allMasks r ↔ ∃x:∀i,Fin (r i),mask=digitMask r x := by
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩:=List.mem_map.mp h
    exact maskAt_has_digits r hr n
  · rintro ⟨x,rfl⟩
    exact exhaustive_masks r hr x

end SharpSparseBases.Algorithm.Binary.SingleMaskEnum
