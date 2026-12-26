module
public import SharpSparseBases.AlgorithmMachineGridMiddleMaskLoop
public import SharpSparseBases.AlgorithmMachineGreedyBoxSource
public import SharpSparseBases.AlgorithmMachinePrefixPolynomial
public import SharpSparseBases.AlgorithmMachineDescriptorCycleClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridMiddleMaskLoop
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open SharpSparseBases.Algorithm
variable {d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
variable {b N:Fin d→ℕ}
def rankLists (rz:∀i,Z i≃Fin (N i)) (g:GridDraw Z b):∀i,List (Fin (N i)):=
  fun i=>List.ofFn (fun j:Fin (b i)=>rz i (g i j))
omit [∀i,DecidableEq (Z i)] in
theorem rank_wire (rz:∀i,Z i≃Fin (N i)) (g:GridDraw Z b) (i:Fin d):
    ranks N (rankLists rz g) i=UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val):=by
  simp [ranks,rankLists,List.map_ofFn,Function.comp_def]
theorem axis_mask (rz:∀i,Z i≃Fin (N i)) (g:GridDraw Z b) (i:Fin d):
    masks N (rankLists rz g) i=
      (List.ofFn fun a:Fin (N i)=>(rz i).symm a).map (fun z=>decide (z∈Finset.univ.image (g i))):=by
  unfold masks rankLists Bitmap.mask
  rw [List.map_ofFn]
  congr 1
  funext j
  apply Bool.decide_congr
  simp only [List.mem_toFinset,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,(rz i).injective (by rw [hk,Equiv.apply_symm_apply])⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by rw [hk,Equiv.apply_symm_apply]⟩
theorem middle_exact (rz:∀i,Z i≃Fin (N i)) (g:GridDraw Z b):
    (List.ofFn (masks N (rankLists rz g))).flatten=
      GreedyBox.middleMask (fun i=>List.ofFn (rz i).symm) (fun i=>Finset.univ.image (g i)):=by
  unfold GreedyBox.middleMask
  congr 1
  apply congrArg List.ofFn
  funext i
  exact axis_mask rz g i
def axisP (X:ℕ):ℕ:=2*(X*(X+2)+1)+2*X+10+X*(4*X+6)+2+2*(X+2)+1
theorem axis_price_bound (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (i:Fin d) (X:ℕ)
    (hN:N i≤X) (hB:(xs i).length≤X):
    axisPrice N xs i≤axisP X:=by
  let pre:=(xs i).map Fin.val
  have hp:pre.length=(xs i).length:=by simp [pre]
  have hpre:∀ j∈pre,j≤X:=by
    intro j hj;obtain ⟨a,_,rfl⟩:=List.mem_map.mp hj;exact a.isLt.le.trans hN
  have hw: (UnaryRecordLookup.wire pre).length≤X*(X+2)+1:=by
    have hh:=PrefixSelect.prefixWire_bound pre X hpre
    change (UnaryRecordLookup.wire pre).length≤pre.length*(X+2)+1 at hh
    have hm:=Nat.mul_le_mul_right (X+2) (hp.trans_le hB)
    omega
  have hsumAux (ps:List ℕ) (hb:∀ j∈ps,j≤X):(ps.map (fun j=>4*j+6)).sum≤ps.length*(4*X+6):=by
    induction ps with
    | nil=>simp
    | cons a as ih=>
      have ha:=hb a (by simp)
      have hh:=ih (fun j hj=>hb j (by simp [hj]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul];omega
  have hsum:=hsumAux pre hpre
  have hmask:(masks N xs i).length=N i:=by simp [masks,Bitmap.mask]
  have hCopy:LocalRouteCopy.priceFrom id 0 (GridMiddleMaskAxis.source (N i) pre)=
      2*(UnaryRecordLookup.wire pre).length+4+(2*(N i)+4+1):=by
    rw [LocalRouteCopy.priceFrom]
    simp only [Fin.val_zero,Nat.zero_add,show (1:ℕ)<2 by decide, dite_eq_left]
    rw [LocalRouteCopy.priceFrom]
    simp [GridMiddleMaskAxis.source]
  have hmul:=Nat.mul_le_mul_right (4*X+6) (hp.trans_le hB)
  unfold axisPrice axisP
  change LocalRouteCopy.priceFrom id 0 (GridMiddleMaskAxis.source (N i) pre)+1+
     ((pre.map (fun j=>4*j+6)).sum+2)+2*((masks N xs i).length+2)+1≤_
  rw [hCopy,hmask]
  omega
theorem cost_bound (N:Fin d→ℕ) (xs:∀i,List (Fin (N i))) (X:ℕ)
    (hN:∀ i,N i≤X) (hB:∀ i,(xs i).length≤X):
    cost N xs d≤d*axisP X:=by
  unfold cost
  rw [List.take_of_length_le (by simp)]
  have hsum:∀ x∈List.ofFn (axisPrice N xs),x≤axisP X:=by
    intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
    exact axis_price_bound N xs i X (hN i) (hB i)
  have h:=List.sum_le_length_nsmul _ _ hsum
  simpa using h
theorem encoded_source (rz:∀i,Z i≃Fin (N i)) (g:GridDraw Z b) (tail:List Bool)
    (X:ℕ) (hN:∀i,N i≤X) (hb:∀i,b i≤X):
    ∃ n≤d*axisP X+1,Ticks (TM2.step machine) n
      (cfg (some (phaseAt d d)) none
        (fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val)) (sizes N) tail)
      (cfg none none
        (fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val)) (sizes N)
        (GreedyBox.middleMask (fun i=>List.ofFn (rz i).symm) (fun i=>Finset.univ.image (g i))++tail)):=by
  have h:=encoded N (rankLists rz g) tail
  rw [middle_exact rz g] at h
  have hR:ranks N (rankLists rz g)=(fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val)):=funext (rank_wire rz g)
  rw [hR] at h
  have hc:=cost_bound N (rankLists rz g) X hN (by intro i;simpa [rankLists] using hb i)
  exact ⟨_,Nat.add_le_add_right hc 1,h⟩
end SharpSparseBases.Algorithm.Binary.GridMiddleMaskLoop
