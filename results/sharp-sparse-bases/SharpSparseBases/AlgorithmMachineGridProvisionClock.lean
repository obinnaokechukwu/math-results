module
public import SharpSparseBases.AlgorithmMachineGridProvisionJoin
public import SharpSparseBases.AlgorithmMachineGridFinalProjectionInputBound
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProvision
open CountedStackCompiler
theorem rank_price_bound (a n:ℕ):GridRankRange.price a n≤n*(2*(a+n)+3):=by
  induction n generalizing a with
  | zero=>simp [GridRankRange.price]
  | succ n ih=>
    have hh:=ih (a+1)
    simp only [GridRankRange.price]
    have h1:2*a+3≤2*(a+(n+1))+3:=by omega
    have h2:2*((a+1)+n)+3=2*(a+(n+1))+3:=by omega
    rw [h2] at hh
    rw [Nat.add_mul,Nat.one_mul]
    omega
def axisP (W:ℕ):ℕ:=2*W+3+W*(2*W+3)+(W*(W+2)+1)+3+2+2*(W*(W+2)+1)+4
theorem axis_at_bound {H:ℕ} (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (W:ℕ) (i:Fin H)
    (hs:∀j,sizes j≤W) (ha:∀j,(axes j).length≤W) (hv:∀j,∀x∈axes j,x≤W):
    GridAxisPrepare.priceAt sizes axes i≤axisP W:=by
  have h1:=GridFinalProjection.axis_wire_bound (axes i) W (ha i) (hv i)
  have h2:=GridFinalProjection.axis_wire_bound (List.range (sizes i)) W (by simpa using hs i)
    (by intro x hx;have h:=List.mem_range.mp hx;have hh:=hs i;omega)
  have h3:GridRankRange.price 0 (sizes i)≤W*(2*W+3):=(rank_price_bound 0 (sizes i)).trans (Nat.mul_le_mul (hs i) (by have:=hs i;omega))
  unfold GridAxisPrepare.priceAt axisP
  cases h:GridAxisPrepare.edge i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> have hh:=hs i <;> omega
theorem axis_price_bound {H:ℕ} (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (W:ℕ) (i:Fin H)
    (hs:∀j,sizes j≤W) (ha:∀j,(axes j).length≤W) (hv:∀j,∀x∈axes j,x≤W):
    GridAxisPrepare.priceFrom sizes axes i≤(H-i.val)*axisP W+1:=by
  rw [GridAxisPrepare.priceFrom]
  have h:=axis_at_bound sizes axes W i hs ha hv
  by_cases hi:i.val+1<H
  · rw [dite_eq_left hi]
    have h' :=axis_price_bound sizes axes W ⟨i.val+1,hi⟩ hs ha hv
    change _≤(H-(i.val+1))*axisP W+1 at h'
    rw [show H-i.val=(H-(i.val+1))+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  · rw [dite_eq_right hi,show H-i.val=1 by omega,Nat.one_mul]
    omega
termination_by H-i.val
decreasing_by omega
theorem fan_price_bound {S D:ℕ} (route:Fin D→Fin S) (src:Fin S→List Bool) (i:Fin D) (W:ℕ) (hs:∀j,(src j).length≤W):
    LocalRouteCopy.priceFrom route i src≤(D-i.val)*(2*W+4)+1:=by
  rw [LocalRouteCopy.priceFrom]
  have h:=hs (route i)
  by_cases hi:i.val+1<D
  · rw [dite_eq_left hi]
    have h':=fan_price_bound route src ⟨i.val+1,hi⟩ W hs
    change _≤(D-(i.val+1))*(2*W+4)+1 at h'
    rw [show D-i.val=(D-(i.val+1))+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  · rw [dite_eq_right hi,show D-i.val=1 by omega,Nat.one_mul]
    omega
termination_by D-i.val
decreasing_by omega
def prodP (K W:ℕ):ℕ:=K*(2*(W+1)^K*(2*W+3)+2*W+5)+2+
  GridNumericProducts.mulPrice (W^K) W+GridNumericProducts.mulPrice W W+1
theorem product_price_bound {d:ℕ} (counts:Fin (d+2)→ℕ) (C W:ℕ) (hc:C≤W) (h:∀j,counts j≤W):
    prodPrice counts C≤prodP (d+1) W:=by
  let r:=radCounts counts
  have hr:∀i,r i≤W:=fun j=>h j.succ
  have hL:GridNumericProducts.L r≤W^(d+1):=by
    unfold GridNumericProducts.L
    simpa using GridSiteClock.prod_bound (List.ofFn r) W (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hr i)
  have hchain:=LocalAddressChain.price_bound (⟨0,by omega⟩:Fin (d+1)) 1 W r (fun _=>0) hr (fun _=>Nat.zero_le _)
  simp only [Nat.sub_zero,Nat.reduceAdd] at hchain
  have hm1:GridNumericProducts.mulPrice (GridNumericProducts.L r) C≤GridNumericProducts.mulPrice (W^(d+1)) W:=by
    unfold GridNumericProducts.mulPrice
    gcongr
  have hm2:GridNumericProducts.mulPrice (counts (Fin.last (d+1))) C≤GridNumericProducts.mulPrice W W:=by
    unfold GridNumericProducts.mulPrice
    gcongr <;> exact h _
  change GridNumericProducts.chainPrice (by omega) r+2+GridNumericProducts.mulPrice (GridNumericProducts.L r) C+
    GridNumericProducts.mulPrice (counts (Fin.last (d+1))) C+1≤prodP (d+1) W
  unfold GridNumericProducts.chainPrice prodP
  omega
def provisionP (d W:ℕ):ℕ:=(d+2)*axisP W+1+prodP (d+1) W+
  GridTemplatePlan.D (d+2)*(2*(W^2+W)+4)+1+GridTemplatePlan.D (d+2)+2
theorem price_bound {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (C T W:ℕ)
    (hs:∀i,sizes i≤W) (ha:∀i,(axes i).length≤W) (hv:∀i,∀x∈axes i,x≤W) (hcounts:∀i,counts i≤W) (hC:C≤W) (hT:T≤W):
    price sizes counts axes C T≤provisionP d W:=by
  have haxis:=axis_price_bound sizes axes W ⟨0,by omega⟩ hs ha hv
  have hprod:=product_price_bound counts C W hC hcounts
  have hNC:counts (Fin.last (d+1))*C≤W^2:=by rw [pow_two];exact Nat.mul_le_mul (hcounts _) hC
  have hsrc:∀j,(GridTemplatePlan.sourceWords sizes counts C T (counts (Fin.last (d+1))*C) j).length≤W^2+W:=by
    intro j
    change (GridTemplatePlan.tokens (GridTemplatePlan.sourceVal sizes counts C T (counts (Fin.last (d+1))*C) ((GridTemplatePlan.srcEquiv (d+2)).symm j))).length≤_
    generalize (GridTemplatePlan.srcEquiv (d+2)).symm j=x
    cases x with
    | size i=>have hh:=hs i;simp [GridTemplatePlan.tokens,GridTemplatePlan.sourceVal];omega
    | len i=>have hh:=hcounts i;simp [GridTemplatePlan.tokens,GridTemplatePlan.sourceVal];omega
    | targets | quota | nc=>simp [GridTemplatePlan.tokens,GridTemplatePlan.sourceVal];omega
  have hf:=fan_price_bound (GridTemplatePlan.route (by omega : 0<d+2)) (GridTemplatePlan.sourceWords sizes counts C T (counts (Fin.last (d+1))*C)) ⟨0,GridTemplatePlan.d_pos (d+2)⟩ (W^2+W) hsrc
  unfold price fanPrice provisionP
  change _≤(d+2)*axisP W+1 at haxis
  change _≤GridTemplatePlan.D (d+2)*(2*(W^2+W)+4)+1 at hf
  omega
end SharpSparseBases.Algorithm.Binary.GridProvision
