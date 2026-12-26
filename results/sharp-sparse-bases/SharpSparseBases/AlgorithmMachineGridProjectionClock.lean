module
public import SharpSparseBases.AlgorithmMachineGridFinalProjectionTape
public import SharpSparseBases.AlgorithmMachineLocalAddressPrice
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProjectedLoop
open GridProjectedRow
theorem flatten_length_of {α:Type} (xs:List (List α)) (W:ℕ) (h:∀a∈xs,a.length=W):
    xs.flatten.length=xs.length*W:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>rw [List.flatten_cons,List.length_append,h x (by simp),ih (fun a ha=>h a (by simp [ha])),List.length_cons,Nat.add_mul,Nat.one_mul];omega
theorem row_lengths {N C T:ℕ} (r:Row N C T):
    r.rawWire.length=r.raw.length*N ∧ r.markWire.length=r.blocks.length*N*C ∧
    (iBlocks r.blocks).flatten.length=r.blocks.length*N ∧
    (mBlocks r.blocks).flatten.length=r.blocks.length*(N*C) ∧ r.blocks.flatten.length=r.blocks.length*N:=by
  have hi:∀a∈iBlocks r.blocks,a.length=N:=by
    intro a ha;obtain ⟨xs,hx,rfl⟩:=List.mem_map.mp ha;simpa using r.hblocks xs hx
  have hm:∀a∈mBlocks r.blocks,a.length=N*C:=by
    intro a ha;obtain ⟨xs,hx,rfl⟩:=List.mem_map.mp ha
    rw [masked_length C xs (r.hmarks xs hx),r.hblocks xs hx]
  have hr:=flatten_length_of r.raw N r.hraw
  have hb:=flatten_length_of r.blocks N r.hblocks
  have hrawmark:∀a∈r.blocks.flatten,a.2.length=C:=by
    intro a ha;obtain ⟨xs,hx,hax⟩:=List.mem_flatten.mp ha;exact r.hmarks xs hx a hax
  refine ⟨hr,?_,?_,?_,hb⟩
  · unfold Row.markWire
    rw [flatten_raw,List.flatMap_def,flatten_length_of _ C]
    · rw [List.length_map,hb]
    · intro xs hx;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx;exact hrawmark a ha
  · rw [flatten_length_of _ N hi];simp [iBlocks]
  · rw [flatten_length_of _ (N*C) hm];simp [mBlocks]
def rowP (W:ℕ):ℕ:=100*(W+1)^4
theorem row_price_bound {N C T:ℕ} (r:Row N C T) (W:ℕ) (hN:N≤W) (hC:C≤W) (hT:T≤W)
    (hr:r.raw.length≤W) (hb:r.blocks.length≤W):
    GridProjectedRow.price N C T r.raw r.blocks≤rowP W:=by
  obtain ⟨h0,h1,h2,h3,h4⟩:=row_lengths r
  unfold Row.rawWire at h0
  unfold Row.markWire at h1
  rw [GridProjectedRow.price,h0,h1,h2,h3,h4]
  simp only [iBlocks,mBlocks,List.length_map]
  have h:=show r.raw.length-1≤W from (Nat.sub_le _ _).trans hr
  have h':r.blocks.length-1≤W:=(Nat.sub_le _ _).trans hb
  have hprod:N*C≤W*W:=Nat.mul_le_mul hN hC
  have hk:r.raw.length*N≤W*W:=Nat.mul_le_mul hr hN
  have hk':r.blocks.length*N≤W*W:=Nat.mul_le_mul hb hN
  have hkk:r.blocks.length*N*C≤W*W*W:=Nat.mul_le_mul hk' hC
  have hkk':r.blocks.length*(N*C)≤W*(W*W):=Nat.mul_le_mul hb hprod
  have h2C:2*C+4≤2*W+4:=by omega
  have hN2:N+2≤W+2:=by omega
  have hNC2:N*C+2≤W*W+2:=by omega
  calc
    _≤(7*(W*W)+W*(W+2)+2*W+W+13)+
      ((W*W)*(2*W+4)+W*W*W+W*(W*W)+5)+
      (4*(W*W)+W*(W+2)+W+5)+
      (4*(W*(W*W))+W*(W*W+2)+W*W+5)+1:=by gcongr
    _≤rowP W:=by unfold rowP; nlinarith
def stageP (W:ℕ):ℕ:=
  2*W^2+2*W^3+6+(2*W+4)*3+(2*W^2+4)+1+
  rowP W+Fintype.card GridProjectedRow.Bank*(W^2+W^3+3*W+W^2+5*rowP W+1)+2+W+W^2+3
theorem template_price (N C T W:ℕ) (hN:N≤W) (hC:C≤W) (hT:T≤W):
    LocalRouteCopy.priceFrom id (0:Fin 4) (GridProjectedStage.templates N C T)≤(2*W+4)*3+(2*W^2+4)+1:=by
  have hNC:N*C≤W^2:=by simpa [pow_two] using Nat.mul_le_mul hN hC
  simp [LocalRouteCopy.priceFrom,GridProjectedStage.templates,GridRetainMask.tokens,GridTrimMask.tokens,GridMaskMarks.tokens,GridFoldOr.tokens]
  omega
theorem stage_price_bound {N C T:ℕ} (r:Row N C T) (W:ℕ) (hN:N≤W) (hC:C≤W) (hT:T≤W)
    (hr:r.raw.length≤W) (hb:r.blocks.length≤W):
    GridProjectedStage.stagePrice N C T r.raw r.blocks≤stageP W:=by
  obtain ⟨h0,h1,h2,h3,h4⟩:=row_lengths r
  unfold Row.rawWire at h0
  unfold Row.markWire at h1
  have hraw:r.raw.flatten.length≤W^2:=by rw [h0,pow_two];exact Nat.mul_le_mul hr hN
  have hmarks:(rawMarkWire r.blocks).length≤W^3:=by rw [h1,pow_succ,pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul hb hN) hC
  have hp:=row_price_bound r W hN hC hT hr hb
  have ht:=template_price N C T W hN hC hT
  have hNC:N*C≤W^2:=by simpa [pow_two] using Nat.mul_le_mul hN hC
  have hbound:GridProjectedStage.inputBound N C T r.raw r.blocks≤W^2+W^3+3*W+W^2:=by unfold GridProjectedStage.inputBound;omega
  have hBig:=Nat.mul_le_mul_left (Fintype.card GridProjectedRow.Bank)
    (show GridProjectedStage.inputBound N C T r.raw r.blocks+5*price N C T r.raw r.blocks+1≤W^2+W^3+3*W+W^2+5*rowP W+1 by omega)
  unfold GridProjectedStage.stagePrice stageP
  dsimp
  omega
theorem loop_price_bound {N C T:ℕ} (rows:List (Row N C T)) (W:ℕ) (hN:N≤W) (hC:C≤W) (hT:T≤W)
    (h:∀r∈rows,r.raw.length≤W ∧ r.blocks.length≤W):
    loopPrice rows≤rows.length*(stageP W+1)+1:=by
  induction rows with
  | nil=>simp [loopPrice]
  | cons r rs ih=>
    have hh:=h r (by simp)
    have hp:=stage_price_bound r W hN hC hT hh.1 hh.2
    have hi:=ih (fun q hq=>h q (by simp [hq]))
    simp only [loopPrice,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
end SharpSparseBases.Algorithm.Binary.GridProjectedLoop
namespace SharpSparseBases.Algorithm.Binary.GridGlobalTranspose
open LocalOdometer LocalDense
def stepP (U:ℕ):ℕ:=3*((U+1)^3*(2*U+3)+2*U+5)+2*U^3+11+3*(U+2)+3
theorem price_bound (r:Fin 3→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U):
    stepPrice r U n≤stepP U:=by
  let s:=iterate (initialState (odRad r)) n
  have hv:∀i,digits s i<r i:=by
    intro i
    have h:=iterate_radix (initialState (odRad r)) n (invAxis i)
    rw [initial_radix (odRad r) (fun j=>hr (slotAxis j))] at h
    unfold radix at h
    simp only [odRad,slot_inv] at h
    change (s.1 (invAxis i)).length+(s.2 (invAxis i)).length+1=r i at h
    unfold digits;omega
  have hvU:∀i,digits s i≤U:=fun i=>(hv i).le.trans (hU i)
  have hvalid:=LocalGridMembership.valid_ofFn r (fun i=>⟨digits s i,hv i⟩)
  have ha:=address_lt (List.ofFn r) (List.ofFn (digits s)) hvalid
  have hp:(List.ofFn r).prod≤U^3:=by
    simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,Nat.mul_one]
    rw [show U^3=U*(U*U) by ring]
    exact Nat.mul_le_mul (hU 0) (Nat.mul_le_mul (hU 1) (hU 2))
  have hA:=LocalAddressChain.price_bound (0:Fin 3) 0 U r (digits s) hU hvU
  simp only [Fin.val_zero,Nat.sub_zero,Nat.zero_add,one_mul] at hA
  change LocalAddressChain.priceFrom (0:Fin 3) 0 r (digits s)+2*LocalDense.address (List.ofFn r) (List.ofFn (digits s))+11+3*(U+2)+3≤stepP U
  unfold stepP
  omega
theorem run_price_bound (r:Fin 3→ℕ) (hr:∀i,0<r i) (U n k:ℕ) (hU:∀i,r i≤U):
    runPrice r U n k≤k*stepP U:=by
  induction k generalizing n with
  | zero=>simp [runPrice]
  | succ k ih=>
    simp only [runPrice,Nat.succ_mul]
    have h:=price_bound r hr U n hU
    have h' :=ih (n+1)
    omega
end SharpSparseBases.Algorithm.Binary.GridGlobalTranspose
