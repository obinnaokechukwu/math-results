module
public import SharpSparseBases.AlgorithmMachineGridFinalProjectionTape
public import SharpSparseBases.AlgorithmMachineLocalAddressPrice
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSiteClock
open LocalOdometer LocalDense Turing ConditionalTM2 CountedStackCompiler
theorem sum_bound (xs:List ℕ) (W:ℕ) (h:∀x∈xs,x≤W):xs.sum≤xs.length*W:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem prod_bound (xs:List ℕ) (W:ℕ) (h:∀x∈xs,x≤W):xs.prod≤W^xs.length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy=>h y (by simp [hy])))
theorem flat_length {α β:Type} (xs:List α) (f:α→List β) (W:ℕ) (h:∀x∈xs,(f x).length≤W):
    (xs.flatMap f).length≤xs.length*W:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem map_sum_bound {α:Type} (xs:List α) (f:α→ℕ) (W:ℕ) (h:∀x∈xs,f x≤W):
    (xs.map f).sum≤xs.length*W:=by
  have hh:=sum_bound (xs.map f) W (by intro y hy;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy;exact h x hx)
  simpa using hh
def lookupP (W:ℕ):ℕ:=W*(W+3)+(W+3)+(W*(W+2)+(W+2)+1)+W+2
theorem lookup_price (pre:List ℕ) (y W:ℕ) (hl:pre.length≤W) (hy:y≤W) (h:∀x∈pre,x≤W):
    UnaryRecordLookup.price pre y≤lookupP W:=by
  have hskip:UnaryRecordLookup.skipPrice pre≤W*(W+3):=by
    unfold UnaryRecordLookup.skipPrice
    exact (map_sum_bound _ _ (W+3) (by intro x hx;have:=h x hx;omega)).trans (Nat.mul_le_mul_right _ hl)
  have hw:(pre.flatMap Recount.addrWire).length≤W*(W+2):=by
    exact (flat_length _ _ (W+2) (by intro x hx;simp [Recount.addrWire];have:=h x hx;omega)).trans (Nat.mul_le_mul_right _ hl)
  have hyw:(Recount.addrWire y).length≤W+2:=by simp [Recount.addrWire];omega
  unfold UnaryRecordLookup.price lookupP
  omega
theorem rank_price {H:ℕ} (i:Fin H) (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀j,idx j<(axes j).length)
    (W:ℕ) (hl:∀j,(axes j).length≤W) (h:∀j,∀x∈axes j,x≤W):
    GridRankSelection.suffixPrice i idx axes hv≤(H-i.val)*lookupP W:=by
  have hp:GridRankSelection.price idx axes hv i≤lookupP W:=by
    apply lookup_price
    · simp;exact Or.inr (hl i)
    · exact h i _ (List.getElem_mem (hv i))
    · intro x hx;exact h i x (List.mem_of_mem_take hx)
  rw [GridRankSelection.suffixPrice]
  by_cases hi:i.val+1<H
  · rw [dite_eq_left hi]
    have hn:=rank_price ⟨i.val+1,hi⟩ idx axes hv W hl h
    change _ ≤ (H-(i.val+1))*lookupP W at hn
    rw [show H-i.val=(H-(i.val+1))+1 by omega,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add hp hn |>.trans (by omega)
  · rw [dite_eq_right hi]
    have he:H-i.val=1:=by omega
    simpa [he] using hp
termination_by H-i.val
decreasing_by omega
theorem addr_price {H:ℕ} (i:Fin H) (sizes ranks:Fin H→ℕ) (p W:ℕ)
    (hs:∀ j,sizes j≤W) (hr:∀j,ranks j≤W):
    CellAddressWriter.priceFrom i sizes ranks p≤(H-i.val)*(2*(p+(H-i.val+2)*W)+12):=by
  rw [CellAddressWriter.priceFrom]
  have hloc:2*(p+ranks i+sizes i)+12≤2*(p+(H-i.val+2)*W)+12:=by
    have h1:=hs i;have h2:=hr i
    have h3:2*W≤(H-i.val+2)*W:=Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hi:i.val+1<H
  · rw [dite_eq_left hi]
    have hn:=addr_price ⟨i.val+1,hi⟩ sizes ranks (p+sizes i) W hs hr
    change _≤(H-(i.val+1))*(2*(p+sizes i+(H-(i.val+1)+2)*W)+12) at hn
    have hc:p+sizes i+(H-(i.val+1)+2)*W≤p+(H-i.val+2)*W:=by
      calc
        _≤p+W+(H-(i.val+1)+2)*W:=by have h:=hs i;omega
        _=p+((H-(i.val+1)+2)+1)*W:=by ring
        _=p+(H-i.val+2)*W:=by rw [show H-(i.val+1)+2+1=H-i.val+2 by omega]
    have he:=Nat.mul_le_mul_left (H-(i.val+1)) (show 2*(p+sizes i+(H-(i.val+1)+2)*W)+12≤2*(p+(H-i.val+2)*W)+12 by omega)
    have heq:H-i.val=(H-(i.val+1))+1:=by omega
    calc
      _≤(2*(p+(H-i.val+2)*W)+12)+(H-(i.val+1))*(2*(p+(H-i.val+2)*W)+12):=Nat.add_le_add hloc (hn.trans he)
      _=(H-i.val)*(2*(p+(H-i.val+2)*W)+12):=by
        conv => rhs;enter [1];rw [heq]
        ring
  · rw [dite_eq_right hi]
    have he:H-i.val=1:=by omega
    simpa [he] using hloc
termination_by H-i.val
decreasing_by omega
theorem addr_count {H:ℕ} (i:Fin H) (sizes ranks:Fin H→ℕ) (p:ℕ):
    (CellAddressWriter.addressesFrom i sizes ranks p).length=H-i.val:=by
  rw [CellAddressWriter.addressesFrom,List.length_cons]
  by_cases hi:i.val+1<H
  · rw [dite_eq_left hi,addr_count ⟨i.val+1,hi⟩];change H-(i.val+1)+1=H-i.val;omega
  · rw [dite_eq_right hi];simp;omega
termination_by H-i.val
decreasing_by omega
theorem width_bound {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (W:ℕ) (hs:∀j,sizes j≤W):
    CellAddressRecount.width hH sizes≤H*W:=by
  unfold CellAddressRecount.width
  rw [CellAddressWriter.totalWidth]
  simp only [List.drop_zero,Nat.zero_add]
  have h:=sum_bound (List.ofFn sizes) W (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hs i)
  simpa using h
def addrRecountP (H W:ℕ):ℕ:=H*(2*((H+2)*W)+12)+(H*(H*W+2)+1)+2+
  (2*(H*W)+3+(H*(3*(H*W)+5)+2)+(2*W+3)+(7*W+3)+1)+1
theorem addr_recount_price {H:ℕ} (hH:0<H) (sizes ranks:Fin H→ℕ) (E:List Recount.Request) (W:ℕ)
    (hs:∀j,sizes j≤W) (hr:∀j,ranks j<sizes j) (hE:(Recount.recountWire E).length≤W):
    CellAddressRecount.price hH sizes ranks E≤addrRecountP H W:=by
  have hp:=addr_price (⟨0,hH⟩:Fin H) sizes ranks 0 W hs (fun j=>(hr j).le.trans (hs j))
  have hw:=width_bound hH sizes W hs
  have hc:(CellAddressRecount.cell hH sizes ranks).length=H:=by
    unfold CellAddressRecount.cell
    simpa using addr_count (⟨0,hH⟩:Fin H) sizes ranks 0
  have hfit:∀x∈CellAddressRecount.cell hH sizes ranks,x≤H*W:=by
    intro x hx
    exact (CellAddressWriter.addresses_fit ⟨0,hH⟩ sizes ranks 0 hr x hx).le.trans hw
  have hcell:(Recount.cellWire (CellAddressRecount.cell hH sizes ranks)).length≤H*(H*W+2)+1:=by
    unfold Recount.cellWire
    have hh:=flat_length (CellAddressRecount.cell hH sizes ranks) Recount.addrWire (H*W+2) (by intro x hx;simp [Recount.addrWire];have:=hfit x hx;omega)
    rw [hc] at hh
    rw [List.length_append]
    change _+1≤_
    omega
  have hmask:CellMaskSet.price (CellAddressRecount.cell hH sizes ranks)≤H*(3*(H*W)+5):=by
    unfold CellMaskSet.price
    have h:=map_sum_bound (CellAddressRecount.cell hH sizes ranks) (fun i=>3*i+5) (3*(H*W)+5) (by intro x hx;have:=hfit x hx;omega)
    rwa [hc] at h
  have hclock:=Recount.clock_le E
  unfold CellAddressRecount.price addrRecountP
  simp only [Nat.sub_zero,Nat.zero_add] at hp
  omega
def evalP (H W:ℕ):ℕ:=H*lookupP W+1+addrRecountP H W+
    (H*((W+1)^H*(2*W+3)+2*W+5)+2*W^H+11)+1
theorem eval_price_bound {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀i,idx i<(axes i).length)
    (E:List Recount.Request) (W:ℕ) (hs:∀j,sizes j≤W) (hl:∀j,(axes j).length≤W)
    (hfit:∀j,∀x∈axes j,x<sizes j) (hE:(Recount.recountWire E).length≤W):
    GridSiteEval.price hH idx sizes axes hv E≤evalP H W:=by
  let rank:=GridRankSelection.selected idx axes hv
  have hr:∀i,rank i<sizes i:=fun i=>hfit i _ (List.getElem_mem (hv i))
  have hrW:∀i,rank i≤W:=fun i=>(hr i).le.trans (hs i)
  have h0:=rank_price (⟨0,hH⟩:Fin H) idx axes hv W hl (fun i x hx=>(hfit i x hx).le.trans (hs i))
  have h1:=addr_recount_price hH sizes rank E W hs hr hE
  have h2:=LocalAddressChain.price_bound (⟨0,hH⟩:Fin H) 0 W sizes rank hs hrW
  have ha:=address_lt (List.ofFn sizes) (List.ofFn rank) (LocalGridMembership.valid_ofFn sizes (fun i=>⟨rank i,hr i⟩))
  have hp: (List.ofFn sizes).prod≤W^H:=by
    have h:=prod_bound (List.ofFn sizes) W (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hs i)
    simpa using h
  change _≤H*lookupP W at h0
  simp only [Nat.sub_zero,Nat.zero_add,Nat.one_mul] at h2
  change GridRankSelection.suffixPrice ⟨0,hH⟩ idx axes hv+1+CellAddressRecount.price hH sizes rank E+
    (LocalAddressChain.priceFrom ⟨0,hH⟩ 0 sizes rank+2*LocalDense.address (List.ofFn sizes) (List.ofFn rank)+11)+1≤evalP H W
  unfold evalP
  omega
theorem drain_price_bound {D:ℕ} (i:Fin D) (s:Fin D→List Bool) (W:ℕ) (hs:∀j,(s j).length≤W):
    LocalRouteDrain.priceFrom i s≤(D-i.val)*(W+1)+1:=by
  rw [LocalRouteDrain.priceFrom]
  have h:=hs i
  by_cases hi:i.val+1<D
  · rw [dite_eq_left hi]
    have hh:=drain_price_bound ⟨i.val+1,hi⟩ s W hs
    change _≤(D-(i.val+1))*(W+1)+1 at hh
    rw [show D-i.val=(D-(i.val+1))+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  · rw [dite_eq_right hi]
    have he:D-i.val=1:=by omega
    rw [he,Nat.one_mul]
    omega
termination_by D-i.val
decreasing_by omega
theorem clear_sizes {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀i,idx i<(axes i).length)
    (E:List Recount.Request) (P:List ℕ→Bool) (W:ℕ) (hs:∀j,sizes j≤W)
    (hfit:∀j,∀x∈axes j,x<sizes j):
    let s:=(GridSiteEval.output hH idx sizes axes hv E P).stk
    let s':=Function.update (Function.update s GridSiteClean.marksBank []) GridSiteClean.hitBank []
    ∀i:Fin (H+2),(s' (GridSiteClean.clearBank H i)).length≤H*W+W:=by
  intro s s' i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · have hr:=hfit j _ (List.getElem_mem (hv j))
    have hh:=hs j
    simp [s',s,GridSiteClean.clearBank,GridSiteClean.marksBank,GridSiteClean.hitBank,GridSiteEval.output,GridSiteEval.owners,GridRankSelection.owners,GridRankSelection.selected,RowLookup.tokens,Function.update]
    omega
  · have hw:=width_bound hH sizes W hs
    fin_cases j <;>
      simp [s',s,GridSiteClean.clearBank,GridSiteClean.zeroBank,GridSiteClean.rowBank,GridSiteClean.marksBank,GridSiteClean.hitBank,GridSiteEval.output,GridSiteEval.owners,CellAddressRecount.output,CellAddressRecount.owners,CellMaskRecount.output,CellMaskRecount.owners,Recount.owners,RowLookup.owners,CellMaskSet.setAll_length,Function.update] <;> omega
theorem marks_length {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀i,idx i<(axes i).length)
    (E:List Recount.Request):
    (GridSiteClean.siteMarks hH idx sizes axes hv E).length=E.length:=by
  simp [GridSiteClean.siteMarks,CellAddressRecount.output,CellAddressRecount.owners,CellMaskRecount.output,CellMaskRecount.owners,Recount.owners]
def stepP (H W:ℕ):ℕ:=evalP H W+W+1+2+((H+2)*(H*W+W+1)+1)+1+H*(W+2)+2
theorem step_price_bound {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀i,0<(axes i).length)
    (E:List Recount.Request) (P:List ℕ→Bool) (W n:ℕ) (hs:∀j,sizes j≤W) (hl:∀j,(axes j).length≤W)
    (hfit:∀j,∀x∈axes j,x<sizes j) (hE:(Recount.recountWire E).length≤W) (hEC:E.length≤W):
    GridSiteLoop.stepPrice hH sizes axes ha E P W n≤stepP H W:=by
  let idx:=GridSiteLoop.index (iterate (initialState (GridSiteLoop.radices axes)) n)
  let hv:=GridSiteLoop.valid_index axes ha n
  let s:=(GridSiteEval.output hH idx sizes axes hv E P).stk
  let s':=Function.update (Function.update s GridSiteClean.marksBank []) GridSiteClean.hitBank []
  have hp:=eval_price_bound hH idx sizes axes hv E W hs hl hfit hE
  have hd:=drain_price_bound (⟨0,by omega⟩:Fin (H+2)) (fun i=>s' (GridSiteClean.clearBank H i)) (H*W+W) (clear_sizes hH idx sizes axes hv E P W hs hfit)
  change _≤(H+2)*(H*W+W+1)+1 at hd
  have hm:=marks_length hH idx sizes axes hv E
  change GridSiteEval.price hH idx sizes axes hv E+(GridSiteClean.siteMarks hH idx sizes axes hv E).length+1+2+
    LocalRouteDrain.priceFrom (⟨0,by omega⟩:Fin (H+2)) (fun i=>s' (GridSiteClean.clearBank H i))+1+H*(W+2)+2≤stepP H W
  unfold stepP
  omega
theorem run_price_bound {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀i,0<(axes i).length)
    (E:List Recount.Request) (P:List ℕ→Bool) (W n k:ℕ) (hs:∀j,sizes j≤W) (hl:∀j,(axes j).length≤W)
    (hfit:∀j,∀x∈axes j,x<sizes j) (hE:(Recount.recountWire E).length≤W) (hEC:E.length≤W):
    GridSiteLoop.runPrice hH sizes axes ha E P W n k≤k*stepP H W:=by
  induction k generalizing n with
  | zero=>simp [GridSiteLoop.runPrice]
  | succ k ih=>
    simp only [GridSiteLoop.runPrice,Nat.succ_mul]
    have hp:=step_price_bound hH sizes axes ha E P W n hs hl hfit hE hEC
    have h:=ih (n+1)
    omega
end SharpSparseBases.Algorithm.Binary.GridSiteClock
