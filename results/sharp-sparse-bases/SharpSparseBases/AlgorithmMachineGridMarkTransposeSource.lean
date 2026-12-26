module
public import SharpSparseBases.AlgorithmMachineGridMarkTranspose
public import SharpSparseBases.AlgorithmMachineGridSiteOrder
public import SharpSparseBases.AlgorithmMachineGridProjectionMeaning
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridMarkTranspose
open Turing ConditionalTM2 LocalOdometer LocalDense GridProjectionMeaning
def pred {N C:ℕ} (M:Fin N→Fin C→Bool) : List ℕ→Bool
 | [y,c]=>if hy:y<N then if hc:c<C then M ⟨y,hy⟩ ⟨c,hc⟩ else false else false
 | _=>false
theorem rad_pos {N C:ℕ} (hN:0<N) (hC:0<C):∀i,0<rad N C i:=by intro i;fin_cases i <;> simp [rad,hN,hC]
theorem rad_cap {N C:ℕ} (hN:0<N) (hC:0<C):capacity (initialState (rad N C))=N*C:=by
  rw [initial_capacity _ (rad_pos hN hC)]
  simp [rad,List.ofFn_succ]
theorem data_exact {N C:ℕ} (M:Fin N→Fin C→Bool):
    LocalDense.table (pred M) (List.ofFn (rad N C))=(List.ofFn (fun y:Fin N=>List.ofFn (M y))).flatten := by
  rw [product_flatten]
  have h:List.ofFn (rad N C)=[N,C]:=by simp [rad,List.ofFn_succ]
  rw [h]
  apply List.ext_getElem (by simp [LocalDense.table,keys_length])
  intro n hn hn'
  let z:Fin (N*C):=⟨n,by simpa using hn'⟩
  let v:Fin N×Fin C:=finProdFinEquiv.symm z
  have hv:v.1.val*C+v.2.val=n:=by
    have he:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply z)
    simpa [v,z,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using he
  have hk:Valid [N,C] [v.1.val,v.2.val]:=by simp [Valid,v.1.isLt,v.2.isLt]
  have hkey:=keys_at [N,C] [v.1.val,v.2.val] hk
  simp only [LocalDense.address,List.prod_cons,List.prod_nil,Nat.mul_one,Nat.add_zero] at hkey
  rw [hv,List.getElem?_eq_getElem (by simpa [LocalDense.table] using hn)] at hkey
  simp only [Option.some.injEq] at hkey
  change ((keys [N,C]).map (pred M))[n]'(show n<((keys [N,C]).map (pred M)).length from hn)=_
  rw [List.getElem_map,hkey,List.getElem_ofFn]
  change pred M [v.1.val,v.2.val]=M v.1 v.2
  simp only [pred,dite_eq_left v.1.isLt,dite_eq_left v.2.isLt]
theorem bit_exact {N C:ℕ} (M:Fin N→Fin C→Bool) (hN:0<N) (hC:0<C) (n:ℕ) (hn:n<C*N):
    bitAt (rad N C) (pred M) n =
      let z:Fin (C*N):=⟨n,hn⟩;let v:Fin C×Fin N:=finProdFinEquiv.symm z;M v.2 v.1 := by
  let z:Fin (C*N):=⟨n,hn⟩
  let v:Fin C×Fin N:=finProdFinEquiv.symm z
  change _=M v.2 v.1
  let r:=rad N C
  let s:=iterate (initialState r) n
  let a:∀i,Fin (r i):=fun i=>⟨digits s i,by
    have h:=iterate_radix (initialState r) n i
    rw [initial_radix _ (rad_pos hN hC)] at h
    unfold radix at h
    change (s.1 i).length+(s.2 i).length+1=r i at h
    unfold digits;omega⟩
  have hs:s=digitState r a:=GridSiteLoop.state_digits r (rad_pos hN hC) n
  have hrank:=rank_address_reverse r a
  rw [←hs,iterate_rank r n (by rw [rad_cap hN hC,Nat.mul_comm];exact hn)] at hrank
  have hh:n=(digits s 1)*N+(digits s 0):=by
    simpa [r,rad,List.ofFn_succ,LocalDense.address,a,digits] using hrank
  have h0:digits s 0<N:=by simpa [r,rad,a] using (a 0).isLt
  have h1:digits s 1<C:=by simpa [r,rad,a] using (a 1).isLt
  have hv:v.1.val*N+v.2.val=n:=by
    have he:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply z)
    simpa [v,z,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using he
  have e1:digits s 1=v.1.val:=by
    have h:=Nat.div_add_mod n N
    have ha:(digits s 1*N+digits s 0)/N=digits s 1:=by rw [Nat.mul_comm,Nat.mul_add_div hN,Nat.div_eq_of_lt h0,Nat.add_zero]
    have hb:(v.1.val*N+v.2.val)/N=v.1.val:=by rw [Nat.mul_comm,Nat.mul_add_div hN,Nat.div_eq_of_lt v.2.isLt,Nat.add_zero]
    rw [←hh] at ha;rw [hv] at hb;omega
  have e0:digits s 0=v.2.val:=by rw [e1] at hh;omega
  change pred M (List.ofFn (digits s))=_
  simp [List.ofFn_succ,pred,e1,e0,v.1.isLt,v.2.isLt]
theorem bits_length (r:Fin 2→ℕ) (P:List ℕ→Bool) (n k:ℕ):(outputBits r P n k).length=k:=by
  induction k generalizing n with | zero=>rfl | succ k ih=>simp [outputBits,ih]
theorem bits_get (r:Fin 2→ℕ) (P:List ℕ→Bool) (n k j:ℕ) (hj:j<k):
    (outputBits r P n k)[j]'(by rwa [bits_length])=bitAt r P (n+j):=by
  induction k generalizing n j with
  | zero=>omega
  | succ k ih=>cases j with
    | zero=>simp [outputBits]
    | succ j=>simpa [outputBits,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n+1) j (by omega)
theorem output_exact {N C:ℕ} (M:Fin N→Fin C→Bool) (hN:0<N) (hC:0<C):
    outputBits (rad N C) (pred M) 0 (capacity (initialState (rad N C))) =
      (List.ofFn (fun c:Fin C=>List.ofFn (fun y:Fin N=>M y c))).flatten:=by
  rw [rad_cap hN hC,Nat.mul_comm N C,product_flatten]
  apply List.ext_getElem (by simp [bits_length])
  intro j hj hj'
  have h:j<C*N:=by simpa using hj'
  rw [bits_get _ _ _ _ _ h,Nat.zero_add,List.getElem_ofFn]
  exact bit_exact M hN hC j h
theorem encoded_source {N C:ℕ} (M:Fin N→Fin C→Bool) (hN:0<N) (hC:0<C) (U:ℕ) (hU:∀i,rad N C i≤U):
    let r:=rad N C
    let data:=(List.ofFn (fun y:Fin N=>List.ofFn (M y))).flatten
    let out:=(List.ofFn (fun c:Fin C=>List.ofFn (fun y:Fin N=>M y c))).flatten
    ∃ t≤runPrice r U 0 (N*C)+out.length+2,Ticks (TM2.step machine) t (cfg start none (initialState r) r data [] [] [])
      ⟨none,none,owners (iterate (initialState r) (N*C)) r data [] out []⟩:=by
  intro r data out
  obtain ⟨t,ht,h⟩:=encoded r (rad_pos hN hC) U hU (pred M)
  rw [data_exact,output_exact M hN hC,rad_cap hN hC] at h
  rw [output_exact M hN hC,rad_cap hN hC] at ht
  exact ⟨t,ht,h⟩
end SharpSparseBases.Algorithm.Binary.GridMarkTranspose
