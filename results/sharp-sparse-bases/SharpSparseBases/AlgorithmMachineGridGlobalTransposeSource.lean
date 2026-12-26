module
public import SharpSparseBases.AlgorithmMachineGridGlobalTranspose
public import SharpSparseBases.AlgorithmMachineGridProjectedLoopSource
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGlobalTranspose
open Turing ConditionalTM2 LocalOdometer LocalDense GridProjectionMeaning GridChosenSource
def pred {R N C:ℕ} (M:Fin R→Fin N→Fin C→Bool):List ℕ→Bool
 | [x,y,c]=>if hx:x<R then if hy:y<N then if hc:c<C then M ⟨x,hx⟩ ⟨y,hy⟩ ⟨c,hc⟩ else false else false else false
 | _=>false
def rawWord {R N C:ℕ} (M:Fin R→Fin N→Fin C→Bool):List Bool:=
  (List.ofFn (fun x:Fin R=>(List.ofFn (fun y:Fin N=>List.ofFn (M x y))).flatten)).flatten
def outWord {R N C:ℕ} (M:Fin R→Fin N→Fin C→Bool):List Bool:=rawWord (fun x c y=>M x y c)
theorem keys3 (R N C:ℕ):keys [R,N,C]=
    (List.ofFn (fun x:Fin R=>(List.ofFn (fun y:Fin N=>List.ofFn (fun c:Fin C=>[x.val,y.val,c.val]))).flatten)).flatten:=by
  rw [keys,←range_projection R]
  rw [show List.ofFn (fun i:Fin R=>i.val)=(List.ofFn (id:Fin R→Fin R)).map Fin.val by simp [List.map_ofFn],List.flatMap_map]
  rw [List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  simp only [Function.comp_apply]
  rw [keys,←range_projection N]
  rw [show List.ofFn (fun i:Fin N=>i.val)=(List.ofFn (id:Fin N→Fin N)).map Fin.val by simp [List.map_ofFn],List.flatMap_map]
  rw [List.map_flatMap,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext y
  simp only [Function.comp_apply,List.map_map]
  rw [keys,←range_projection C]
  simp [keys,List.flatMap_def,List.map_ofFn,Function.comp_def]
  have hm (l:List (List ℕ)):(l.map (fun a=>[a])).flatten=l:=by induction l with | nil=>rfl | cons a l ih=>simp [ih]
  -- flatten of one-element blocks
  simpa [List.map_ofFn,Function.comp_def] using hm (List.ofFn (fun c:Fin C=>[x.val,y.val,c.val]))
theorem raw_exact {R N C:ℕ} (M:Fin R→Fin N→Fin C→Bool):
    LocalDense.table (pred M) (List.ofFn (rad R N C))=rawWord M:=by
  have he:List.ofFn (rad R N C)=[R,N,C]:=by simp [rad,List.ofFn_succ]
  rw [he,LocalDense.table,keys3]
  unfold rawWord
  rw [List.map_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  simp only [Function.comp_apply]
  rw [List.map_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext y
  rw [Function.comp_apply,List.map_ofFn]
  apply congrArg List.ofFn
  funext c
  change pred M [x.val,y.val,c.val]=M x y c
  simp only [pred,dite_eq_left x.isLt,dite_eq_left y.isLt,dite_eq_left c.isLt]
def outPred {R N C:ℕ} (M:Fin R→Fin N→Fin C→Bool):List ℕ→Bool
 | [x,c,y]=>pred M [x,y,c]
 | _=>false
theorem outPred_eq {R N C:ℕ} (M:Fin R→Fin N→Fin C→Bool):
    outPred M=pred (fun x c y=>M x y c):=by
  funext xs
  cases xs with
  | nil=>rfl
  | cons x xs=>cases xs with
    | nil=>rfl
    | cons c xs=>cases xs with
      | nil=>rfl
      | cons y xs=>cases xs with
        | cons z zs=>rfl
        | nil=>
          simp only [outPred,pred]
          by_cases hx:x<R <;> by_cases hy:y<N <;> by_cases hc:c<C <;> simp [hx,hy,hc]
theorem rad_pos {R N C:ℕ} (hR:0<R) (hN:0<N) (hC:0<C):∀i,0<rad R N C i:=by intro i;fin_cases i <;> simp [rad,hR,hN,hC]
theorem rad_cap {R N C:ℕ} (hR:0<R) (hN:0<N) (hC:0<C):
    capacity (initialState (odRad (rad R N C)))=R*C*N:=by
  rw [initial_capacity (odRad (rad R N C)) (fun i=>rad_pos hR hN hC (slotAxis i))]
  simp [odRad,rad,slotAxis,List.ofFn_succ,Nat.mul_comm,Nat.mul_left_comm]
theorem actual_output_key {R N C:ℕ} (hR:0<R) (hN:0<N) (hC:0<C) (n:ℕ)
    (hn:n<R*C*N):
    let r:=rad R N C
    let s:=iterate (initialState (odRad r)) n
    (keys [R,C,N])[n]?=some [digits s 0,digits s 2,digits s 1]:=by
  intro r s
  let a:∀i,Fin (odRad r i):=fun i=>⟨(s.1 i).length,by
    have h:=iterate_radix (initialState (odRad r)) n i
    rw [initial_radix (odRad r) (fun i=>rad_pos hR hN hC (slotAxis i))] at h
    unfold radix at h
    change (s.1 i).length+(s.2 i).length+1=odRad r i at h
    omega⟩
  have hs:s=digitState (odRad r) a:=GridSiteLoop.state_digits (odRad r) (fun i=>rad_pos hR hN hC (slotAxis i)) n
  have hrank:=rank_address_reverse (odRad r) a
  rw [←hs,iterate_rank (odRad r) n (by rwa [rad_cap hR hN hC])] at hrank
  have haddress:address [R,C,N] [digits s 0,digits s 2,digits s 1]=n:=by
    simpa [r,rad,odRad,slotAxis,invAxis,digits,List.ofFn_succ,a] using hrank.symm
  have h0:digits s 0<R:=by simpa [r,odRad,rad,slotAxis,invAxis,digits,a] using (a 2).isLt
  have h1:digits s 1<N:=by simpa [r,odRad,rad,slotAxis,invAxis,digits,a] using (a 0).isLt
  have h2:digits s 2<C:=by simpa [r,odRad,rad,slotAxis,invAxis,digits,a] using (a 1).isLt
  have hk:=keys_at [R,C,N] [digits s 0,digits s 2,digits s 1] (by simp [Valid,h0,h1,h2])
  rwa [haddress] at hk
theorem bits_length (r:Fin 3→ℕ) (P:List ℕ→Bool) (n k:ℕ):(outputBits r P n k).length=k:=by
  induction k generalizing n with | zero=>rfl | succ k ih=>simp [outputBits,ih]
theorem bits_get (r:Fin 3→ℕ) (P:List ℕ→Bool) (n k j:ℕ) (hj:j<k):
    (outputBits r P n k)[j]'(by rwa [bits_length])=bitAt r P (n+j):=by
  induction k generalizing n j with
  | zero=>omega
  | succ k ih=>cases j with
    | zero=>simp [outputBits]
    | succ j=>simpa [outputBits,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n+1) j (by omega)
theorem output_exact {R N C:ℕ} (M:Fin R→Fin N→Fin C→Bool) (hR:0<R) (hN:0<N) (hC:0<C):
    outputBits (rad R N C) (pred M) 0 (capacity (initialState (odRad (rad R N C))))=outWord M:=by
  rw [rad_cap hR hN hC]
  unfold outWord
  rw [←raw_exact (fun x c y=>M x y c),←outPred_eq M]
  have he:List.ofFn (rad R C N)=[R,C,N]:=by simp [rad,List.ofFn_succ]
  rw [he]
  apply List.ext_getElem (by simp [bits_length,LocalDense.table,keys_length,Nat.mul_assoc])
  intro j hj hj'
  have h:j<R*C*N:=by simpa [LocalDense.table,keys_length,Nat.mul_assoc] using hj'
  have hk:=actual_output_key hR hN hC j h
  rw [List.getElem?_eq_getElem (by simpa [keys_length,Nat.mul_assoc] using h)] at hk
  have hk':(keys [R,C,N])[j]'(by simpa [keys_length,Nat.mul_assoc] using h)=[digits (iterate (initialState (odRad (rad R N C))) j) 0,digits (iterate (initialState (odRad (rad R N C))) j) 2,digits (iterate (initialState (odRad (rad R N C))) j) 1]:=Option.some.inj hk
  rw [bits_get _ _ _ _ _ h,Nat.zero_add]
  change _=((keys [R,C,N]).map (outPred M))[j]'(show j<((keys [R,C,N]).map (outPred M)).length from hj')
  rw [List.getElem_map,hk']
  simp [bitAt,List.ofFn_succ,outPred]
theorem encoded_source {R N C:ℕ} (M:Fin R→Fin N→Fin C→Bool) (hR:0<R) (hN:0<N) (hC:0<C) (U:ℕ) (hU:∀i,rad R N C i≤U):
    let r:=rad R N C
    let cap:=R*C*N
    ∃ t≤runPrice r U 0 cap+(outWord M).length+2,Ticks (TM2.step machine) t
      (cfg start none (initialState (odRad r)) r (rawWord M) [] [] [])
      ⟨none,none,owners (iterate (initialState (odRad r)) cap) r (rawWord M) [] (outWord M) []⟩ :=by
  intro r cap
  obtain ⟨t,ht,h⟩:=encoded r (rad_pos hR hN hC) U hU (pred M)
  rw [raw_exact,output_exact M hR hN hC,rad_cap hR hN hC] at h
  rw [output_exact M hR hN hC,rad_cap hR hN hC] at ht
  exact ⟨t,ht,h⟩
end SharpSparseBases.Algorithm.Binary.GridGlobalTranspose
