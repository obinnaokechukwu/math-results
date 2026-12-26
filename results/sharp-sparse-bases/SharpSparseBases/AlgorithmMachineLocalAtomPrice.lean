module
public import SharpSparseBases.AlgorithmMachineLocalRoutedAtom
public import SharpSparseBases.AlgorithmMachineLocalAddressPrice
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalRoutedAtom

theorem copy_price_bound {S D:ℕ} (route:Fin D→Fin S) (i:Fin D) (src:Fin S→List Bool)
    (U:ℕ) (h:∀j,(src j).length≤U):
    LocalRouteCopy.priceFrom route i src≤(D-i.val)*(2*U+4)+1:=by
  rw [LocalRouteCopy.priceFrom]
  by_cases hi:i.val+1<D
  · rw [dite_eq_left hi]
    have hh:=copy_price_bound route ⟨i.val+1,hi⟩ src U h
    have he:D-i.val=(D-(i.val+1))+1:=by omega
    rw [he,Nat.add_mul,Nat.one_mul]
    have :=h (route i)
    simp only at hh; omega
  · rw [dite_eq_right hi,show D-i.val=1 by omega,Nat.one_mul]
    have :=h (route i)
    omega
termination_by D-i.val
decreasing_by omega

theorem drain_price_bound {D:ℕ} (i:Fin D) (dest:Fin D→List Bool) (U:ℕ)
    (h:∀j,(dest j).length≤U):
    LocalRouteDrain.priceFrom i dest≤(D-i.val)*(U+1)+1:=by
  rw [LocalRouteDrain.priceFrom]
  by_cases hi:i.val+1<D
  · rw [dite_eq_left hi]
    have hh:=drain_price_bound ⟨i.val+1,hi⟩ dest U h
    have he:D-i.val=(D-(i.val+1))+1:=by omega
    rw [he,Nat.add_mul,Nat.one_mul]
    have :=h i
    simp only at hh; omega
  · rw [dite_eq_right hi,show D-i.val=1 by omega,Nat.one_mul]
    have :=h i
    omega
termination_by D-i.val
decreasing_by omega

theorem prod_bound (ns:List ℕ) (U:ℕ) (h:∀x∈ns,x≤U):ns.prod≤U^ns.length:=by
  induction ns with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih fun y hy=>h y (by simp [hy]))

theorem address_bound {K:ℕ} (rad digit:Fin K→ℕ) (U:ℕ) (hr:∀i,rad i≤U)
    (h:LocalDense.Valid (List.ofFn rad) (List.ofFn digit)):
    LocalDense.address (List.ofFn rad) (List.ofFn digit)≤U^K:=by
  have hh:=LocalDense.address_lt _ _ h
  have hp:=prod_bound (List.ofFn rad) U (fun x hx=>by
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hx
    rw [←hi];exact hr i)
  simp only [List.length_ofFn] at hp
  omega

def siteBound (K U:ℕ):ℕ:=K*((U+1)^K*(2*U+3)+2*U+5)+2*U^K+12

theorem conj_price_bound {J K:ℕ} (hk:0<K) (i:Fin J) (rad:Fin K→ℕ)
    (digits:Fin J→Fin K→ℕ) (U:ℕ) (hr:∀j,rad j≤U) (hd:∀j k,digits j k≤U)
    (h:∀j,LocalDense.Valid (List.ofFn rad) (List.ofFn (digits j))):
    LocalConjunction.priceFrom hk i rad digits≤(J-i.val)*siteBound K U+1:=by
  rw [LocalConjunction.priceFrom]
  have h₁:=LocalAddressChain.price_bound ⟨0,hk⟩ 0 U rad (digits i) hr (hd i)
  simp only [Nat.sub_zero,Nat.zero_add,Nat.one_mul] at h₁
  have h₂:=address_bound rad (digits i) U hr (h i)
  have hs:LocalAddressChain.priceFrom ⟨0,hk⟩ 0 rad (digits i)+2*LocalDense.address (List.ofFn rad) (List.ofFn (digits i))+12≤siteBound K U:=by
    unfold siteBound
    omega
  by_cases hi:i.val+1<J
  · rw [dite_eq_left hi]
    have hh:=conj_price_bound hk ⟨i.val+1,hi⟩ rad digits U hr hd h
    have he:J-i.val=(J-(i.val+1))+1:=by omega
    rw [he,Nat.add_mul,Nat.one_mul]
    simp only at hh; omega
  · rw [dite_eq_right hi,show J-i.val=1 by omega,Nat.one_mul]
    omega
termination_by J-i.val
decreasing_by omega

def clockBound (J K U:ℕ):ℕ:=(J*K)*(2*U+4)+1+J*siteBound K U+1+(J*K)*(U+1)+1+1

theorem clock_bound {S J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin S)
    (values:Fin S→ℕ) (rad:Fin K→ℕ) (U:ℕ)
    (hv:∀j,values j≤U) (hr:∀j,rad j≤U)
    (h:∀j,LocalDense.Valid (List.ofFn rad) (List.ofFn (routed route values j))) :
    clock hj hk route values rad≤clockBound J K U:=by
  unfold clock clockBound
  have h₁:=copy_price_bound route ⟨0,Nat.mul_pos hj hk⟩ (fun j=>tokens (values j)) U (by
    intro j;simpa [LocalUnaryAddress.tokens] using hv j)
  have h₂:=conj_price_bound hk ⟨0,hj⟩ rad (routed route values) U hr (fun j k=>hv _) h
  have h₃:=drain_price_bound ⟨0,Nat.mul_pos hj hk⟩ (fun j=>tokens (values (route j))) U (by
    intro j;simpa [LocalUnaryAddress.tokens] using hv (route j))
  simp only [Nat.sub_zero] at h₁ h₂ h₃
  omega

end SharpSparseBases.Algorithm.Binary.LocalRoutedAtom
