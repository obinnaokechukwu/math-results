module
public import SharpSparseBases.AlgorithmMachineLocalEnumeration
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalOdometer

theorem rankFrom_digits {K:ℕ} (i:Fin K) (L H L' H':Banks K)
    (hr:∀j,radix L H j=radix L' H' j)
    (he:rankFrom i L H=rankFrom i L' H') (j:Fin K) (hj:i.val≤j.val):
    (L j).length=(L' j).length := by
  rw [rankFrom,rankFrom,←hr i] at he
  have hL:(L i).length<radix L H i:=by unfold radix;omega
  have hL':(L' i).length<radix L H i:=by rw [hr];unfold radix;omega
  have hlen: (L i).length=(L' i).length:=by
    have hm:=congrArg (fun n=>n%radix L H i) he
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hL,Nat.mod_eq_of_lt hL'] using hm
  by_cases hji:j=i
  · subst j;exact hlen
  · have hi:i.val+1<K:=by
      have hh:j.val≠i.val:=fun h=>hji (Fin.ext h)
      omega
    rw [dite_eq_left hi,dite_eq_left hi] at he
    have hProd:radix L H i * rankFrom ⟨i.val+1,hi⟩ L H =
        radix L H i * rankFrom ⟨i.val+1,hi⟩ L' H':=by omega
    have hp:0<radix L H i:=by unfold radix;omega
    have he':rankFrom ⟨i.val+1,hi⟩ L H=rankFrom ⟨i.val+1,hi⟩ L' H':=Nat.mul_left_cancel hp hProd
    exact rankFrom_digits ⟨i.val+1,hi⟩ L H L' H' hr he' j (by
      change i.val+1≤j.val
      have hh:j.val≠i.val:=fun h=>hji (Fin.ext h)
      omega)
termination_by K-i.val
decreasing_by omega

theorem rank_digits {K:ℕ} (s t:State K) (hr:∀j,radix s.1 s.2 j=radix t.1 t.2 j)
    (he:rank s=rank t) (j:Fin K):(s.1 j).length=(t.1 j).length := by
  have hK:0<K:=by have:=j.isLt;omega
  simp only [rank,dite_eq_left hK] at he
  exact rankFrom_digits ⟨0,hK⟩ _ _ _ _ hr he j (Nat.zero_le _)

def digitState {K:ℕ} (r:Fin K→ℕ) (x:∀i,Fin (r i)):State K :=
  (fun i=>List.replicate (x i).val false,fun i=>List.replicate (r i-(x i).val-1) false)

theorem digitState_radix {K:ℕ} (r:Fin K→ℕ) (x:∀i,Fin (r i)) (j:Fin K):
    radix (digitState r x).1 (digitState r x).2 j=r j:=by
  simp [digitState,radix]
  have: (x j).val<r j:=(x j).isLt
  omega

theorem capacity_congr {K:ℕ} (s t:State K) (h:∀j,radix s.1 s.2 j=radix t.1 t.2 j):
    capacity s=capacity t:=by
  by_cases hK:0<K
  · simp only [capacity,dite_eq_left hK];exact capacityFrom_congr_radix _ _ _ _ _ h
  · simp [capacity,hK]

theorem exhaustive_digits {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (x:∀i,Fin (r i)):
    ∃! n:ℕ,n<capacity (initialState r) ∧
      ∀j,( (iterate (initialState r) n).1 j).length=(x j).val := by
  let t:=digitState r x
  let n:=rank t
  have hcap:capacity t=capacity (initialState r):=capacity_congr _ _ (fun j=>by
    rw [digitState_radix,initial_radix r hr])
  have hn:n<capacity (initialState r):=by rw [←hcap];exact rank_lt_capacity t
  have hrad (m:ℕ) (j:Fin K):
      radix (iterate (initialState r) m).1 (iterate (initialState r) m).2 j=radix t.1 t.2 j:=by
    rw [iterate_radix,initial_radix r hr,digitState_radix]
  refine ⟨n,⟨hn,?_⟩,?_⟩
  · intro j
    have h:=rank_digits _ t (hrad n) (iterate_rank r n hn) j
    simpa [t,digitState] using h
  · intro m hm
    have hrank:rank (iterate (initialState r) m)=rank t:=by
      -- identical low lengths and radices imply the same physical rank.
      have aux (i:Fin K):rankFrom i (iterate (initialState r) m).1 (iterate (initialState r) m).2 =
          rankFrom i t.1 t.2 := by
        have hL:∀j,((iterate (initialState r) m).1 j).length=(t.1 j).length:=by
          intro j;simpa [t,digitState] using hm.2 j
        -- Establish equality recursively on the remaining coordinate count.
        generalize hh:K-i.val=k
        induction k using Nat.strong_induction_on generalizing i with
        | ind k ih=>
          rw [rankFrom,rankFrom,hL,hrad]
          by_cases hi:i.val+1<K
          · rw [dite_eq_left hi,dite_eq_left hi]
            rw [ih (K-(i.val+1)) (by omega) ⟨i.val+1,hi⟩ rfl]
          · simp [hi]
      by_cases hK:0<K
      · simp only [rank,dite_eq_left hK];exact aux ⟨0,hK⟩
      · simp [rank,hK]
    rw [iterate_rank r m hm.1] at hrank
    exact hrank

end SharpSparseBases.Algorithm.Binary.LocalOdometer
