module
public import SharpSparseBases.AlgorithmMachineLocalRankBijection
public import SharpSparseBases.AlgorithmMachineLocalDense
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalOdometer
open LocalDense

def fastAddress : List ℕ→List ℕ→ℕ
  | r::rs,x::xs=>x+r*fastAddress rs xs
  | _,_=>0

theorem address_append (rs xs:List ℕ) (h:xs.length=rs.length) (r x:ℕ):
    address (rs++[r]) (xs++[x])=r*address rs xs+x := by
  induction rs generalizing xs with
  | nil=>cases xs <;> simp_all [address]
  | cons n rs ih=>
    cases xs with
    | nil=>simp at h
    | cons k xs=>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp [address,ih xs h,List.prod_append]
      ring

theorem address_reverse (rs xs:List ℕ) (h:xs.length=rs.length):
    address rs.reverse xs.reverse=fastAddress rs xs:=by
  induction rs generalizing xs with
  | nil=>cases xs <;> simp_all [address,fastAddress]
  | cons r rs ih=>
    cases xs with
    | nil=>simp at h
    | cons x xs=>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.reverse_cons,fastAddress]
      rw [address_append _ _ (by simpa using h),ih xs h]
      omega

theorem rankFrom_fast {K:ℕ} (r:Fin K→ℕ) (x:∀i,Fin (r i)) (i:Fin K):
    rankFrom i (digitState r x).1 (digitState r x).2 =
      fastAddress ((List.ofFn r).drop i.val) ((List.ofFn fun j=>(x j).val).drop i.val) := by
  have hi:i.val<(List.ofFn r).length:=by simp
  have hj:i.val<(List.ofFn fun j=>(x j).val).length:=by simp
  rw [rankFrom,List.drop_eq_getElem_cons hi,List.drop_eq_getElem_cons hj,List.getElem_ofFn,List.getElem_ofFn]
  simp only [digitState, List.length_replicate, fastAddress]
  change (x i).val+radix (digitState r x).1 (digitState r x).2 i * _ = _
  rw [digitState_radix]
  by_cases h:i.val+1<K
  · rw [dite_eq_left h]
    have hh:=rankFrom_fast r x ⟨i.val+1,h⟩
    simp only [digitState] at hh
    rw [hh]
  · rw [dite_eq_right h]
    have h1:(List.ofFn r).drop (i.val+1)=[]:=by
      apply List.drop_eq_nil_iff.mpr;simp;omega
    have h2:(List.ofFn fun j=>(x j).val).drop (i.val+1)=[]:=by
      apply List.drop_eq_nil_iff.mpr;simp;omega
    simp [h1,h2,fastAddress]
termination_by K-i.val
decreasing_by omega

theorem rank_address_reverse {K:ℕ} (r:Fin K→ℕ) (x:∀i,Fin (r i)):
    rank (digitState r x)=address (List.ofFn r).reverse (List.ofFn fun i=>(x i).val).reverse := by
  rw [address_reverse _ _ (by simp)]
  by_cases h:0<K
  · rw [rank,dite_eq_left h,rankFrom_fast]
    simp
  · have hK:K=0:=by omega
    subst K
    simp [rank,fastAddress]

end SharpSparseBases.Algorithm.Binary.LocalOdometer
