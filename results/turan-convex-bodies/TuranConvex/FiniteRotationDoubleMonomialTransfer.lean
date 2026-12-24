module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace TuranConvex

/-- Explicit double coordinate-exponent transfer algebra for the
rotation generator. The second action consists of two degree-lowering
terms multiplied by coordinate squares, and the top-degree monomial
coefficient. No division by x_i or x_j is used, so all zero coordinates
and zero/one exponents are included. -/
public theorem finite_rotation_double_monomial_transfer
    (d : ℕ) (a : Fin d→ℕ) (x : Fin d→ℝ)
    (i j : Fin d) (hij : i≠j) :
    let T := fun (p:Fin d→ℕ) (i j:Fin d) =>
      let b := Function.update p i (p i-1)
      Function.update b j (b j+1)
    let M := fun p:Fin d→ℕ=>∏ k:Fin d,(x k)^(p k)
    let b := T a i j
    let c := T a j i
    (a i:ℝ)*((b i:ℝ)*M (T b i j)-(b j:ℝ)*M (T b j i))-
      (a j:ℝ)*((c i:ℝ)*M (T c i j)-(c j:ℝ)*M (T c j i)) =
      (a i:ℝ)*((a i:ℝ)-1)*(M (Function.update a i (a i-2)))*x j^2+
      (a j:ℝ)*((a j:ℝ)-1)*(M (Function.update a j (a j-2)))*x i^2-
      (2*(a i:ℝ)*(a j:ℝ)+(a i:ℝ)+(a j:ℝ))*M a := by
  classical
  intro T M b c
  have hTi (p:Fin d→ℕ) (k l:Fin d) (h:k≠l) : T p k l k=p k-1 := by
    simp only [T,Function.update_of_ne h,Function.update_self]
  have hTj (p:Fin d→ℕ) (k l:Fin d) (h:k≠l) : T p k l l=p l+1 := by
    simp only [T,Function.update_self,Function.update_of_ne h.symm]
  have hElse (p:Fin d→ℕ) (k l z:Fin d) (hk:z≠k) (hl:z≠l) : T p k l z=p z := by
    simp only [T,Function.update_of_ne hk,Function.update_of_ne hl]
  have hBack (p:Fin d→ℕ) (k l:Fin d) (h:k≠l) (hp:0<p k) :
      T (T p k l) l k=p := by
    funext z
    by_cases hz:z=k
    · subst z
      rw [hTj _ _ _ h.symm,hTi _ _ _ h]
      omega
    · by_cases hzl:z=l
      · subst z
        rw [hTi _ _ _ h.symm,hTj _ _ _ h]
        omega
      · rw [hElse _ _ _ _ hzl hz,hElse _ _ _ _ hz hzl]
  have hForward (p:Fin d→ℕ) (k l:Fin d) (h:k≠l) :
      T (T p k l) k l =
        Function.update (Function.update p k (p k-2)) l (p l+2) := by
    funext z
    by_cases hz:z=k
    · subst z
      rw [hTi _ _ _ h,hTi _ _ _ h,Function.update_of_ne h,Function.update_self]
      omega
    · by_cases hz':z=l
      · subst z
        rw [hTj _ _ _ h,hTj _ _ _ h,Function.update_self]
      · rw [hElse _ _ _ _ hz hz',hElse _ _ _ _ hz hz',
          Function.update_of_ne hz',Function.update_of_ne hz]
  have hMonInc (p:Fin d→ℕ) (l:Fin d) :
      M (Function.update p l (p l+2))=M p*x l^2 := by
    let v := Function.update p l (p l+2)
    have hErase : (∏ k∈Finset.univ.erase l,(x k)^(v k))=
        ∏ k∈Finset.univ.erase l,(x k)^(p k) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [show v k=p k from Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
    calc
      M v = (∏ k∈Finset.univ.erase l,(x k)^(v k))*(x l)^(v l) :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ l)).symm
      _ = (∏ k∈Finset.univ.erase l,(x k)^(p k))*((x l)^(p l)*(x l)^2) := by
        rw [hErase,show v l=p l+2 from Function.update_self _ _ _,pow_add]
      _ = _ := by rw [← mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
  have hFF (p:Fin d→ℕ) (k l:Fin d) (h:k≠l) :
      (p k:ℝ)*((T p k l) k:ℝ)*M (T (T p k l) k l)=
        (p k:ℝ)*((p k:ℝ)-1)*M (Function.update p k (p k-2))*x l^2 := by
    by_cases hp:p k=0
    · simp [hp]
    · have hpos : 0<p k := Nat.pos_of_ne_zero hp
      rw [hTi _ _ _ h,Nat.cast_sub (Nat.succ_le_of_lt hpos),Nat.cast_one,hForward _ _ _ h]
      have heq : (Function.update p k (p k-2)) l=p l :=
        Function.update_of_ne h.symm _ _
      rw [← heq,hMonInc]
      ring
  have hBB (p:Fin d→ℕ) (k l:Fin d) (h:k≠l) :
      (p k:ℝ)*((T p k l) l:ℝ)*M (T (T p k l) l k) =
        (p k:ℝ)*((p l:ℝ)+1)*M p := by
    by_cases hp:p k=0
    · simp [hp]
    · rw [hTj _ _ _ h,Nat.cast_add,Nat.cast_one,hBack _ _ _ h (Nat.pos_of_ne_zero hp)]
  change (a i:ℝ)*((b i:ℝ)*M (T b i j)-(b j:ℝ)*M (T b j i))-
    (a j:ℝ)*((c i:ℝ)*M (T c i j)-(c j:ℝ)*M (T c j i))=_
  calc
    _ = (a i:ℝ)*(b i:ℝ)*M (T b i j)+(a j:ℝ)*(c j:ℝ)*M (T c j i)-
      ((a i:ℝ)*(b j:ℝ)*M (T b j i)+(a j:ℝ)*(c i:ℝ)*M (T c i j)) := by ring
    _ = _ := by
      dsimp only [b,c]
      rw [hFF _ _ _ hij,hFF _ _ _ hij.symm,hBB _ _ _ hij,hBB _ _ _ hij.symm]
      ring

end TuranConvex
