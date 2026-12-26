module
public import SharpSparseBases.AlgorithmMachineWeightSource
public import SharpSparseBases.AlgorithmPivotCandidate
import Mathlib.Tactic
/-! Source exact cleared conditional pivot ratio. For a common last
weight W/D and sampling probability 1/s, all branch comparisons use
nonnegative integer coverage numerators over the common denominator
s^n, and cost numerator s*B+n*W over D*s. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotInteger
open SharpSparseBases.Algorithm
open scoped BigOperators

def columns {C:ℕ} (D W:ℕ) (ms:List (Finset (Fin C))):List (PivotColumn C):=
  ms.map fun M=>((W:ℚ)/D,M)
def hits {C:ℕ} (ms:List (Finset (Fin C))) (a:Fin C):ℕ:=(ms.filter (fun M=>a∈M)).length
def missNum {C:ℕ} (s:ℕ) (ms:List (Finset (Fin C))) (a:Fin C):ℕ:=
  (s-1)^hits ms a * s^(ms.length-hits ms a)
def coverageNum {C:ℕ} (s:ℕ) (U:Finset (Fin C)) (ms:List (Finset (Fin C))):ℕ:=
  ∑ a:Fin C,if a∈U then s^ms.length else s^ms.length-missNum s ms a
def costNum (s B W n:ℕ):ℕ:=s*B+n*W

theorem hits_le {C:ℕ} (ms:List (Finset (Fin C))) (a:Fin C):hits ms a≤ms.length:=List.length_filter_le _ _
theorem missNum_le {C:ℕ} (s:ℕ) (ms:List (Finset (Fin C))) (a:Fin C):missNum s ms a≤s^ms.length:=by
  unfold missNum
  calc (s-1)^hits ms a*s^(ms.length-hits ms a)≤s^hits ms a*s^(ms.length-hits ms a):=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  _=s^ms.length:=by rw [←pow_add,Nat.add_sub_of_le (hits_le ms a)]

theorem missProb_exact {C:ℕ} (s D W:ℕ) (hs:0<s) (ms:List (Finset (Fin C))) (a:Fin C):
    missProb (1/(s:ℚ)) (columns D W ms) a=(missNum s ms a:ℚ)/(s:ℚ)^ms.length:=by
  have hsQ:0<(s:ℚ):=by exact_mod_cast hs
  induction ms with
  | nil=>simp [missProb,columns,missNum,hits]
  | cons M ms ih=>
    have hlen:=hits_le ms a
    unfold missNum at ih ⊢
    simp only [columns,List.map_cons,missProb,List.prod_cons,List.length_cons]
    change (if a∈M then 1-1/(s:ℚ) else 1)*missProb (1/(s:ℚ)) (columns D W ms) a=_
    rw [ih]
    by_cases hm:a∈M
    · have hh:hits (M::ms) a=hits ms a+1:=by simp [hits,hm]
      rw [hh]
      have he:ms.length+1-(hits ms a+1)=ms.length-hits ms a:=by omega
      rw [he]
      simp [hm,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (show 1≤s by omega),pow_succ]
      field_simp
    · have hh:hits (M::ms) a=hits ms a:=by simp [hits,hm]
      rw [hh]
      have he:ms.length+1-hits ms a=(ms.length-hits ms a)+1:=by omega
      rw [he]
      simp [hm,Nat.cast_mul,Nat.cast_pow,pow_succ]
      field_simp

theorem coverage_exact {C:ℕ} (s D W:ℕ) (hs:0<s) (U:Finset (Fin C)) (ms:List (Finset (Fin C))):
    pivotCoverage (1/(s:ℚ)) U (columns D W ms)=(coverageNum s U ms:ℚ)/(s:ℚ)^ms.length:=by
  unfold pivotCoverage coverageNum
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h:a∈U
  · simp [h,show (s:ℚ)≠0 by exact_mod_cast hs.ne']
  · rw [ite_eq_right h,ite_eq_right h,missProb_exact s D W hs]
    rw [Nat.cast_sub (missNum_le s ms a)]
    push_cast
    have hsQ:(s:ℚ)≠0:=by exact_mod_cast hs.ne'
    field_simp

theorem cost_exact {C:ℕ} (s D B W:ℕ) (hs:0<s) (hD:0<D) (ms:List (Finset (Fin C))):
    pivotCost (1/(s:ℚ)) ((B:ℚ)/D) (columns D W ms)=
      (costNum s B W ms.length:ℚ)/((D:ℚ)*s):=by
  have hsum:((columns D W ms).map Prod.fst).sum=(ms.length:ℚ)*((W:ℚ)/D):=by
    simp [columns,List.map_map,Function.comp_def]
  rw [pivotCost,hsum,costNum]
  push_cast
  have hsQ:(s:ℚ)≠0:=by exact_mod_cast hs.ne'
  have hDQ:(D:ℚ)≠0:=by exact_mod_cast hD.ne'
  field_simp


theorem branch_exact {C:ℕ} (s D B W:ℕ) (hs:0<s) (hD:0<D) (U M:Finset (Fin C)) (ms:List (Finset (Fin C))):
    (0<pivotCoverage (1/(s:ℚ)) (U∪M) (columns D W ms) ∧
      pivotCost (1/(s:ℚ)) ((B:ℚ)/D+(W:ℚ)/D) (columns D W ms)*
        pivotCoverage (1/(s:ℚ)) U (columns D W (M::ms)) ≤
      pivotCost (1/(s:ℚ)) ((B:ℚ)/D) (columns D W (M::ms))*
        pivotCoverage (1/(s:ℚ)) (U∪M) (columns D W ms)) ↔
    0<coverageNum s (U∪M) ms ∧
      costNum s (B+W) W ms.length*coverageNum s U (M::ms) ≤
        s*(costNum s B W (M::ms).length*coverageNum s (U∪M) ms) :=by
  have hbase:(B:ℚ)/D+(W:ℚ)/D=((B+W:ℕ):ℚ)/D:=by push_cast;ring
  rw [hbase,cost_exact s D (B+W) W hs hD,cost_exact s D B W hs hD,
    coverage_exact s D W hs,coverage_exact s D W hs]
  have hsQ:0<(s:ℚ):=by exact_mod_cast hs
  have hDQ:0<(D:ℚ):=by exact_mod_cast hD
  have hp:0<(s:ℚ)^ms.length:=pow_pos hsQ _
  have hd:0<(D:ℚ)*s:=mul_pos hDQ hsQ
  rw [div_pos_iff_of_pos_right hp]
  simp only [List.length_cons,pow_succ,div_mul_div_comm]
  have he:((costNum s B W (ms.length+1):ℕ):ℚ)*(coverageNum s (U∪M) ms:ℚ)/((D:ℚ)*s*(s:ℚ)^ms.length)=
    ((s:ℚ)*(costNum s B W (ms.length+1):ℚ)*(coverageNum s (U∪M) ms:ℚ))/((D:ℚ)*s*((s:ℚ)^ms.length*s)):=by
      field_simp
  rw [he,div_le_div_iff_of_pos_right (mul_pos hd (mul_pos hp hsQ))]
  norm_cast
  rw [Nat.mul_assoc]


def choose {C:ℕ} (s B W:ℕ) (U M:Finset (Fin C)) (ms:List (Finset (Fin C))):Bool:=
  decide (0<coverageNum s (U∪M) ms ∧
    costNum s (B+W) W ms.length*coverageNum s U (M::ms) ≤
      s*(costNum s B W (M::ms).length*coverageNum s (U∪M) ms))

def select {C:ℕ} (s W:ℕ) : ℕ→Finset (Fin C)→List (Finset (Fin C))→List Bool
  | _,_,[]=>[]
  | B,U,M::ms=>if choose s B W U M ms then true::select s W (B+W) (U∪M) ms
               else false::select s W B U ms

theorem select_exact {C:ℕ} (s D B W:ℕ) (hs:0<s) (hD:0<D) (U:Finset (Fin C)) (ms:List (Finset (Fin C))):
    select s W B U ms=pivotSelect (1/(s:ℚ)) ((B:ℚ)/D) U (columns D W ms):=by
  induction ms generalizing B U with
  | nil=>rfl
  | cons M ms ih=>
    simp only [select,columns,List.map_cons,pivotSelect]
    have he:=branch_exact s D B W hs hD U M ms
    have hbase:(B:ℚ)/D+(W:ℚ)/D=((B+W:ℕ):ℚ)/D:=by push_cast;ring
    change (if choose s B W U M ms then _ else _)=
      (if 0<pivotCoverage (1/(s:ℚ)) (U∪M) (columns D W ms) ∧
        pivotCost (1/(s:ℚ)) ((B:ℚ)/D+(W:ℚ)/D) (columns D W ms)*
          pivotCoverage (1/(s:ℚ)) U (columns D W (M::ms)) ≤
        pivotCost (1/(s:ℚ)) ((B:ℚ)/D) (columns D W (M::ms))*
          pivotCoverage (1/(s:ℚ)) (U∪M) (columns D W ms) then _ else _)
    by_cases h:0<coverageNum s (U∪M) ms ∧ costNum s (B+W) W ms.length*coverageNum s U (M::ms)≤s*(costNum s B W (M::ms).length*coverageNum s (U∪M) ms)
    · rw [ite_eq_left (he.mpr h),show choose s B W U M ms=true from decide_eq_true h,ite_eq_left rfl,hbase]
      exact congrArg (true::·) (ih (B+W) (U∪M))
    · rw [ite_eq_right (fun hp=>h (he.mp hp)),show choose s B W U M ms=false from decide_eq_false h]
      exact congrArg (false::·) (ih B U)

theorem coverageNum_le {C:ℕ} (s:ℕ) (U:Finset (Fin C)) (ms:List (Finset (Fin C))):
    coverageNum s U ms≤C*s^ms.length:=by
  unfold coverageNum
  calc _≤∑ _a:Fin C,s^ms.length:=Finset.sum_le_sum fun a _=>by split <;> omega
       _=_:=by simp

theorem missNum_as_product {C:ℕ} (s:ℕ) (ms:List (Finset (Fin C))) (a:Fin C):
    missNum s ms a=(ms.map (fun M=>if a∈M then s-1 else s)).prod:=by
  induction ms with
  | nil=>simp [missNum,hits]
  | cons M ms ih=>
    have hl:=hits_le ms a
    by_cases h:a∈M
    · have he:hits (M::ms) a=hits ms a+1:=by simp [hits,h]
      unfold missNum at *
      rw [he,List.length_cons,show ms.length+1-(hits ms a+1)=ms.length-hits ms a by omega]
      simp [h,pow_succ,←ih]
      ring
    · have he:hits (M::ms) a=hits ms a:=by simp [hits,h]
      unfold missNum at *
      rw [he,List.length_cons,show ms.length+1-hits ms a=(ms.length-hits ms a)+1 by omega]
      simp [h,pow_succ,←ih]
      ring

end SharpSparseBases.Algorithm.Binary.PivotInteger
