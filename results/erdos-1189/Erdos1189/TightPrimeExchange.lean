module
public import Erdos1189.DigitHarmonicSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

def firstDigitWeight (p : ℕ) : ℚ := harmonic (p-1)/(p:ℚ)
def firstDigitCostRate (p : ℕ) : ℚ := harmonic (p-1)/((p:ℚ)*((p:ℚ)-1))
def fullPrimeDigitWeight (p : ℕ) : ℚ := harmonic (p-1)/((p:ℚ)-1)

theorem harmonic_nonneg_nat (n:ℕ) : 0≤harmonic n := by
  simpa only [harmonic_zero] using harmonic_mono_nat (Nat.zero_le n)

theorem harmonic_average_step (n : ℕ) (hn:0<n) :
    harmonic (n+1)/((n+1:ℕ):ℚ)≤harmonic n/(n:ℚ) := by
  have hnQ:0<(n:ℚ):=by exact_mod_cast hn
  have hmid : (n:ℚ)/((n+1:ℕ):ℚ)≤harmonic n := by
    unfold harmonic
    calc
      _=∑ i∈range n,(((n+1:ℕ):ℚ)⁻¹) := by simp [div_eq_mul_inv,nsmul_eq_mul]
      _≤_:=by
        apply sum_le_sum
        intro i hi
        exact reciprocal_antitone (Nat.succ_pos _) (Nat.succ_le_succ (mem_range.mp hi).le)
  apply (div_le_div_iff₀ (by positivity : 0<((n+1:ℕ):ℚ)) hnQ).mpr
  rw [harmonic_succ,Nat.cast_add,Nat.cast_one]
  rw [Nat.cast_add,Nat.cast_one,div_eq_mul_inv] at hmid
  nlinarith

theorem harmonic_average_antitone {n m:ℕ} (hn:0<n) (h:n≤m) :
    harmonic m/(m:ℚ)≤harmonic n/(n:ℚ) := by
  induction m,h using Nat.le_induction with
  | base=>rfl
  | succ m hm ih=>exact (harmonic_average_step m (hn.trans_le hm)).trans ih

theorem firstDigitCostRate_nonneg {p:ℕ} (hp:2≤p) : 0≤firstDigitCostRate p := by
  unfold firstDigitCostRate
  have hpQ:2≤(p:ℚ):=by exact_mod_cast hp
  exact div_nonneg (harmonic_nonneg_nat _) (mul_nonneg (by linarith) (by linarith))

theorem firstDigitCostRate_antitone {p q:ℕ} (hp:2≤p) (hpq:p≤q) :
    firstDigitCostRate q≤firstDigitCostRate p := by
  have hp1:1<(p:ℚ):=by exact_mod_cast (show 1<p by omega)
  have h := harmonic_average_antitone (n:=p-1) (m:=q-1) (by omega) (by omega)
  rw [Nat.cast_sub (show 1≤p by omega),Nat.cast_sub (show 1≤q by omega),Nat.cast_one] at h
  have hinv := reciprocal_antitone (by omega:0<p) hpq
  unfold firstDigitCostRate
  simp only [div_eq_mul_inv,mul_inv_rev] at h ⊢
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul h hinv (by positivity : 0≤(q:ℚ)⁻¹) (div_nonneg (harmonic_nonneg_nat _) (by linarith))

theorem firstDigitWeight_costRate {p:ℕ} (hp:2≤p) :
    firstDigitWeight p=firstDigitCostRate p*((p:ℚ)-1) := by
  have hp1:1<(p:ℚ):=by exact_mod_cast (show 1<p by omega)
  unfold firstDigitWeight firstDigitCostRate
  field_simp [(sub_pos.mpr hp1).ne',show (p:ℚ)≠0 by linarith]

theorem fullPrimeDigitWeight_split {p:ℕ} (hp:2≤p) :
    fullPrimeDigitWeight p=firstDigitWeight p+firstDigitCostRate p := by
  have hp1:1<(p:ℚ):=by exact_mod_cast (show 1<p by omega)
  unfold fullPrimeDigitWeight firstDigitWeight firstDigitCostRate
  field_simp [(sub_pos.mpr hp1).ne',show (p:ℚ)≠0 by linarith]
  ring

/-- The first-power weighted exchange under the actual prime cost budget.
The adjusted weight is nonnegative below y and nonpositive above y. -/
theorem firstDigitWeight_exchange (A B:Finset ℕ) (y:ℕ) (hy:2≤y)
    (hp : ∀ p∈A∪B,2≤p) (hA : ∀ p∈A,p≤y) (hB : ∀ p∈B\A,y≤p) :
    (∑ p∈B,firstDigitWeight p)≤(∑ p∈A,firstDigitWeight p)+firstDigitCostRate y*
      ((∑ p∈B,((p:ℚ)-1))-(∑ p∈A,((p:ℚ)-1))) := by
  classical
  let w : ℕ→ℚ := fun p=>firstDigitWeight p-firstDigitCostRate y*((p:ℚ)-1)
  have hApos : ∀ p∈A,0≤w p := by
    intro p hpa
    have hp2:=hp p (mem_union_left _ hpa)
    have hrate:=firstDigitCostRate_antitone hp2 (hA p hpa)
    change 0≤firstDigitWeight p-firstDigitCostRate y*((p:ℚ)-1)
    rw [firstDigitWeight_costRate hp2]
    have hpp:(2:ℚ)≤p:=by exact_mod_cast hp2
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hrate (by linarith))
  have hBneg : ∀ p∈B\A,w p≤0 := by
    intro p hpb
    have hp2:=hp p (mem_union_right _ (mem_sdiff.mp hpb).1)
    have hrate:=firstDigitCostRate_antitone hy (hB p hpb)
    change firstDigitWeight p-firstDigitCostRate y*((p:ℚ)-1)≤0
    rw [firstDigitWeight_costRate hp2]
    have hpp:(2:ℚ)≤p:=by exact_mod_cast hp2
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hrate (by linarith))
  have hRest : (∑ p∈B\A,w p)≤0:=sum_nonpos hBneg
  have hCommon : (∑ p∈B∩A,w p)≤∑ p∈A,w p :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p hp _=>hApos p hp)
  have hSplit : (∑ p∈B\A,w p)+(∑ p∈B∩A,w p)=∑ p∈B,w p := by
    rw [←Finset.sum_union (Finset.disjoint_sdiff_inter B A),Finset.sdiff_union_inter]
  have hFinal : (∑ p∈B,w p)≤∑ p∈A,w p := by linarith
  have hWsum (P:Finset ℕ) : (∑ p∈P,w p)=(∑ p∈P,firstDigitWeight p)-firstDigitCostRate y*(∑ p∈P,((p:ℚ)-1)) := by
    change (∑ p∈P,(firstDigitWeight p-firstDigitCostRate y*((p:ℚ)-1)))=_
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [hWsum B,hWsum A] at hFinal
  rw [mul_sub]
  linarith

end Erdos1189
