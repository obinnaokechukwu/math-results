module
public import Erdos1189.AreaPackingNumeric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
open scoped BigOperators
namespace Erdos1189

/-- The fixed class D0 of possible moduli with nonempty short trace on U
contained in V, on the literal full prime-power digit roster of N. -/
def shortModuli (N : ℕ) (U V : Finset (Digit N)) (L : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun n=>n∣N ∧ (U∩modulusSupport N n).Nonempty ∧
    (U∩modulusSupport N n).card≤L ∧ U∩modulusSupport N n⊆V

/-- Manuscript packing bound with explicit absolute error terms, for any
t in (0,1]. The class is fixed independently of the evaluation parameter. -/
theorem pack_lemma_moduli (N k : ℕ) (hN : N≠0) (hk : 1≤k)
    (hDcard : Fintype.card (Digit N)≤k) (hP : ∀ p∈N.primeFactors,p≤k)
    (U V : Finset (Digit N)) (hV : V⊆U) (hVne : V.Nonempty)
    (hUlarge : ∀ i∈U,5≤digitAlphabet N i) (L : ℕ) (hL : 0<L)
    (hShort : (shortModuli N U V L).Nonempty)
    (t : ℝ) (ht : 0<t) (ht1 : t≤1) :
    Real.log ((shortModuli N U V L).card:ℝ) ≤
      areaHeight (packWeight (areaDigitWeight N) (Finset.univ\U)+t*packWeight (areaDigitWeight N) V) +
      1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1)+(L:ℝ)*Real.log (4*Real.exp 1/t) := by
  classical
  let s := packWeight (areaDigitWeight N) (Finset.univ\U)
  let m := packWeight (areaDigitWeight N) V
  let A := areaHeight (s+t*m)+1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1)
  let R := shortModuli N U V L
  have hs : 0≤s := Finset.sum_nonneg fun i _=>areaDigitWeight_nonneg N i
  have hm : 0≤m := Finset.sum_nonneg fun i _=>areaDigitWeight_nonneg N i
  have hsm : 0≤s+t*m := add_nonneg hs (mul_nonneg ht.le hm)
  have hR : ∀ n∈R,n≠0 ∧ n∣N ∧ U∩modulusSupport N n⊆V ∧ (U∩modulusSupport N n).card≤L := by
    intro n hn
    obtain ⟨hi,hd,_,hcard,hsub⟩ := Finset.mem_filter.mp hn
    have hn2 := (Finset.mem_Icc.mp hi).1
    exact ⟨by omega,hd,hsub,hcard⟩
  have hNum : ∀ D : Finset (Digit N),packWeight (areaDigitWeight N) D≤s+t*m →
      ((∏ p∈N.primeFactors,((digitFiber D p).card+1):ℕ):ℝ)≤Real.exp A := by
    intro D hcost
    have h := area_packing_numeric N k hk hDcard hP D (s+t*m) hsm hcost
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,A] using h
  have hCard := packed_moduli_count_of_bound N hN R U V hV hVne hUlarge L hL t (Real.exp A) ht ht1
    (Real.exp_nonneg _) hR hNum
  have hRpos : 0<(R.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hShort)
  have hbase : 0<4*Real.exp 1/t := by positivity
  have hLog := Real.log_le_log hRpos hCard
  rw [Real.log_mul (pow_ne_zero _ hbase.ne') (Real.exp_ne_zero _),Real.log_pow,Real.log_exp] at hLog
  change Real.log (R.card:ℝ)≤A+(L:ℝ)*Real.log (4*Real.exp 1/t)
  linarith

end Erdos1189
