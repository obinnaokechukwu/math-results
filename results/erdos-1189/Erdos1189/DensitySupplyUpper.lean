module
public import Erdos1189.SupplyPhysicalRoster
public import Erdos1189.MainConstructionModel
public import Erdos1189.PrimeBinSupplyBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- Every supplied physical pattern integer is in the actual available
universe whenever its real base and bin primes are under sqrt x. -/
theorem supplyFull_subset_available (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
    (hPrime:∀ i,(p i).Prime) (hBin:∀ a q,p (.prime a q)≤u a)
    (hY:Y*Y≤x) (hP:∀ a q,p (.prime a q)*p (.prime a q)≤x) :
    supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p⊆availableModuli x := by
  intro n hn
  have hnValid:=supplyFullModuli_valid Y H p hPrime hBin n hn
  obtain ⟨z,_,rfl⟩:=mem_image.mp hn
  let j:=constructionLast z.1.1
  let a:↥z.1.1.val:=⟨large j,constructionLast_mem z.1.1⟩
  let i:ConstructionCoordinate I Q h b:=.prime a.val (z.1.2 a)
  have hi:i∈patternKeySupport (h:=h) z.1:=mem_image.mpr ⟨a,mem_attach _ _,rfl⟩
  have hPdiv:p i∣supplyTupleValue p z.1*z.2.val:=
    (Finset.dvd_prod_of_mem p hi).trans (dvd_mul_right _ _)
  have hn2:2≤supplyTupleValue p z.1*z.2.val:=(hPrime i).two_le.trans (Nat.le_of_dvd hnValid.1 hPdiv)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hn2,hnValid.2⟩,?_⟩
  intro q hq
  have hQ:=Nat.prime_of_mem_primeFactors hq
  have hd:=Nat.dvd_of_mem_primeFactors hq
  rcases hQ.dvd_mul.mp hd with hqP|hqD
  · change q∣∏ i∈patternKeySupport (h:=h) z.1,p i at hqP
    obtain ⟨i',hi',hd'⟩:=(hQ.prime.dvd_finsetProd_iff p).mp hqP
    obtain ⟨a',_,rfl⟩:=mem_image.mp hi'
    have he:q=p (.prime a'.val (z.1.2 a')):=(Nat.dvd_prime (hPrime _)).mp hd' |>.resolve_left hQ.ne_one
    rw [he]
    exact hP _ _
  · have hd0:0<z.2.val:=(mem_Icc.mp (mem_filter.mp z.2.property).1).1
    have hqY:=boundedBaseDivisors_prime_le z.2.property (hQ.mem_primeFactors hqD hd0.ne')
    exact (Nat.mul_le_mul hqY hqY).trans hY

/-- Uniform upper size of the actual supplied physical universe at
these same bin parameters, derived from the available integer limit. -/
theorem actual_supply_full_upper_eventually (δ η ε:ℝ) (hδ:0<δ) (hδhalf:δ≤1/2)
    (hη:0<η) (hε:0<ε) :
    ∀ᶠ X:ℕ in atTop,∀ P:PrimeBinParameters,
      P.lo=(X:ℝ)^δ→P.hi=(X:ℝ)^(1/2-η)→
      ∀ p:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P) P.h (retainedLargeIndex P).card→ℕ,
      (∀ i,(p i).Prime)→(∀ a q,p (.prime a q)=retainedPrimeLabel P a q)→∀ H:ℕ,
      ((supplyFullModuli (large:=retainedLargeEmbedding P) (u:=fun a=>rawPrimeBinEnd P a.val)
        (x:=X) ⌊(X:ℝ)^δ⌋₊ H p).card:ℝ)≤(1-Real.log 2+ε)*(X:ℝ) := by
  filter_upwards [(tendsto_order.mp available_card_ratio).2 (1-Real.log 2+ε) (by linarith),
    eventually_ge_atTop (1:ℕ)] with X hCount hX
  intro P hlo hhi p hp hLabel H
  have hx:1≤(X:ℝ):=by exact_mod_cast hX
  have hx0:0<(X:ℝ):=by linarith
  let Y:=⌊(X:ℝ)^δ⌋₊
  have hY: Y*Y≤X:=by
    have hf:(Y:ℝ)≤(X:ℝ)^(1/2:ℝ):=(Nat.floor_le (Real.rpow_nonneg hx0.le _)).trans
      (Real.rpow_le_rpow_of_exponent_le hx hδhalf)
    have hh:=mul_le_mul hf hf (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
    have hsq:((X:ℝ)^(1/2:ℝ))*((X:ℝ)^(1/2:ℝ))=X:=by
      rw [←Real.rpow_add hx0];norm_num
    rw [hsq] at hh
    exact_mod_cast hh
  have hBin:∀ a q,p (.prime a q)≤rawPrimeBinEnd P a.val:=by
    intro a q
    rw [hLabel]
    exact (rawPrimeBin_end P a.val (roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q))).1
  have hP:∀ a q,p (.prime a q)*p (.prime a q)≤X:=by
    intro a q
    have hpB:(p (.prime a q):ℝ)≤(rawPrimeBinEnd P a.val:ℝ):=by exact_mod_cast hBin a q
    have hTop:=rawPrimeBin_end_le P a.val
    rw [hhi] at hTop
    have hBound:=hpB.trans (hTop.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith :1/2-η≤1/2)))
    have hh:=mul_le_mul hBound hBound (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
    have hsq:((X:ℝ)^(1/2:ℝ))*((X:ℝ)^(1/2:ℝ))=X:=by rw [←Real.rpow_add hx0];norm_num
    rw [hsq] at hh
    exact_mod_cast hh
  have hsub:=supplyFull_subset_available (large:=retainedLargeEmbedding P) Y H p hp hBin hY hP
  exact (by exact_mod_cast card_le_card hsub : _≤((availableModuli X).card:ℝ)).trans
    ((div_lt_iff₀ hx0).mp hCount).le

end Erdos1189
