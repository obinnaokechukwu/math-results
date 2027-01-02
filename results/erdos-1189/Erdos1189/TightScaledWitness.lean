module
public import Erdos1189.TightCutoffWitness
public import Erdos1189.CutoffScaledCost
public import Erdos1189.DigitHarmonicSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

theorem primeDigitHarmonic_mono {p e f:ℕ} (h:e≤f) : primeDigitHarmonic p e≤primeDigitHarmonic p f := by
  unfold primeDigitHarmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2.trans h⟩
  · intro j _ _
    exact mul_nonneg (by positivity) (by simpa only [harmonic_zero] using harmonic_mono_nat (Nat.zero_le (p-1)))

theorem digitHarmonicSum_mono_dvd {M N:ℕ} (hN:N≠0) (hD:M∣N) : digitHarmonicSum M≤digitHarmonicSum N := by
  have hM := ne_zero_of_dvd_ne_zero hN hD
  have hfac := (Nat.factorization_le_iff_dvd hM hN).mpr hD
  rw [digitHarmonicSum_eq,digitHarmonicSum_eq]
  calc
    _≤∑ p∈M.primeFactors,primeDigitHarmonic p (N.factorization p):=Finset.sum_le_sum fun p _=>primeDigitHarmonic_mono (hfac p)
    _≤_:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors ((Nat.dvd_of_mem_primeFactors hp).trans hD) hN
      · intro p hp hn
        unfold primeDigitHarmonic
        exact Finset.sum_nonneg fun _ _=>mul_nonneg (by positivity) (by simpa only [harmonic_zero] using harmonic_mono_nat (Nat.zero_le (p-1)))

theorem nat_sq_le_two_pow {n:ℕ} (hn:4≤n) : n^2≤2^n := by
  induction n,hn using Nat.le_induction with
  | base=>decide
  | succ n hn ih=>
    have h : (n+1)^2≤2*n^2:=by nlinarith
    exact h.trans (by simpa only [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

/-- For every fixed interior fraction a of Y the tight-case construction
fills the remaining cost with actual extra binary powers and returns a
size-k irreducible set with weight at least the cutoff digit mass. -/
theorem tight_scaled_witness_eventually (a:ℝ) (ha:0<a) (ha1:a<1) : ∀ᶠ k:ℕ in atTop,
    let X:=⌊a*reciprocalScale (k:ℝ)⌋₊
    ∃ S:Finset ℕ,Irreducible S ∧ S.card=k ∧ primePowerCost (commonPeriod S)=k-1 ∧
      digitHarmonicSum (cutoffPeriod X)≤reciprocalWeight S := by
  let b:=(1+a^2)/2
  have ha2:a^2<1:=by nlinarith
  have hab:a^2<b:=by dsimp [b];linarith
  have hb:b<1:=by dsimp [b];linarith
  let δ:=(1-b)/2
  have hδ:0<δ:=by dsimp [δ];linarith
  have hCost:= (cutoffCost_scaled_ratio a ha).eventually (gt_mem_nhds hab)
  have hNat : Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hY:=((reciprocalScale_atTop.comp hNat).const_mul_atTop ha).eventually_ge_atTop (3:ℝ)
  have hL:= (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (1:ℝ)
  filter_upwards [hCost,hY,hL,eventually_ge_atTop (2:ℕ),hNat.eventually_ge_atTop (max (4/δ) (1/δ^2))] with k hC hY hL hk hLarge
  let X:=⌊a*reciprocalScale (k:ℝ)⌋₊
  let F:=primePowerCost (cutoffPeriod X)
  change 3≤a*reciprocalScale (k:ℝ) at hY
  have hYnonneg:0≤a*reciprocalScale (k:ℝ):=by linarith
  have hX:3≤X:=(Nat.le_floor_iff hYnonneg).mpr hY
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hF : (F:ℝ)<b*k:=(div_lt_iff₀ hk0).mp hC
  have hFk:F≤k-1:=by
    have hh : (F:ℝ)<(k:ℝ):=hF.trans (by nlinarith)
    exact Nat.le_sub_one_of_lt (by exact_mod_cast hh)
  let e:=k-1-F
  have hExact:F+e+1=k:=by dsimp only [e];omega
  have heQ:(e:ℝ)=(k:ℝ)-1-F:=by
    dsimp only [e]
    rw [Nat.cast_sub hFk,Nat.cast_sub (by omega),Nat.cast_one]
  have hkLarge1 : 4/δ≤(k:ℝ):=(le_max_left _ _).trans hLarge
  have hkLarge2 : 1/δ^2≤(k:ℝ):=(le_max_right _ _).trans hLarge
  have hδk4:4≤δ*k:=by
    have h := (div_le_iff₀ hδ).mp hkLarge1
    simpa only [mul_comm] using h
  have heδ : δ*k≤(e:ℝ):=by
    have hbEq:1-b=2*δ:=by dsimp [δ];ring
    rw [heQ]
    nlinarith
  have he4:4≤e:=by exact_mod_cast hδk4.trans heδ
  have hKsq : k≤e^2:=by
    have hh:1≤δ^2*(k:ℝ):=by
      have h := (div_le_iff₀ (by positivity : 0<δ^2)).mp hkLarge2
      simpa only [mul_comm] using h
    have hs : (δ*k)^2≤(e:ℝ)^2:=pow_le_pow_left₀ (by positivity) heδ 2
    exact_mod_cast (show (k:ℝ)≤(e:ℝ)^2 by nlinarith [mul_le_mul_of_nonneg_right hh hk0.le])
  have hYle:reciprocalScale (k:ℝ)≤(k:ℝ):=by
    unfold reciprocalScale
    apply (Real.sqrt_le_left hk0.le).mpr
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hk0) hk0.le]
  have hXk:X≤k:=by
    have hh : (X:ℝ)≤a*reciprocalScale (k:ℝ):=Nat.floor_le hYnonneg
    have hh2 : a*reciprocalScale (k:ℝ)≤(k:ℝ):=(mul_le_of_le_one_left (Real.sqrt_nonneg _) ha1.le).trans hYle
    exact_mod_cast hh.trans hh2
  have hXe:X≤2^e:=hXk.trans (hKsq.trans (nat_sq_le_two_pow he4))
  obtain ⟨S,hI,hPeriod,hCard,hW⟩:=tight_cutoff_witness X e hX hXe
  let N:=cutoffPeriod X*2^e
  have hN:N≠0:=mul_ne_zero (Nat.ne_of_gt (cutoffPeriod_pos X)) (pow_ne_zero _ (by decide))
  refine ⟨S,hI,hCard.trans hExact,?_,?_⟩
  · rw [hPeriod,primePowerCost_mul_two_pow (Nat.ne_of_gt (cutoffPeriod_pos X)) e]
    change F+e=k-1
    omega
  · change reciprocalWeight S=(N:ℚ)⁻¹+digitHarmonicSum N at hW
    rw [hW]
    exact (digitHarmonicSum_mono_dvd hN (dvd_mul_right _ _)).trans (by
      exact le_add_of_nonneg_left (by positivity))

end Erdos1189
