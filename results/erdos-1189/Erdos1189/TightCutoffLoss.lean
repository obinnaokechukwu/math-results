module
public import Erdos1189.PrimeHarmonicAnalytic
public import Erdos1189.CutoffPrimeCost
public import Erdos1189.RelaxedSmoothLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

noncomputable def fullPrimeSum (x:ℝ):ℝ:=∑ p∈Nat.primesLE ⌊x⌋₊,(fullPrimeDigitWeight p:ℝ)
noncomputable def omittedPrimeDigitMass (X p:ℕ):ℝ :=
  ((((p^(cutoffPeriod X).factorization p:ℕ):ℚ)⁻¹)*harmonic (p-1)/((p:ℚ)-1):ℚ)

theorem omittedPrimeDigitMass_nonneg (X p:ℕ) (hp:2≤p) : 0≤omittedPrimeDigitMass X p := by
  unfold omittedPrimeDigitMass
  have hpp: (2:ℚ)≤p:=by exact_mod_cast hp
  exact_mod_cast div_nonneg (mul_nonneg (by positivity) (harmonic_nonneg_nat _)) (by linarith : 0≤(p:ℚ)-1)

theorem cutoffDigit_loss_eq (X:ℕ) : fullPrimeSum X-(digitHarmonicSum (cutoffPeriod X):ℝ)=
    ∑ p∈Nat.primesLE X,omittedPrimeDigitMass X p := by
  unfold fullPrimeSum
  rw [Nat.floor_natCast,digitHarmonicSum_eq,cutoffPeriod_primeFactors,Rat.cast_sum,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  unfold omittedPrimeDigitMass fullPrimeDigitWeight
  rw [←Rat.cast_sub,primeDigitHarmonic_loss p _ (Nat.prime_of_mem_primesLE hp).two_le]

theorem omittedPrimeDigitMass_le_tail (X p:ℕ) (hp:p∈Nat.primesLE X) :
    omittedPrimeDigitMass X p≤tightPrimeTail p := by
  have hpp:=Nat.prime_of_mem_primesLE hp
  have he:1≤(cutoffPeriod X).factorization p :=
    hpp.factorization_pos_of_dvd (Nat.ne_of_gt (cutoffPeriod_pos X))
      (dvd_cutoffPeriod hpp.pos (Nat.mem_primesLE.mp hp).1)
  have hp2:(2:ℚ)≤p:=by exact_mod_cast hpp.two_le
  have hpow : p≤p^(cutoffPeriod X).factorization p := Nat.le_self_pow (by omega) _
  rw [tightPrimeTail,ite_eq_left hpp.two_le]
  unfold omittedPrimeDigitMass firstDigitCostRate
  have h1:=reciprocal_antitone hpp.pos hpow
  have hh:=mul_le_mul_of_nonneg_right h1 (harmonic_nonneg_nat (p-1))
  have hD := div_le_div_of_nonneg_right hh (show 0≤(p:ℚ)-1 by linarith)
  have hEq : (p:ℚ)⁻¹ * harmonic (p-1) / ((p:ℚ)-1) = harmonic (p-1) / ((p:ℚ)*((p:ℚ)-1)) := by
    field_simp [show (p:ℚ)≠0 by linarith,show (p:ℚ)-1≠0 by linarith]
  exact (Rat.cast_le (K:=ℝ)).mpr (hD.trans_eq hEq)

/-- Each omitted prefix at a base p≤√X contributes at most 2H(X)/X.
The first missing prime power exceeds X, which includes the exact floor. -/
theorem omittedPrimeDigitMass_small_bound (X p:ℕ) (hp:p∈Nat.primesLE X) (hX:0<X) :
    omittedPrimeDigitMass X p≤2*cutoffHarmonic X/(X:ℝ) := by
  have hpp:=Nat.prime_of_mem_primesLE hp
  have hpX: p≤X:=(Nat.mem_primesLE.mp hp).1
  have hp0:0<(p:ℝ):=by exact_mod_cast hpp.pos
  have hp2:2≤(p:ℝ):=by exact_mod_cast hpp.two_le
  have hX0:0<(X:ℝ):=by exact_mod_cast hX
  let e:=(cutoffPeriod X).factorization p
  have hpow : (X:ℝ)<((p^e:ℕ):ℝ)*(p:ℝ) := by
    have h:=firstMissingPower_gt X p hpp
    unfold firstMissingPower at h
    change X<p^(e+1) at h
    rw [pow_succ] at h
    exact_mod_cast h
  have hInv : (((p^e:ℕ):ℝ)⁻¹)≤(p:ℝ)/(X:ℝ) := by
    rw [←one_div]
    apply (div_le_div_iff₀ (show 0<((p^e:ℕ):ℝ) by exact_mod_cast pow_pos hpp.pos e) hX0).mpr
    simpa only [one_mul,mul_one,mul_comm] using hpow.le
  have hH : (harmonic (p-1):ℝ)≤cutoffHarmonic X := by
    rw [cutoffHarmonic_eq_harmonic]
    exact_mod_cast harmonic_mono_nat ((Nat.sub_le _ _).trans hpX)
  have hH0:0≤(harmonic (p-1):ℝ):=by exact_mod_cast harmonic_nonneg_nat (p-1)
  have hHX:0≤cutoffHarmonic X:=by rw [cutoffHarmonic_eq_harmonic];exact_mod_cast harmonic_nonneg_nat X
  unfold omittedPrimeDigitMass
  change (((((p^e:ℕ):ℚ)⁻¹)*harmonic (p-1)/((p:ℚ)-1):ℚ):ℝ)≤_
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one]
  calc
    _≤((p:ℝ)/(X:ℝ))*cutoffHarmonic X/((p:ℝ)-1):=
      div_le_div_of_nonneg_right (mul_le_mul hInv hH hH0 (by positivity)) (by linarith)
    _≤_:=by
      have hfrac:(p:ℝ)/((p:ℝ)-1)≤2:=(div_le_iff₀ (by linarith)).mpr (by linarith)
      calc
        _=((p:ℝ)/((p:ℝ)-1))*(cutoffHarmonic X/(X:ℝ)):=by ring
        _≤_:=by simpa only [←mul_div_assoc] using mul_le_mul_of_nonneg_right hfrac (div_nonneg hHX hX0.le)

/-- The full prime-powers sum minus the actual cutoff digit charge tends to
zero. Split at √X for a genuinely vanishing error, not just O(1). -/
theorem cutoffDigit_loss_tendsto : Tendsto (fun X:ℕ=>fullPrimeSum X-(digitHarmonicSum (cutoffPeriod X):ℝ)) atTop (𝓝 0) := by
  have hSmallTerm : Tendsto (fun X:ℕ=>(2:ℝ)*Real.sqrt (X:ℝ)*cutoffHarmonic X/(X:ℝ)) atTop (𝓝 0) := by
    have hNat:Tendsto (fun X:ℕ=>(X:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    have hS := (Real.tendsto_sqrt_atTop.comp hNat)
    have h1 : Tendsto (fun X:ℕ=>1/Real.sqrt (X:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hS
    have h2 : Tendsto (fun X:ℕ=>Real.log (X:ℝ)/Real.sqrt (X:ℝ)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (r:=(1/2:ℝ)) (by norm_num)).tendsto_div_nhds_zero
      simp_rw [←Real.sqrt_eq_rpow] at h
      exact h.comp hNat
    have hBound : Tendsto (fun X:ℕ=>2*(1/Real.sqrt (X:ℝ)+Real.log (X:ℝ)/Real.sqrt (X:ℝ))) atTop (𝓝 0) :=by
      simpa only [add_zero,mul_zero] using (h1.add h2).const_mul (2:ℝ)
    apply squeeze_zero' ?_ ?_ hBound
    · filter_upwards [] with X
      have hH:0≤cutoffHarmonic X:=by rw [cutoffHarmonic_eq_harmonic];exact_mod_cast harmonic_nonneg_nat X
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hH) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
      have hX0:0<(X:ℝ):=by exact_mod_cast hX
      have hS0:=Real.sqrt_pos.mpr hX0
      have hh:=harmonic_le_one_add_log X
      rw [←cutoffHarmonic_eq_harmonic] at hh
      have h:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity : 0≤2*Real.sqrt (X:ℝ))) hX0.le
      refine h.trans_eq ?_
      field_simp [hX0.ne',hS0.ne']
      nlinarith [Real.sq_sqrt hX0.le]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M,hM⟩:=tightPrimeTail_eventually_small (ε/2) (by linarith)
  have hsLarge := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (M:ℝ)
  have hSm := Metric.tendsto_nhds.mp hSmallTerm (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℕ),hsLarge,hSm] with X hX hS hSmall
  rw [Real.dist_eq,sub_zero,cutoffDigit_loss_eq]
  rw [abs_of_nonneg (sum_nonneg fun p hp=>omittedPrimeDigitMass_nonneg X p (Nat.prime_of_mem_primesLE hp).two_le)]
  let P:=Nat.primesLE X
  let A:=P.filter (fun p=>p≤Nat.sqrt X)
  let B:=P.filter (fun p=>¬p≤Nat.sqrt X)
  have hAcard:A.card≤Nat.sqrt X:=by
    have hsub:A⊆Icc 1 (Nat.sqrt X):=fun p hp=>mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos,(mem_filter.mp hp).2⟩
    have h:=card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  have hA : (∑ p∈A,omittedPrimeDigitMass X p)≤2*Real.sqrt (X:ℝ)*cutoffHarmonic X/(X:ℝ) := by
    have h0 : 0≤2*cutoffHarmonic X/(X:ℝ):=by
      have hH:0≤cutoffHarmonic X:=by rw [cutoffHarmonic_eq_harmonic];exact_mod_cast harmonic_nonneg_nat X
      exact div_nonneg (mul_nonneg (by norm_num) hH) (Nat.cast_nonneg _)
    calc
      _≤∑ p∈A,2*cutoffHarmonic X/(X:ℝ):=sum_le_sum fun p hp=>omittedPrimeDigitMass_small_bound X p (mem_filter.mp hp).1 hX
      _=(A.card:ℝ)*(2*cutoffHarmonic X/(X:ℝ)):=by simp [nsmul_eq_mul]
      _≤Real.sqrt (X:ℝ)*(2*cutoffHarmonic X/(X:ℝ)):=by
        have hNat := (Nat.le_sqrt'.mp (le_refl (Nat.sqrt X)))
        have hSqrt : (Nat.sqrt X:ℝ)≤Real.sqrt (X:ℝ):=(Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hNat)
        exact mul_le_mul_of_nonneg_right ((by exact_mod_cast hAcard : (A.card:ℝ)≤(Nat.sqrt X:ℝ)).trans hSqrt) h0
      _=_:=by ring
  have hB : (∑ p∈B,omittedPrimeDigitMass X p)≤ε/2:=by
    apply (sum_le_sum fun p hp=>omittedPrimeDigitMass_le_tail X p (mem_filter.mp hp).1).trans
    apply hM B
    intro p hp
    have hlt:Nat.sqrt X<p:=lt_of_not_ge (mem_filter.mp hp).2
    have hpSq := Nat.sqrt_lt'.mp hlt
    have hpReal : Real.sqrt (X:ℝ)<(p:ℝ):=(Real.sqrt_lt (by positivity) (by positivity)).mpr (by exact_mod_cast hpSq)
    exact_mod_cast hS.trans_lt hpReal
  have hSplit : (∑ p∈A,omittedPrimeDigitMass X p)+(∑ p∈B,omittedPrimeDigitMass X p)=∑ p∈P,omittedPrimeDigitMass X p:=sum_filter_add_sum_filter_not _ _ _
  rw [Real.dist_eq,sub_zero] at hSmall
  have hSmall' := (abs_lt.mp hSmall).2
  linarith

end Erdos1189
