module
public import Erdos1189.TightFirstFormula
public import Erdos1189.PrimeHarmonicAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

/-- The per-prime discrepancy is controlled by twice the same summable
higher-digit rate already used on the tight tail. -/
theorem fullPrimeWeight_euler_error (p:ℕ) (hp:2≤p) :
    |(fullPrimeDigitWeight p:ℝ)-(Real.log (p:ℝ)/(p:ℝ)+Real.eulerMascheroniConstant/(p:ℝ))|≤
      2*tightPrimeTail p := by
  have hp2:(2:ℝ)≤p:=by exact_mod_cast hp
  have hp0:0<(p:ℝ):=by linarith
  have hH : 1≤(harmonic (p-1):ℝ):=by
    have h:=harmonic_mono_nat (show 1≤p-1 by omega)
    have he : harmonic 1=1:=by simp [harmonic_succ]
    rw [he] at h
    exact_mod_cast h
  have hTail : tightPrimeTail p=(harmonic (p-1):ℝ)/((p:ℝ)*((p:ℝ)-1)):=by
    rw [tightPrimeTail,ite_eq_left hp]
    unfold firstDigitCostRate
    rw [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one]
  have hEq : (fullPrimeDigitWeight p:ℝ)= (harmonic (p-1):ℝ)/(p:ℝ)+tightPrimeTail p := by
    rw [fullPrimeDigitWeight_split hp,Rat.cast_add,hTail]
    unfold firstDigitWeight firstDigitCostRate
    simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one]
  rw [hEq,show (harmonic (p-1):ℝ)/(p:ℝ)+tightPrimeTail p-
    (Real.log (p:ℝ)/(p:ℝ)+Real.eulerMascheroniConstant/(p:ℝ))=
      tightPrimeTail p+((harmonic (p-1):ℝ)-Real.log (p:ℝ)-Real.eulerMascheroniConstant)/(p:ℝ) by ring]
  have hErr : |((harmonic (p-1):ℝ)-Real.log (p:ℝ)-Real.eulerMascheroniConstant)/(p:ℝ)|≤tightPrimeTail p := by
    rw [abs_div,abs_of_pos hp0,hTail]
    calc
      _≤(1/((p:ℝ)-1))/(p:ℝ):=div_le_div_of_nonneg_right (harmonic_pred_euler_error p hp) hp0.le
      _=1/((p:ℝ)*((p:ℝ)-1)):=by rw [div_div,mul_comm]
      _≤_:=div_le_div_of_nonneg_right hH (mul_nonneg hp0.le (by linarith))
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (tightPrimeTail_nonneg p)];linarith)

/-- The actual full-prime harmonic sum has the paper's uniform bounded
error, from the Mertens sums and a convergent per-prime discrepancy. -/
theorem fullPrimeSum_euler_error : ∃ C:ℝ,0≤C∧∀ x:ℝ,2≤x→
    |fullPrimeSum x-(Real.log x+Real.eulerMascheroniConstant*Real.log (Real.log x))|≤C := by
  obtain ⟨K,hK,hLog⟩:=primeLogHarmonic_error
  obtain ⟨J,hJ,hRec⟩:=primeReciprocalHarmonic_error
  let C:=2*(∑' p:ℕ,tightPrimeTail p)+K+|Real.eulerMascheroniConstant| *(|mertensReciprocalConstant|+J/Real.log 2)
  have hTsum:0≤∑' p:ℕ,tightPrimeTail p:=tsum_nonneg tightPrimeTail_nonneg
  have hl2:0<Real.log 2:=Real.log_pos (by norm_num)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro x hx
  let P:=Nat.primesLE ⌊x⌋₊
  have hLogEq:primeLogHarmonic x=∑ p∈P,Real.log (p:ℝ)/(p:ℝ):=by
    rw [primeLogHarmonic_eq_prime_sum,prime_filter_eq_primesLE]
  have hRecEq:primeReciprocalHarmonic x=∑ p∈P,(p:ℝ)⁻¹:=by
    unfold primeReciprocalHarmonic P
    rw [prime_filter_eq_primesLE]
  have hApprox: |fullPrimeSum x-(primeLogHarmonic x+Real.eulerMascheroniConstant*primeReciprocalHarmonic x)|≤2*(∑' p:ℕ,tightPrimeTail p) := by
    rw [hLogEq,hRecEq]
    unfold fullPrimeSum
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    calc
      _≤∑ p∈P,|(fullPrimeDigitWeight p:ℝ)-(Real.log (p:ℝ)/(p:ℝ)+Real.eulerMascheroniConstant*(p:ℝ)⁻¹)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ p∈P,2*tightPrimeTail p:=by
        apply sum_le_sum
        intro p hp
        simpa only [div_eq_mul_inv] using fullPrimeWeight_euler_error p (Nat.prime_of_mem_primesLE hp).two_le
      _=2*(∑ p∈P,tightPrimeTail p):=by rw [Finset.mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left (tightPrimeTail_summable.sum_le_tsum _ (fun p _=>tightPrimeTail_nonneg p)) (by norm_num)
  have hRecErr := hRec x hx
  have hJbound:J/Real.log x≤J/Real.log 2:=div_le_div_of_nonneg_left hJ hl2 (Real.log_le_log (by norm_num) hx)
  have hRecAbs : |primeReciprocalHarmonic x-Real.log (Real.log x)|≤|mertensReciprocalConstant|+J/Real.log 2 := by
    calc
      _=|(primeReciprocalHarmonic x-Real.log (Real.log x)-mertensReciprocalConstant)+mertensReciprocalConstant| := by congr 1; ring
      _≤|primeReciprocalHarmonic x-Real.log (Real.log x)-mertensReciprocalConstant|+|mertensReciprocalConstant|:=abs_add_le _ _
      _≤_:=by linarith
  have hComb : |primeLogHarmonic x+Real.eulerMascheroniConstant*primeReciprocalHarmonic x-
      (Real.log x+Real.eulerMascheroniConstant*Real.log (Real.log x))|≤K+
      |Real.eulerMascheroniConstant| *(|mertensReciprocalConstant|+J/Real.log 2) := by
    rw [show primeLogHarmonic x+Real.eulerMascheroniConstant*primeReciprocalHarmonic x-
      (Real.log x+Real.eulerMascheroniConstant*Real.log (Real.log x))=
      (primeLogHarmonic x-Real.log x)+Real.eulerMascheroniConstant*(primeReciprocalHarmonic x-Real.log (Real.log x)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (hLog x hx) (mul_le_mul_of_nonneg_left hRecAbs (abs_nonneg _))
  rw [show fullPrimeSum x-(Real.log x+Real.eulerMascheroniConstant*Real.log (Real.log x))=
      (fullPrimeSum x-(primeLogHarmonic x+Real.eulerMascheroniConstant*primeReciprocalHarmonic x))+
      (primeLogHarmonic x+Real.eulerMascheroniConstant*primeReciprocalHarmonic x-
      (Real.log x+Real.eulerMascheroniConstant*Real.log (Real.log x))) by ring]
  exact (abs_add_le _ _).trans (by unfold C;linarith)

/-- The second expansion in Theorem 10.2, uniform actual bounded remainder. -/
theorem tight_reciprocal_second_formula : ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,
    |(enumeratedTightR k:ℝ)-(Real.log (k:ℝ)/2+
      (1/2+Real.eulerMascheroniConstant)*Real.log (Real.log (k:ℝ)))|≤C := by
  obtain ⟨K,hK,hErr⟩:=fullPrimeSum_euler_error
  let C:=1+K+|Real.eulerMascheroniConstant| *Real.log 2
  refine ⟨C,by unfold C;positivity,?_⟩
  have hT := Metric.tendsto_nhds.mp tight_reciprocal_first_formula 1 (by norm_num)
  filter_upwards [hT,reciprocalScale_cutoffs_eventually] with k hFirst hSc
  obtain ⟨hk,hL,hY,_,_,_,_⟩:=hSc
  let L:=Real.log (k:ℝ)
  let Y:=reciprocalScale (k:ℝ)
  have hL0:0<L:=by dsimp [L];linarith
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hYlog:Real.log Y=(L+Real.log L)/2:=by
    dsimp only [Y,reciprocalScale]
    rw [Real.log_sqrt (mul_nonneg hk0.le hL0.le),Real.log_mul hk0.ne' hL0.ne']
  have hlogL:0≤Real.log L:=Real.log_nonneg hL
  have hLBound:Real.log L≤L:=(Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hHalf:L/2≤Real.log Y:=by rw [hYlog];linarith
  have hFull:Real.log Y≤L:=by rw [hYlog];linarith
  have hLo:=Real.log_le_log (by positivity : 0<L/2) hHalf
  rw [Real.log_div hL0.ne' (by norm_num)] at hLo
  have hHi:=Real.log_le_log (by linarith : 0<Real.log Y) hFull
  have hLogErr : |Real.log (Real.log Y)-Real.log L|≤Real.log 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  have hEq : Real.log Y+Real.eulerMascheroniConstant*Real.log (Real.log Y)-
      (L/2+(1/2+Real.eulerMascheroniConstant)*Real.log L)=Real.eulerMascheroniConstant*(Real.log (Real.log Y)-Real.log L) := by
    rw [hYlog]
    ring
  have hLast:|Real.log Y+Real.eulerMascheroniConstant*Real.log (Real.log Y)-
      (L/2+(1/2+Real.eulerMascheroniConstant)*Real.log L)|≤|Real.eulerMascheroniConstant| *Real.log 2 := by
    rw [hEq,abs_mul]
    exact mul_le_mul_of_nonneg_left hLogErr (abs_nonneg _)
  rw [Real.dist_eq,sub_zero] at hFirst
  have hMid:=hErr Y (by linarith)
  change |(enumeratedTightR k:ℝ)-(L/2+(1/2+Real.eulerMascheroniConstant)*Real.log L)|≤C
  rw [show (enumeratedTightR k:ℝ)-(L/2+(1/2+Real.eulerMascheroniConstant)*Real.log L)=
    ((enumeratedTightR k:ℝ)-fullPrimeSum Y)+
    ((fullPrimeSum Y-(Real.log Y+Real.eulerMascheroniConstant*Real.log (Real.log Y)))+
      (Real.log Y+Real.eulerMascheroniConstant*Real.log (Real.log Y)-(L/2+(1/2+Real.eulerMascheroniConstant)*Real.log L))) by ring]
  change |(enumeratedTightR k:ℝ)-fullPrimeSum Y|<1 at hFirst
  have hh: |(fullPrimeSum Y-(Real.log Y+Real.eulerMascheroniConstant*Real.log (Real.log Y)))+
      (Real.log Y+Real.eulerMascheroniConstant*Real.log (Real.log Y)-(L/2+(1/2+Real.eulerMascheroniConstant)*Real.log L))|≤K+|Real.eulerMascheroniConstant| * Real.log 2 :=
    (abs_add_le _ _).trans (add_le_add hMid hLast)
  simpa only [C,add_assoc] using (abs_add_le ((enumeratedTightR k:ℝ)-fullPrimeSum Y) _).trans (add_le_add hFirst.le hh)

end Erdos1189
