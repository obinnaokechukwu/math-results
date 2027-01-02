module
public import Erdos1189.FixedSizeTail
public import Erdos1189.PrimeInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- The paper's intermediate prime window (sqrt k,sqrt(k log k)].
Only actual primes of the period are charged; the full interval gives
an upper bound. -/
theorem periodWindow_middle_mass :
    ∃ C:ℝ,0≤C∧∀ S:Finset ℕ,4≤S.card→1≤Real.log (S.card:ℝ)→
      (∑ p∈(periodWindow S S.card).filter
        (fun p:ℕ=>¬(S.card:ℝ)*Real.log (S.card:ℝ)<(p:ℝ)^2),(p:ℝ)⁻¹)
          ≤ (Real.log (Real.log (S.card:ℝ))+C)/Real.log (S.card:ℝ) := by
  obtain ⟨K,hK,hM⟩:=primeListInterval_reciprocal_error
  refine ⟨4*K,by positivity,?_⟩
  intro S hk hlog
  let k:=S.card
  let A:=Real.log (k:ℝ)
  let a:=Real.sqrt (k:ℝ)
  let b:=Real.sqrt ((k:ℝ)*A)
  let Q:=(periodWindow S k).filter (fun p:ℕ=>¬(k:ℝ)*A<(p:ℝ)^2)
  have hk4:(4:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  have hk0:0<(k:ℝ):=by linarith
  have hA1:1≤A:=hlog
  have hA:0<A:=by linarith
  have hlogA:0≤Real.log A:=Real.log_nonneg hA1
  have ha:2≤a:=by
    unfold a
    apply Real.le_sqrt_of_sq_le
    simpa only [show (2:ℝ)^2=4 by norm_num] using hk4
  have hab:a≤b:=Real.sqrt_le_sqrt (by nlinarith)
  have hb:2≤b:=ha.trans hab
  have hla:Real.log a=A/2:=Real.log_sqrt hk0.le
  have hlb:Real.log b=(A+Real.log A)/2:=by
    unfold b
    rw [Real.log_sqrt (by positivity),Real.log_mul hk0.ne' hA.ne']
  have hla0:0<Real.log a:=Real.log_pos (by linarith)
  have hlb0:0<Real.log b:=Real.log_pos (by linarith)
  have hlogab:Real.log a≤Real.log b:=Real.log_le_log (by linarith) hab
  have hsub:Q⊆primeListInterval a b := by
    intro p hp
    have hQ:=mem_filter.mp hp
    have hWindow: p∈largePrimes k:=(mem_inter.mp hQ.1).1
    have hPrime := (mem_filter.mp hWindow).2
    have hap:a<(p:ℝ):=by
      apply (Real.sqrt_lt hk0.le (by positivity)).mpr
      exact_mod_cast (show k<p^2 by simpa [pow_two] using hPrime.2)
    have hpb:(p:ℝ)≤b:=Real.le_sqrt_of_sq_le (le_of_not_gt hQ.2)
    exact (primeListInterval_mem (by linarith : 0≤a) (by linarith : 0≤b)).mpr ⟨hPrime.1,hap,hpb⟩
  have hsubset :
      (∑ p∈Q,(p:ℝ)⁻¹)≤∑ p∈primeListInterval a b,(p:ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
  have hratio : Real.log b/Real.log a=1+Real.log A/A := by
    rw [hla,hlb]
    field_simp
  have hloglog:Real.log (Real.log b)-Real.log (Real.log a)≤Real.log A/A := by
    rw [←Real.log_div hlb0.ne' hla0.ne',hratio]
    have h:=Real.log_le_sub_one_of_pos (show 0<1+Real.log A/A by positivity)
    linarith
  have hMab := (abs_le.mp (hM a b ha hab)).2
  have hd : K/Real.log b≤K/Real.log a :=
    div_le_div_of_nonneg_left hK hla0 hlogab
  have hKhalf : K/Real.log a=2*K/A := by rw [hla];field_simp
  rw [hKhalf] at hd hMab
  have hKsplit:2*K/A=2*(K/A):=by ring
  rw [hKsplit] at hd hMab
  change (∑ p∈Q,(p:ℝ)⁻¹)≤(Real.log A+4*K)/A
  have hmain:(Real.log A+4*K)/A=Real.log A/A+4*(K/A):=by ring
  rw [hmain]
  linarith

/-- Combined genuine moderate and very-large-prime costs. -/
theorem periodWindow_total_mass :
    ∃ C:ℝ,0≤C∧∀ S:Finset ℕ,Irreducible S→4≤S.card→1≤Real.log (S.card:ℝ)→
      (∑ p∈periodWindow S S.card,(p:ℝ)⁻¹)≤
        (Real.log (Real.log (S.card:ℝ))+C)/Real.log (S.card:ℝ) := by
  obtain ⟨K,hK,hmid⟩:=periodWindow_middle_mass
  refine ⟨K+2,by linarith,?_⟩
  intro S hI hk hl
  let k:=S.card
  let A:=Real.log (k:ℝ)
  have hA:0<A:=by linarith [show 1≤A from hl]
  have hhigh:=periodWindow_large_mass S hI (show 0<Real.log (S.card:ℝ) by linarith)
  have hlow:=hmid S hk hl
  have he := sum_filter_add_sum_filter_not (periodWindow S k)
    (fun p=>(k:ℝ)*A<(p:ℝ)^2) (fun p=>(p:ℝ)⁻¹)
  change _≤(Real.log A+(K+2))/A
  rw [←he]
  change (∑ p∈(periodWindow S k).filter (fun p:ℕ=>(k:ℝ)*A<(p:ℝ)^2),(p:ℝ)⁻¹)≤2/A at hhigh
  change (∑ p∈(periodWindow S k).filter (fun p:ℕ=>¬(k:ℝ)*A<(p:ℝ)^2),(p:ℝ)⁻¹)≤(Real.log A+K)/A at hlow
  have h:=add_le_add hhigh hlow
  calc
    _ ≤ 2/A+(Real.log A+K)/A := h
    _ = _ := by ring

/-- Third assertion of Lemma available, actual fixed-size irreducible
sets. The additive O(log log k) bound is uniform over all assignments
and all sets, since irreducibility is the true integer notion. -/
theorem irreducible_fixedSize_reciprocal_upper :
    ∃ C:ℝ,0≤C∧∀ S:Finset ℕ,Irreducible S→4≤S.card→1≤Real.log (S.card:ℝ)→
      (reciprocalWeight S:ℝ)≤
        (3/2-Real.log 2)*Real.log (S.card:ℝ) +
          C*(1+Real.log (Real.log (S.card:ℝ))) := by
  obtain ⟨K,hK,hprime⟩:=periodWindow_total_mass
  obtain ⟨J,hJ,havailable⟩:=availableModuli_mass_error
  let C:=J+2*K+3
  refine ⟨C,by unfold C;positivity,?_⟩
  intro S hI hk hl
  let k:=S.card
  let A:=Real.log (k:ℝ)
  have hk0:0<k:=by omega
  have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hA1:1≤A:=hl
  have hA:0<A:=by linarith
  have hlogA:0≤Real.log A:=Real.log_nonneg hA1
  let L:=∑ p∈periodWindow S k,(p:ℝ)⁻¹
  have hL:0≤L:=sum_nonneg fun _ _=>by positivity
  have hm:=periodWindow_mass_bound S hk0 hI.1.1
  change reciprocalMass S≤reciprocalMass (availableModuli k)+1+cutoffHarmonic k*L at hm
  have hwin:=hprime S hI hk hl
  change L≤(Real.log A+K)/A at hwin
  have hH:=cutoffHarmonic_real_bounds hk1
  rw [Nat.floor_natCast] at hH
  have hHhi:cutoffHarmonic k≤1+A:=hH.2
  have hprod:cutoffHarmonic k*L≤2*(Real.log A+K) := by
    calc
      _ ≤ (1+A)*L :=mul_le_mul_of_nonneg_right hHhi hL
      _ ≤ (1+A)*((Real.log A+K)/A) :=mul_le_mul_of_nonneg_left hwin (by positivity)
      _ ≤ _ := by
        have he:(1+A)*((Real.log A+K)/A)=((1+A)/A)*(Real.log A+K):=by ring
        rw [he]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply (div_le_iff₀ hA).mpr
        linarith
  have hav:reciprocalMass (availableModuli k)≤(3/2-Real.log 2)*A+J := by
    have h:|reciprocalMass (availableModuli k)-(3/2-Real.log 2)*A|≤J:=havailable k hk
    linarith [(abs_le.mp h).2]
  rw [←reciprocalMass_eq_weight]
  change reciprocalMass S≤(3/2-Real.log 2)*A+C*(1+Real.log A)
  unfold C
  nlinarith [mul_nonneg hJ hlogA,mul_nonneg hK hlogA]

end Erdos1189
