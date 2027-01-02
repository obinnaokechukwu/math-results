module
public import Erdos1189.PrimeBinLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology BigOperators

noncomputable def retainedPrimeMass (P:PrimeBinParameters) (a:RetainedPrimeBin P) : ℝ :=
  ∑ q:RetainedPrimeCode P a,1/(retainedPrimeLabel P a q:ℝ)

theorem retainedPrimeMass_eq (P:PrimeBinParameters) (a:RetainedPrimeBin P) :
    retainedPrimeMass P a=primeBinReciprocal (retainedPrimeSet P a):=by
  unfold retainedPrimeMass primeBinReciprocal
  let E:=roundedBinCodeEquiv P.h P.h_pos (rawPrimeBin P a.val)
  have he :(∑ q:RetainedPrimeCode P a,1/(retainedPrimeLabel P a q:ℝ))=
      ∑ q:↥(retainedPrimeSet P a),1/(q.val:ℝ):=
    Fintype.sum_equiv E _ _ (fun _=>rfl)
  rw [he,Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun p:ℕ=>1/(p:ℝ))

theorem retainedPrimeMass_nonneg (P:PrimeBinParameters) (a:RetainedPrimeBin P):0≤retainedPrimeMass P a:=
  sum_nonneg (fun _ _=>by positivity)

theorem retainedPrimeMass_sum_bound (P:PrimeBinParameters) :
    (∑ a:RetainedPrimeBin P,retainedPrimeMass P a)≤primeReciprocalHarmonic P.hi-primeReciprocalHarmonic P.lo := by
  classical
  let e:RetainedPrimeBin P↪RawPrimeBin P:=⟨Subtype.val,Subtype.val_injective⟩
  calc
    _ ≤ ∑ a:RetainedPrimeBin P,primeBinReciprocal (rawPrimeBin P a.val):=sum_le_sum (fun a _=>by
      rw [retainedPrimeMass_eq]
      exact primeBinReciprocal_mono (roundedBin_subset _ _ _))
    _ = ∑ a∈univ.map e,primeBinReciprocal (rawPrimeBin P a):=by rw [sum_map];rfl
    _ ≤ ∑ a:RawPrimeBin P,primeBinReciprocal (rawPrimeBin P a):=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _=>primeBinReciprocal_nonneg _)
    _ ≤ _:=rawPrimeBin_mass_le P

/-- Each actual bin's reciprocal mass is at most β times the population
constant per endpoint. The same physical integer u cancels. -/
theorem retainedPrimeMass_point_bound (P:PrimeBinParameters) (D:ℝ)
    (_hD:0≤D) (a:RetainedPrimeBin P)
    (hPop:(Fintype.card (RetainedPrimeCode P a):ℝ)≤D*(rawPrimeBinEnd P a.val:ℝ)) :
    retainedPrimeMass P a≤P.β*D := by
  let e:=rawPrimeBinEnd P a.val
  have hβ:0<P.β:=by linarith [P.ratio_gt]
  have hRaw:0<(rawPrimeBin P a.val).card:=P.threshold_pos.trans_le a.property
  obtain ⟨p,hp⟩:=card_pos.mp hRaw
  have he:0<(e:ℝ):=by exact_mod_cast (show 0<e from
    ((rawPrimeBin_prime_range P a.val hp).1.pos).trans_le (rawPrimeBin_end P a.val hp).1)
  have hsum:retainedPrimeMass P a≤(Fintype.card (RetainedPrimeCode P a):ℝ)*(P.β/e):=by
    unfold retainedPrimeMass
    calc
      _ ≤ ∑ q:RetainedPrimeCode P a,P.β/(e:ℝ):=sum_le_sum (fun q _=>by
        have hq:=roundedBin_subset P.h P.h_pos _ (retainedPrimeLabel_mem P a q)
        have hq0:0<(retainedPrimeLabel P a q:ℝ):=by exact_mod_cast (rawPrimeBin_prime_range P a.val hq).1.pos
        apply (div_le_div_iff₀ hq0 he).mpr
        simpa using (rawPrimeBin_end P a.val hq).2)
      _ = _:=by simp [nsmul_eq_mul]
  calc
    _≤_:=hsum
    _≤(D*(e:ℝ))*(P.β/(e:ℝ)):=mul_le_mul_of_nonneg_right hPop (div_nonneg hβ.le he.le)
    _=P.β*D:=by field_simp

/-- Actual total same-bin pair-charge is at most β D times the full
raw prime interval mass; nothing is assumed about distribution in bins. -/
theorem retainedPrimeSquareMass_bound (P:PrimeBinParameters) (D:ℝ) (hD:0≤D)
    (hPop:∀ a:RetainedPrimeBin P,(Fintype.card (RetainedPrimeCode P a):ℝ)≤D*(rawPrimeBinEnd P a.val:ℝ)) :
    (∑ a:RetainedPrimeBin P,(retainedPrimeMass P a)^2)≤
      P.β*D*(primeReciprocalHarmonic P.hi-primeReciprocalHarmonic P.lo) := by
  have hβ:0<P.β:=by linarith [P.ratio_gt]
  calc
    _ ≤ ∑ a:RetainedPrimeBin P,P.β*D*retainedPrimeMass P a:=sum_le_sum (fun a _=>by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (retainedPrimeMass_point_bound P D hD a (hPop a)) (retainedPrimeMass_nonneg P a))
    _ = P.β*D*(∑ a:RetainedPrimeBin P,retainedPrimeMass P a):=by rw [mul_sum]
    _ ≤ _:=mul_le_mul_of_nonneg_left (retainedPrimeMass_sum_bound P) (mul_nonneg hβ.le hD)

/-- The literal sum of squared retained-bin reciprocal masses is o(1)
for the paper's geometric bin parameters. -/
theorem retainedPrimeSquareMass_eventually (δ b β:ℝ) (hδ:0<δ) (hδb:δ≤b) (hβ:1<β) :
    ∀ ε:ℝ,0<ε→∀ᶠ x:ℝ in atTop,∀ (P:PrimeBinParameters),
      P.lo=x^δ→P.hi=x^b→P.β=β→
      (∑ a:RetainedPrimeBin P,(retainedPrimeMass P a)^2)<ε := by
  obtain ⟨C,hC,hPop⟩:=retainedPrimeBin_population_bound
  obtain ⟨J,hJ,hM⟩:=primePowerInterval_reciprocal_error
  have hb:0<b:=hδ.trans_le hδb
  let K:=Real.log (b/δ)+J/δ+J/b
  have hK:0≤K:=by
    have hh:1≤b/δ:=(le_div_iff₀ hδ).mpr (by simpa using hδb)
    unfold K
    exact add_nonneg (add_nonneg (Real.log_nonneg hh) (div_nonneg hJ hδ.le)) (div_nonneg hJ hb.le)
  have hT:Tendsto (fun x:ℝ=>(β*(C/δ)*K)/Real.log x) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  intro ε hε
  filter_upwards [(tendsto_order.mp hT).2 ε hε,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,(tendsto_rpow_atTop hδ).eventually_ge_atTop 5] with x hT hx hLog hLo
  intro P hlo hhi hRatio
  have hl:0<Real.log x:=Real.log_pos hx
  have hLo':5≤P.lo:=by rw [hlo];exact hLo
  have hPop':=hPop P x δ hx hδ hLo' hlo.ge
  have hSq:=retainedPrimeSquareMass_bound P ((C/δ)/Real.log x) (by positivity) hPop'
  have hMass:primeReciprocalHarmonic P.hi-primeReciprocalHarmonic P.lo≤K:=by
    rw [hlo,hhi,←primeListInterval_reciprocal (Real.rpow_le_rpow_of_exponent_le hx.le hδb)]
    have hm:=(abs_le.mp (hM δ b x hδ hδb hx (by linarith))).2
    have h1:J/(δ*Real.log x)≤J/δ:=div_le_div_of_nonneg_left hJ hδ (by nlinarith)
    have h2:J/(b*Real.log x)≤J/b:=div_le_div_of_nonneg_left hJ hb (by nlinarith)
    unfold K;linarith
  have h:=mul_le_mul_of_nonneg_left hMass (show 0≤P.β*(C/δ/Real.log x) by rw [hRatio];positivity)
  rw [hRatio] at h
  have hCoeff:P.β*(C/δ/Real.log x)=β*(C/δ/Real.log x):=by rw [hRatio]
  rw [hCoeff] at hSq
  have he:β*(C/δ/Real.log x)*K=β*(C/δ)*K/Real.log x:=by ring
  rw [he] at h
  exact hSq.trans_lt (h.trans_lt hT)

end Erdos1189
