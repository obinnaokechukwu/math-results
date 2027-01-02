module
public import Erdos1189.CutoffPartition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

noncomputable def cutoffTailProbability (F:Finset (Finset ℕ)) (z:ℝ) (A:Finset (Finset ℕ)) : ℝ :=
  cutoffFamilyWeight A z/cutoffFamilyWeight F z

theorem cutoffFamilyWeight_eventually_pos (F:ℕ→Finset (Finset ℕ)) (hD:CutoffDensityProfile F)
    (z:ℝ) (hz:0<z) : ∀ᶠ x:ℕ in atTop,0<cutoffFamilyWeight (F x) z := by
  let c:=1-Real.log 2
  let t:=c/2
  have hc:0<c:=density_constant_bounds.1
  have ht:0<t:=by unfold t;linarith
  have htc:t<c:=by unfold t;linarith
  let k:ℕ→ℕ:=fun x=>⌊t*(x:ℝ)⌋₊
  have h:=hD k t ht htc (density_optimal_index_ratio t ht)
  have heq:t/c=1/2:=by unfold t;field_simp
  rw [heq] at h
  have hPos:0<c*binaryEntropy (1/2):=mul_pos hc (binaryEntropy_pos (by norm_num) (by norm_num))
  filter_upwards [h.eventually (lt_mem_nhds hPos)] with x hx
  have hN:0<((F x).filter (fun S=>S.card=k x)).card:=by
    by_contra! hbad
    have he:=Nat.eq_zero_of_le_zero hbad
    simp [he] at hx
  exact cutoffFamilyWeight_pos ((Finset.card_pos.mp hN).mono (Finset.filter_subset _ _)) hz

noncomputable def cutoffTiltExponent (z a v:ℝ) : ℝ :=
  -v*a+(1-Real.log 2)*(Real.log (1+z*Real.exp v)-Real.log (1+z))

theorem cutoffTilt_deriv (z a:ℝ) (hz:0<z) :
    HasDerivAt (cutoffTiltExponent z a) ((1-Real.log 2)*z/(1+z)-a) 0 := by
  have hExp:HasDerivAt (fun v:ℝ=>1+z*Real.exp v) z 0:=by
    simpa only [Real.exp_zero,mul_one] using ((Real.hasDerivAt_exp 0).const_mul z).const_add 1
  have hLog:=hExp.log (show 1+z*Real.exp 0≠0 by positivity)
  have hTerm:HasDerivAt (fun v:ℝ=>(-v)*a) (-a) 0:=by
    simpa only [neg_one_mul,Pi.neg_apply,id_eq] using (hasDerivAt_id (0:ℝ)).neg.mul_const a
  have hOther:= (hLog.sub_const (Real.log (1+z))).const_mul (1-Real.log 2)
  have h:=hTerm.add hOther
  simp only [Real.exp_zero,mul_one] at h
  convert h using 1
  · ext v
    rfl
  · ring

theorem cutoffTilt_positive (z a:ℝ) (hz:0<z) (ha:(1-Real.log 2)*z/(1+z)<a) :
    ∃ v:ℝ,0<v ∧ cutoffTiltExponent z a v<0 := by
  have hDer:=cutoffTilt_deriv z a hz
  have hs:=hDer.tendsto_slope_zero_right
  have hNeg: (1-Real.log 2)*z/(1+z)-a<0:=sub_neg.mpr ha
  have hEv:=hs.eventually (gt_mem_nhds hNeg)
  have hSet:∀ᶠ v:ℝ in 𝓝[>] (0:ℝ),0<v := self_mem_nhdsWithin
  obtain ⟨v,hv,hvS⟩:=(hSet.and hEv).exists
  have hZero:cutoffTiltExponent z a 0=0:=by simp [cutoffTiltExponent]
  simp only [zero_add,hZero,sub_zero,smul_eq_mul] at hvS
  have hEq:v*(v⁻¹*cutoffTiltExponent z a v)=cutoffTiltExponent z a v:=by field_simp [hv.ne']
  exact ⟨v,hv,hEq ▸ mul_neg_of_pos_of_neg hv hvS⟩

theorem cutoffTilt_negative (z a:ℝ) (hz:0<z) (ha:a<(1-Real.log 2)*z/(1+z)) :
    ∃ v:ℝ,v<0 ∧ cutoffTiltExponent z a v<0 := by
  have hDer:=cutoffTilt_deriv z a hz
  have hs:=hDer.tendsto_slope_zero_left
  have hPos:0<(1-Real.log 2)*z/(1+z)-a:=sub_pos.mpr ha
  have hEv:=hs.eventually (lt_mem_nhds hPos)
  have hSet:∀ᶠ v:ℝ in 𝓝[<] (0:ℝ),v<0 := self_mem_nhdsWithin
  obtain ⟨v,hv,hvS⟩:=(hSet.and hEv).exists
  have hZero:cutoffTiltExponent z a 0=0:=by simp [cutoffTiltExponent]
  simp only [zero_add,hZero,sub_zero,smul_eq_mul] at hvS
  have hEq:v*(v⁻¹*cutoffTiltExponent z a v)=cutoffTiltExponent z a v:=by field_simp [hv.ne]
  exact ⟨v,hv,hEq ▸ mul_neg_of_neg_of_pos hv hvS⟩

/-- A finite exponential-moment bound for either tail, with the exact
event contained in the same weighted finite cutoff roster. -/
theorem cutoff_tilt_finite (F A:Finset (Finset ℕ)) (hA:A⊆F) (z v m:ℝ) (hz:0<z)
    (hTail:∀ S∈A,v*m≤v*(S.card:ℝ)) :
    cutoffFamilyWeight A z≤Real.exp (-v*m)*cutoffFamilyWeight F (z*Real.exp v) := by
  unfold cutoffFamilyWeight
  rw [mul_sum]
  calc
    _≤∑ S∈A,Real.exp (-v*m)*(z*Real.exp v)^S.card := by
      apply sum_le_sum
      intro S hS
      have hExp:Real.exp (-v*(S.card:ℝ))≤Real.exp (-v*m):=Real.exp_le_exp.mpr (by linarith [hTail S hS])
      have he : z^S.card=Real.exp (-v*(S.card:ℝ))*(z*Real.exp v)^S.card:=by
        rw [mul_pow,←Real.exp_natCast_mul]
        have hE:Real.exp (-v*(S.card:ℝ))*Real.exp ((S.card:ℝ)*v)=1:=by rw [←Real.exp_add,show -v*(S.card:ℝ)+(S.card:ℝ)*v=0 by ring,Real.exp_zero]
        rw [mul_left_comm, hE,mul_one]
      rw [he]
      exact mul_le_mul_of_nonneg_right hExp (pow_nonneg (mul_nonneg hz.le (Real.exp_pos v).le) _)
    _≤_:=sum_le_sum_of_subset_of_nonneg hA (fun _ _ _=>mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg hz.le (Real.exp_pos _).le) _))

theorem cutoff_exponential_tilt (F:ℕ→Finset (Finset ℕ))
    (hF:∀ x S,S∈F x→S⊆availableModuli x) (hD:CutoffDensityProfile F)
    (A:ℕ→Finset (Finset ℕ)) (hA:∀ x,A x⊆F x)
    (z a v:ℝ) (hz:0<z) (hneg:cutoffTiltExponent z a v<0)
    (hTail:∀ x S,S∈A x→v*(a*(x:ℝ))≤v*(S.card:ℝ)) :
    ∃ δ:ℝ,0<δ∧∀ᶠ x:ℕ in atTop,cutoffTailProbability (F x) z (A x)≤Real.exp (-δ*(x:ℝ)) := by
  let δ:=-(cutoffTiltExponent z a v)/2
  have hδ:0<δ:=by unfold δ;linarith
  refine ⟨δ,hδ,?_⟩
  have hzv:0<z*Real.exp v:=mul_pos hz (Real.exp_pos v)
  have hP:=cutoff_partition_limit F hF hD z hz
  have hPv:=cutoff_partition_limit F hF hD (z*Real.exp v) hzv
  have hRate: Tendsto (fun x:ℕ=>-v*a+Real.log (cutoffFamilyWeight (F x) (z*Real.exp v))/(x:ℝ)-
      Real.log (cutoffFamilyWeight (F x) z)/(x:ℝ)) atTop (𝓝 (cutoffTiltExponent z a v)) := by
    have h:= (hPv.const_add (-v*a)).sub hP
    convert h using 1; unfold cutoffTiltExponent; ring
  have hRateSmall:=hRate.eventually (gt_mem_nhds (show cutoffTiltExponent z a v< -δ by unfold δ;linarith))
  filter_upwards [hRateSmall,cutoffFamilyWeight_eventually_pos F hD z hz,
    cutoffFamilyWeight_eventually_pos F hD _ hzv,eventually_ge_atTop (1:ℕ)] with x hs hP0 hPv0 hx
  have hx0:0<(x:ℝ):=by exact_mod_cast hx
  have ht:=cutoff_tilt_finite (F x) (A x) (hA x) z v (a*(x:ℝ)) hz (hTail x)
  unfold cutoffTailProbability
  refine (div_le_div_of_nonneg_right ht hP0.le).trans ?_
  have hB : 0< Real.exp (-v*(a*(x:ℝ)))*cutoffFamilyWeight (F x) (z*Real.exp v)/cutoffFamilyWeight (F x) z :=
    div_pos (mul_pos (Real.exp_pos _) hPv0) hP0
  have heLog : Real.log (Real.exp (-v*(a*(x:ℝ)))*cutoffFamilyWeight (F x) (z*Real.exp v)/cutoffFamilyWeight (F x) z) =
      -v*(a*(x:ℝ))+Real.log (cutoffFamilyWeight (F x) (z*Real.exp v))-Real.log (cutoffFamilyWeight (F x) z):=by
    rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hPv0.ne') hP0.ne',Real.log_mul (Real.exp_ne_zero _) hPv0.ne',Real.log_exp]
  have heRate : (-v*(a*(x:ℝ))+Real.log (cutoffFamilyWeight (F x) (z*Real.exp v))-Real.log (cutoffFamilyWeight (F x) z))/(x:ℝ) =
      -v*a+Real.log (cutoffFamilyWeight (F x) (z*Real.exp v))/(x:ℝ)-Real.log (cutoffFamilyWeight (F x) z)/(x:ℝ):=by field_simp [hx0.ne']
  rw [←heRate] at hs
  rw [←Real.exp_log hB,heLog]
  apply Real.exp_le_exp.mpr
  exact ((div_lt_iff₀ hx0).mp hs).le

/-- The normalized finite cutoff measure is exponentially concentrated at
the exact density cz/(1+z), for both unrestricted and weight-filtered families. -/
theorem cutoff_exponential_concentration (F:ℕ→Finset (Finset ℕ))
    (hF:∀ x S,S∈F x→S⊆availableModuli x) (hD:CutoffDensityProfile F)
    (z ε:ℝ) (hz:0<z) (he:0<ε) :
    ∃ δ:ℝ,0<δ∧∀ᶠ x:ℕ in atTop,
      cutoffTailProbability (F x) z ((F x).filter (fun S=>|(S.card:ℝ)/(x:ℝ)-(1-Real.log 2)*z/(1+z)| > ε))≤
        2*Real.exp (-δ*(x:ℝ)) := by
  let t:=(1-Real.log 2)*z/(1+z)
  let U:ℕ→Finset (Finset ℕ):=fun x=>(F x).filter (fun S=>(t+ε)*(x:ℝ)≤S.card)
  let L:ℕ→Finset (Finset ℕ):=fun x=>(F x).filter (fun S=>(S.card:ℝ)≤(t-ε)*(x:ℝ))
  obtain ⟨v,hv,hvneg⟩:=cutoffTilt_positive z (t+ε) hz (by change t<t+ε;linarith)
  obtain ⟨w,hw,hwneg⟩:=cutoffTilt_negative z (t-ε) hz (by change t-ε<t;linarith)
  obtain ⟨δu,hδu,hu⟩:=cutoff_exponential_tilt F hF hD U (fun x=>filter_subset _ _) z (t+ε) v hz hvneg
    (fun x S hS=>mul_le_mul_of_nonneg_left (mem_filter.mp hS).2 hv.le)
  obtain ⟨δl,hδl,hl⟩:=cutoff_exponential_tilt F hF hD L (fun x=>filter_subset _ _) z (t-ε) w hz hwneg
    (fun x S hS=>mul_le_mul_of_nonpos_left (mem_filter.mp hS).2 hw.le)
  let δ:=min δu δl
  refine ⟨δ,lt_min hδu hδl,?_⟩
  filter_upwards [hu,hl,cutoffFamilyWeight_eventually_pos F hD z hz,eventually_ge_atTop (1:ℕ)] with x hU hL hP hx
  let A:=(F x).filter (fun S=>|(S.card:ℝ)/(x:ℝ)-t| > ε)
  have hx0:0<(x:ℝ):=by exact_mod_cast hx
  have hCover:A⊆U x∪L x:=by
    intro S hS
    obtain ⟨hSF,hFar⟩:=mem_filter.mp hS
    have hFar':¬ |(S.card:ℝ)/(x:ℝ)-t|≤ε:=not_le_of_gt hFar
    rw [abs_le] at hFar'
    by_cases hLow : (S.card:ℝ)/(x:ℝ)≤t-ε
    · exact mem_union_right _ (mem_filter.mpr ⟨hSF,(div_le_iff₀ hx0).mp hLow⟩)
    · have hHigh:t+ε≤(S.card:ℝ)/(x:ℝ):=by
        by_contra! hh
        exact hFar' ⟨by linarith,by linarith⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hSF,(le_div_iff₀ hx0).mp hHigh⟩)
  have hSum:cutoffFamilyWeight A z≤cutoffFamilyWeight (U x) z+cutoffFamilyWeight (L x) z:=by
    unfold cutoffFamilyWeight
    refine (sum_le_sum_of_subset_of_nonneg hCover (fun S _ _=>pow_nonneg hz.le S.card)).trans ?_
    have hEq:(∑ S∈U x∪L x,z^S.card)=(∑ S∈U x\L x,z^S.card)+∑ S∈L x,z^S.card:=by
      rw [←Finset.sdiff_union_self_eq_union,Finset.sum_union Finset.sdiff_disjoint]
    rw [hEq]
    apply add_le_add_left
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun S _ _=>pow_nonneg hz.le S.card)
  change cutoffTailProbability (F x) z A≤_
  unfold cutoffTailProbability at hU hL ⊢
  have hSumDiv := div_le_div_of_nonneg_right hSum hP.le
  rw [add_div] at hSumDiv
  have hEu:Real.exp (-δu*(x:ℝ))≤Real.exp (-δ*(x:ℝ)):=Real.exp_le_exp.mpr (by nlinarith [min_le_left δu δl])
  have hEl:Real.exp (-δl*(x:ℝ))≤Real.exp (-δ*(x:ℝ)):=Real.exp_le_exp.mpr (by nlinarith [min_le_right δu δl])
  linarith

end Erdos1189
