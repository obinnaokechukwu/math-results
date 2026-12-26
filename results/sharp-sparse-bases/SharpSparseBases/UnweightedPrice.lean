module
public import SharpSparseBases.UnweightedMomentLimit
@[expose] public section
open Filter Topology Real
namespace SharpSparseBases.UnweightedAsymptotic.Parameters
open WeightedAsymptotic
variable {d : ℕ} (P:Parameters d)

noncomputable def pivotPrice (ε W : ℝ) (n:ℕ) :=
  4/P.threshold ε n*((P.pivotRows ε n:ℝ)+W*(d+(P.r n:ℝ)/P.pivotRows ε n))
noncomputable def samplePrice (ε W : ℝ) (n:ℕ) :=
  1/((1-ε)*(P.k ε n:ℝ))+W*(d+1:ℕ)*(P.b n:ℝ)/(ε^2*(P.r n:ℝ)/2)

theorem pivot_rows_legal (H:P.InRange) {ε:ℝ} (he0:0<ε) (he:ε<1) :
    ∀ᶠ n in atTop,0<P.pivotRows ε n ∧
      (P.pivotRows ε n:ℝ)≤(P.exceptional ε n:ℝ)*P.threshold ε n/(2*P.r n) := by
  have h := (((LogScale.const H.N_top (by norm_num : 0<(2:ℝ))).mul (P.r_scale H)).mul
    (P.pivotRows_scale H he0)).div ((P.exceptional_scale H he0).mul (P.threshold_scale H he0.le he))
  have hn : (0:ℝ)+1/(d+2:ℕ)+ε/(4*(d+2:ℕ))-(ε/(2*(d+2:ℕ))+1/(d+2:ℕ))<0 := by
    have hp : 0<ε/(4*(d+2:ℕ)) := by positivity
    nlinarith only [hp,show ε/(2*(d+2:ℕ))=2*(ε/(4*(d+2:ℕ))) by ring]
  have hz := h.to_zero H.N_top hn
  filter_upwards [(P.pivotRows_scale H he0).1,(P.r_scale H).1,(P.exceptional_scale H he0).1,
    (P.threshold_scale H he0.le he).1,hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hs hr hS hH hz
  refine ⟨by exact_mod_cast hs,?_⟩
  apply (le_div_iff₀ (by positivity : 0<2*(P.r n:ℝ))).mpr
  have hh := (div_lt_iff₀ (by positivity : 0<(P.exceptional ε n:ℝ)*P.threshold ε n)).mp hz
  nlinarith only [hh]

theorem pivot_price_zero (H:P.InRange) {ε W:ℝ} (he0:0<ε) (he:ε<1) (_hW:1≤W) :
    Tendsto (fun n=>(P.k ε n:ℝ)*P.pivotPrice ε W n) atTop (𝓝 0) := by
  have hk := P.k_scale H he0.le he
  have hs := P.pivotRows_scale H he0
  have ht := P.threshold_scale H he0.le he
  have hr := P.r_scale H
  have h1 := (hk.mul hs).div ht
  have h2 := hk.div ht
  have h3 := (hk.mul (hr.div hs)).div ht
  have ha : (0:ℝ)+ε/(4*(d+2:ℕ))-1/(d+2:ℕ)<0 := by
    have hp : (0:ℝ)<1/(d+2:ℕ) := by positivity
    rw [zero_add,show ε/(4*(d+2:ℕ))=(ε/4)*(1/(d+2:ℕ)) by ring]
    nlinarith only [mul_pos (show 0<1-ε/4 by linarith) hp]
  have hb : (0:ℝ)-1/(d+2:ℕ)<0 := by simp; positivity
  have hc : (0:ℝ)+(1/(d+2:ℕ)-ε/(4*(d+2:ℕ)))-1/(d+2:ℕ)<0 := by
    have hp : 0<ε/(4*(d+2:ℕ)) := by positivity
    linarith
  have h := (((h1.to_zero H.N_top ha).const_mul 4).add ((h2.to_zero H.N_top hb).const_mul (4*W*d))).add
    ((h3.to_zero H.N_top hc).const_mul (4*W))
  apply (by simpa using h : Tendsto (fun n=>4*((P.k ε n:ℝ)*P.pivotRows ε n/P.threshold ε n)+
    (4*W*d)*((P.k ε n:ℝ)/P.threshold ε n)+(4*W)*((P.k ε n:ℝ)*(P.r n/(P.pivotRows ε n:ℝ))/P.threshold ε n)) atTop (𝓝 0)).congr'
  filter_upwards [] with n
  unfold pivotPrice
  ring

theorem sample_price_limit (H:P.InRange) {ε W:ℝ} (he0:0<ε) (he:ε<1) (_hW:1≤W) :
    Tendsto (fun n=>(P.k ε n:ℝ)*P.samplePrice ε W n) atTop (𝓝 (1/(1-ε))) := by
  have hz : Tendsto (fun n=>(P.b n:ℝ)*(P.k ε n:ℝ)/P.r n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (P.k_div_L_zero H he)
    · filter_upwards [] with n; positivity
    · filter_upwards [H.N_top.eventually_gt_atTop 1,(P.r_scale H).1] with n hn hr
      have hL : 0<P.L n := log_pos hn
      have hb : (P.b n:ℝ)≤P.r n/P.L n := Nat.floor_le (by unfold rawB; positivity)
      have hh := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (P.k ε n))
      apply (div_le_iff₀ hr).mpr
      convert hh using 1
      ring
  have hh := (tendsto_const_nhds (x:=1/(1-ε))).add (hz.const_mul (2*W*(d+1:ℕ)/ε^2))
  apply (by simpa using hh : Tendsto (fun n=>1/(1-ε)+(2*W*(d+1:ℕ)/ε^2)*((P.b n:ℝ)*(P.k ε n:ℝ)/P.r n)) atTop (𝓝 (1/(1-ε)))).congr'
  filter_upwards [(P.k_scale H he0.le he).1] with n hk
  unfold samplePrice
  field_simp [hk.ne',show 1-ε≠0 by linarith,he0.ne']

end SharpSparseBases.UnweightedAsymptotic.Parameters
