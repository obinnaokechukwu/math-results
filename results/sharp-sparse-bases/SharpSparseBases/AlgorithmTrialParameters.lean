module
public import SharpSparseBases.AlgorithmTrialBounds
public import SharpSparseBases.WeightedOrdinaryEnvelope
public import SharpSparseBases.WeightedSourceGrid
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open Filter Topology
open scoped BigOperators
open WeightedAsymptotic WeightedAsymptotic.Parameters

theorem floor_nat_ratio (a b:ℕ) (hb:0<b) : ⌊(a:ℝ)/b⌋₊=a/b := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_lt_iff₀ (by positivity)).mpr
    exact_mod_cast (show a<(a/b+1)*b by rw [mul_comm];exact Nat.lt_mul_div_succ a hb)

theorem floor_half_ratio (a b:ℕ) (hb:0<b) :
    ⌊(a:ℝ)/b/2⌋₊=a/(2*b) := by
  rw [show (a:ℝ)/b/2=(a:ℝ)/(2*b:ℕ) by push_cast;ring]
  exact floor_nat_ratio a (2*b) (by positivity)

theorem threshold_integer (ε:ℝ) (hε:0<ε) (hε1:ε<1) (m:ℕ)
    (hm:2/ε≤(m:ℝ)) :
    let t := ⌈(1-ε)*(m:ℝ)⌉₊
    1≤t ∧ t≤2*m ∧ ε/2≤1-(t:ℝ)/m ∧ 1-(t:ℝ)/m≤ε := by
  dsimp only
  let t:=⌈(1-ε)*(m:ℝ)⌉₊
  have hmpos:0<(m:ℝ):=(div_pos (by norm_num) hε).trans_le hm
  have hn:0<(1-ε)*(m:ℝ):=by positivity
  have hlo:(1-ε)*(m:ℝ)≤t:=Nat.le_ceil _
  have hhi:(t:ℝ)<(1-ε)*(m:ℝ)+1:=Nat.ceil_lt_add_one hn.le
  have hbudget:2≤ε*(m:ℝ):=by
    have := (div_le_iff₀ hε).mp hm
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast hn.trans_le hlo
  · exact_mod_cast (show (t:ℝ)≤2*m by nlinarith only [hhi,hbudget,hmpos])
  · apply le_sub_comm.mp
    apply (div_le_iff₀ hmpos).mpr
    nlinarith only [hhi,hbudget]
  · apply sub_le_comm.mp
    exact (le_div_iff₀ hmpos).mpr hlo

theorem trial_parameter_eventual {d:ℕ} (P:Parameters d) (H:P.InRange)
    {ε:ℝ} (hε:0<ε) (hε1:ε<1) :
    ∀ᶠ n in atTop,(∀i,1≤P.b i n ∧ (P.b i n:ℝ)≤P.r n) ∧
      2/ε≤P.g n*(P.k ε n:ℝ) := by
  have hscale : ∀i,∀ᶠ n in atTop,1≤(P.b i n:ℝ) := fun i=>
    ((P.b_scale H i).to_atTop H.N_top (by positivity)).eventually_ge_atTop 1
  have hrat : ∀i,∀ᶠ n in atTop,(P.b i n:ℝ)≤P.r n := by
    intro i
    have hlog : Tendsto P.L atTop atTop := Real.tendsto_log_atTop.comp H.N_top
    filter_upwards [hlog.eventually_ge_atTop 1,H.W_range i,H.A_ge_one,(P.r_scale H).1] with n hL hW hA hr
    have hP:1≤P.loss n:=by
      unfold Parameters.loss
      have hv:1≤(P.v n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) (P.v n)]
      nlinarith [one_le_pow₀ hv (n:=2),mul_nonneg (show 0≤P.A n-1 by linarith) (show 0≤((P.v n:ℝ)+1)^2-1 by nlinarith)]
    have hd:1≤P.L n*P.W i n*(P.loss n)^4:=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL hW.1) (one_le_pow₀ hP)
    unfold Parameters.b Parameters.rawList
    exact (Nat.floor_le (by positivity : 0≤P.r n/(P.L n*P.W i n*(P.loss n)^4))).trans
      (div_le_self hr.le hd)
  filter_upwards [Filter.eventually_all.mpr hscale,Filter.eventually_all.mpr hrat,
      (P.k_top H hε1).eventually_ge_atTop (2/ε)] with n hb hr hk
  refine ⟨fun i=>⟨by exact_mod_cast hb i,hr i⟩,?_⟩
  have hg:1≤P.g n:=by unfold Parameters.g;exact one_le_pow₀ (by norm_num)
  exact hk.trans (le_mul_of_one_le_left (by positivity) hg)

end SharpSparseBases.Algorithm
