module
public import Erdos1189.DensityEntropySum
public import Erdos1189.MainConstructionModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

/-- The actual upper count is the binomial coefficient of available
integers, not an assignment count. This also applies to every
weight-restricted subroster. -/
theorem density_upper_binomial (x k:ℕ) (F:Finset (Finset ℕ)) (hF:F⊆cutoffRoster x) :
    (F.filter (fun S=>S.card=k)).card≤(availableModuli x).card.choose k := by
  rw [←card_powersetCard]
  apply card_le_card
  intro S hS
  obtain ⟨hSF,hSK⟩:=mem_filter.mp hS
  exact mem_powersetCard.mpr ⟨cutoff_roster_subset_available x S (hF hSF),hSK⟩

theorem available_card_le_x (x:ℕ) : (availableModuli x).card≤x := by
  unfold availableModuli
  exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc];omega)

/-- Upper half of the exact limiting density statement. Eventual
positivity of counted sets is not needed for this half. -/
theorem density_upper_eventual (F:ℕ→Finset (Finset ℕ)) (hF:∀ x,F x⊆cutoffRoster x)
    (k:ℕ→ℕ) (t:ℝ) (ht:0<t) (htc:t<1-Real.log 2)
    (hk:Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t))
    (a:ℝ) (ha:(1-Real.log 2)*binaryEntropy (t/(1-Real.log 2))<a) :
    ∀ᶠ x:ℕ in atTop,Real.log (((F x).filter (fun S=>S.card=k x)).card:ℝ)/(x:ℝ)<a := by
  let c:=1-Real.log 2
  let N:=fun x:ℕ=>(availableModuli x).card
  have hc:0<c:=density_constant_bounds.1
  have hN:Tendsto (fun x:ℕ=>(N x:ℝ)/(x:ℝ)) atTop (𝓝 c):=available_card_ratio
  have hU: Tendsto (fun x:ℕ=>(k x:ℝ)/(N x:ℝ)) atTop (𝓝 (t/c)):=by
    apply (hk.div hN hc.ne').congr'
    filter_upwards [eventually_gt_atTop (0:ℕ),(tendsto_order.mp hN).1 (c/2) (by linarith)] with x hx hNx
    have hxR:0<(x:ℝ):=by exact_mod_cast hx
    have hNx':0<(N x:ℝ):=by
      by_contra! hnn
      have h0 : (N x:ℝ)=0:=le_antisymm hnn (Nat.cast_nonneg _)
      rw [h0,zero_div] at hNx
      linarith
    change ((k x:ℝ)/(x:ℝ))/((N x:ℝ)/(x:ℝ))=(k x:ℝ)/(N x:ℝ)
    field_simp
  have hMain:=hN.mul (density_entropy_continuous.continuousAt.tendsto.comp hU)
  have hLogReal:Tendsto (fun x:ℝ=>Real.log x / x) atTop (𝓝 0):=by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hLog:=hLogReal.comp tendsto_natCast_atTop_atTop
  have hInv:Tendsto (fun x:ℕ=>(1+Real.log 2)/(x:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hTotal:=hMain.add (hLog.add hInv)
  simp only [add_zero] at hTotal
  have hK:∀ᶠ x:ℕ in atTop,k x≤N x:=by
    filter_upwards [(tendsto_order.mp hk).2 ((t+c)/2) (by unfold c;linarith),
      (tendsto_order.mp hN).1 ((t+c)/2) (by unfold c;linarith),eventually_gt_atTop (0:ℕ)] with x h1 h2 hx
    have hxR:0<(x:ℝ):=by exact_mod_cast hx
    exact_mod_cast ((div_lt_div_iff_of_pos_right hxR).mp (h1.trans h2)).le
  filter_upwards [(tendsto_order.mp hTotal).2 a ha,hK,eventually_ge_atTop (1:ℕ)] with x hTotal hK hx
  have hxR:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  have hchoose:=density_upper_binomial x (k x) (F x) (hF x)
  have hlogChoose:Real.log (((F x).filter (fun S=>S.card=k x)).card:ℝ)≤
      Real.log ((N x).choose (k x):ℝ):=by
    by_cases hz:((F x).filter (fun S=>S.card=k x)).card=0
    · rw [hz,Nat.cast_zero,Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hchoose)
  have hEnt:=(density_log_choose_bounds (N x) (k x) hK).2
  have hLn:Real.log ((N x:ℝ)+1)≤Real.log (2*(x:ℝ)):=by
    apply Real.log_le_log (by positivity)
    have hN' : (N x:ℝ)≤(x:ℝ):=by exact_mod_cast available_card_le_x x
    have hX':1≤(x:ℝ):=by exact_mod_cast hx
    linarith
  rw [Real.log_mul (by norm_num) hxR.ne'] at hLn
  have hU':Real.log (((F x).filter (fun S=>S.card=k x)).card:ℝ)/(x:ℝ)≤
      ((N x:ℝ)/(x:ℝ))*binaryEntropy ((k x:ℝ)/(N x:ℝ))+
        (Real.log (x:ℝ)/(x:ℝ)+(1+Real.log 2)/(x:ℝ)):=by
    have hEq: ((N x:ℝ)/(x:ℝ))*binaryEntropy ((k x:ℝ)/(N x:ℝ))+
        (Real.log (x:ℝ)/(x:ℝ)+(1+Real.log 2)/(x:ℝ))=
          ((N x:ℝ)*binaryEntropy ((k x:ℝ)/(N x:ℝ))+Real.log (x:ℝ)+(1+Real.log 2))/(x:ℝ):=by ring
    rw [hEq]
    exact div_le_div_of_nonneg_right (by linarith [hlogChoose,hEnt,hLn]) hxR.le
  exact hU'.trans_lt hTotal

end Erdos1189
