module
public import Erdos1189.MainTransfer
public import Erdos1189.DenseConstructionTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

noncomputable def jointMainError (k:ℕ) (S:Finset ℕ) : ℝ :=
  |(modulusMaximum S:ℝ)/(k:ℝ)-1/(1-Real.log 2)|+
    |(reciprocalWeight S:ℝ)/Real.log (k:ℝ)-(3/2-Real.log 2)|

theorem jointMainError_nonneg (k:ℕ) (S:Finset ℕ) : 0≤jointMainError k S :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem joint_candidate_eventually (h:DenseConstruction) (η:ℝ) (hη:0<η) :
    ∀ᶠ k:ℕ in atTop,∃ S∈irreducibleRoster k,jointMainError k S<η := by
  let c:=1-Real.log 2
  let r:=3/2-Real.log 2
  have hc:0<c:=density_constant_bounds.1
  have hc1:c<1:=density_constant_bounds.2
  have hr:r=c+1/2:=by unfold r c;ring
  let b:=1/c+η/4
  have hb:1/c<b:=by unfold b;linarith
  have hb0:0<b:=(one_div_pos.mpr hc).trans hb
  have hbc:1/b<c:=(div_lt_iff₀ hb0).mpr (by have hh:=(div_lt_iff₀ hc).mp hb;nlinarith)
  let ε:=min (c/8) (min ((c-1/b)/4) (η/4))
  have he:0<ε:=lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hec:ε<c/4:=(min_le_left _ _).trans_lt (by linarith)
  have heb:ε≤(c-1/b)/4:=(min_le_right _ _).trans (min_le_left _ _)
  have heη:ε≤η/4:=(min_le_right _ _).trans (min_le_right _ _)
  let a:=c-2*ε
  have ha:0<a:=by unfold a;linarith
  have ha1:a<1:=by unfold a;linarith
  have hab:1/b<a:=by unfold a;linarith
  have hba:1/a<b:=(div_lt_iff₀ ha).mpr (by have hh:=(div_lt_iff₀ hb0).mp hab;nlinarith)
  have hmLow:∀ᶠ k:ℕ in atTop,1/c-η/2<(enumeratedm k:ℝ)/(k:ℝ):=
    (main_minimum_ratio h).eventually (lt_mem_nhds (show 1/c-η/2<1/c by linarith))
  have hRUp:∀ᶠ k:ℕ in atTop,(enumeratedR k:ℝ)/Real.log (k:ℝ)<r+η/2:=
    (main_reciprocal_ratio h).eventually (gt_mem_nhds (show r<r+η/2 by linarith))
  have hInv:∀ᶠ k:ℕ in atTop,1/(k:ℝ)<η/4:=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (gt_mem_nhds (by linarith : 0<η/4))
  filter_upwards [dense_construction_inverse h ε he hec,hmLow,hRUp,hInv,eventually_ge_atTop (2:ℕ)] with k hS hm hR hSmall hk
  obtain ⟨S,hI,hCard,hMax,hW⟩:=hS
  let x:=⌈(k:ℝ)/a⌉₊
  have hSroster:S∈irreducibleRoster k:=(irreducibleRoster_spec k S).mpr ⟨hI,hCard⟩
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hL:0<Real.log (k:ℝ):=Real.log_pos (by exact_mod_cast (show 1<k by omega))
  have hxLo:(k:ℝ)≤(x:ℝ):=by
    have h: (k:ℝ)≤(k:ℝ)/a:=(le_div_iff₀ ha).mpr (by nlinarith)
    exact h.trans (Nat.le_ceil _)
  have hxHi:(x:ℝ)≤(k:ℝ)/a+1:=(Nat.ceil_lt_add_one (div_nonneg hk0.le ha.le)).le
  have hMaxR:(modulusMaximum S:ℝ)≤(x:ℝ):=by exact_mod_cast hMax
  have hMlow: 1/c-η/2<(modulusMaximum S:ℝ)/(k:ℝ):=by
    have hh:enumeratedm k≤modulusMaximum S:=minOrZero_le _ _ (mem_image.mpr ⟨S,hSroster,rfl⟩)
    exact hm.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hh) hk0.le)
  have hMhi:(modulusMaximum S:ℝ)/(k:ℝ)<1/c+η/2:=by
    have hh:= div_le_div_of_nonneg_right (hMaxR.trans hxHi) hk0.le
    have heq:((k:ℝ)/a+1)/(k:ℝ)=1/a+1/(k:ℝ):=by field_simp [ha.ne',hk0.ne']
    rw [heq] at hh
    unfold b at hba
    linarith
  have hWmax:(reciprocalWeight S:ℝ)≤(enumeratedR k:ℝ):=by
    exact_mod_cast le_maxOrZero _ _ (mem_image.mpr ⟨S,hSroster,rfl⟩)
  have hWup:(reciprocalWeight S:ℝ)/Real.log (k:ℝ)<r+η/2:=
    (div_le_div_of_nonneg_right hWmax hL.le).trans_lt hR
  have hLogx:=Real.log_le_log hk0 hxLo
  have hrε:0≤r-ε:=by linarith
  change (r-ε)*Real.log (x:ℝ)≤(reciprocalWeight S:ℝ) at hW
  have hWlo:r-η/2<(reciprocalWeight S:ℝ)/Real.log (k:ℝ):=by
    have hLB := (mul_le_mul_of_nonneg_left hLogx hrε).trans hW
    apply (lt_div_iff₀ hL).mpr
    exact (mul_lt_mul_of_pos_right (show r-η/2<r-ε by linarith) hL).trans_le hLB
  refine ⟨S,hSroster,?_⟩
  have hA:|(modulusMaximum S:ℝ)/(k:ℝ)-1/c|<η/2:=by rw [abs_lt];constructor <;> linarith
  have hB:|(reciprocalWeight S:ℝ)/Real.log (k:ℝ)-r|<η/2:=by rw [abs_lt];constructor <;> linarith
  change _+_<η
  linarith

/-- The same actual finite roster is used for both extrema. Minimizing
the sum of their normalized errors is a finite form of the manuscript's
diagonal choice of successively smaller tolerances. -/
theorem jointMainError_min_exists (k:ℕ) (hn:(irreducibleRoster k).Nonempty) :
    ∃ S∈irreducibleRoster k,∀ T∈irreducibleRoster k,jointMainError k S≤jointMainError k T := by
  classical
  let A:Finset ℝ:=(irreducibleRoster k).image (jointMainError k)
  obtain ⟨S,hS⟩:=hn
  have hA:A.Nonempty:=⟨_,mem_image.mpr ⟨S,hS,rfl⟩⟩
  obtain ⟨U,hU,he⟩:=mem_image.mp (minOrZero_mem A hA)
  refine ⟨U,hU,?_⟩
  intro T hT
  rw [he]
  exact minOrZero_le A _ (mem_image.mpr ⟨T,hT,rfl⟩)

/-- A single sequence of genuine irreducible sets realizes both sharp
asymptotic extrema simultaneously. -/
theorem simultaneous_main_witness :
    ∃ S:ℕ→Finset ℕ,
      (∀ᶠ k:ℕ in atTop,Irreducible (S k)∧(S k).card=k) ∧
      Tendsto (fun k:ℕ=>(modulusMaximum (S k):ℝ)/(k:ℝ)) atTop (𝓝 (1/(1-Real.log 2))) ∧
      Tendsto (fun k:ℕ=>(reciprocalWeight (S k):ℝ)/Real.log (k:ℝ)) atTop (𝓝 (3/2-Real.log 2)) := by
  classical
  let S:ℕ→Finset ℕ:=fun k=>if hn:(irreducibleRoster k).Nonempty then (jointMainError_min_exists k hn).choose else ∅
  have hMin:∀ᶠ k:ℕ in atTop,S k∈irreducibleRoster k∧∀ T∈irreducibleRoster k,jointMainError k (S k)≤jointMainError k T:=by
    filter_upwards [dense_construction_roster_nonempty dense_construction] with k hn
    unfold S
    rw [dite_eq_left hn]
    exact (jointMainError_min_exists k hn).choose_spec
  have hError:Tendsto (fun k=>jointMainError k (S k)) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hMin,joint_candidate_eventually dense_construction η hη] with k hMin hCand
    obtain ⟨T,hT,hErr⟩:=hCand
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (jointMainError_nonneg _ _)]
    exact (hMin.2 T hT).trans_lt hErr
  refine ⟨S,?_,?_,?_⟩
  · filter_upwards [hMin] with k hk
    exact (irreducibleRoster_spec k (S k)).mp hk.1
  · rw [Metric.tendsto_nhds] at hError ⊢
    intro η hη
    filter_upwards [hError η hη] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (jointMainError_nonneg _ _)] at hk
    rw [Real.dist_eq]
    unfold jointMainError at hk
    linarith [abs_nonneg ((reciprocalWeight (S k):ℝ)/Real.log (k:ℝ)-(3/2-Real.log 2))]
  · rw [Metric.tendsto_nhds] at hError ⊢
    intro η hη
    filter_upwards [hError η hη] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (jointMainError_nonneg _ _)] at hk
    rw [Real.dist_eq]
    unfold jointMainError at hk
    linarith [abs_nonneg ((modulusMaximum (S k):ℝ)/(k:ℝ)-1/(1-Real.log 2))]

end Erdos1189
