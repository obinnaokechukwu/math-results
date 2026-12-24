module
public import TuranConvex.InteriorTest
public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.BodyAutocorrelation
import TuranConvex.PositiveDefinite
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
public section
open MeasureTheory Filter
open scoped Pointwise Topology
namespace TuranConvex

/-- A Hausdorff perturbation smaller than ερ lies between the two indicated homothetic copies. -/
theorem symmetricBody_hausdorff_sandwich {d : ℕ} (K L : SymmetricBody d) (ρ ε : ℝ)
    (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε < 1)
    (hin : Metric.closedBall (0 : Ambient d) ρ ⊆ (K.1 : Set (Ambient d)))
    (hKL : dist K L < ε*ρ) :
    (1-ε) • (K.1 : Set (Ambient d)) ⊆ (L.1 : Set (Ambient d)) ∧
    (L.1 : Set (Ambient d)) ⊆ (1+ε) • (K.1 : Set (Ambient d)) := by
  let S := (K.1 : Set (Ambient d)); let T := (L.1 : Set (Ambient d))
  have hdist : Metric.hausdorffDist S T < ε*ρ := hKL
  obtain ⟨r,hr₀,hr⟩ := exists_between hdist
  have her : 0 < ε*ρ := mul_pos hε hρ
  have hfin : Metric.hausdorffEDist S T ≠ ⊤ := ConvexBody.hausdorffEDist_ne_top
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    by_contra hn
    obtain ⟨f,a,ha,haf⟩ := geometric_hahn_banach_closed_point L.1.convex L.1.isClosed hn
    have hfpos : 0 < ‖f‖ := by
      apply norm_pos_iff.mpr; intro H
      obtain ⟨l,hl⟩ := L.1.nonempty
      have ha' := ha l hl
      rw [H] at ha' haf; simpa using (lt_trans ha' haf)
    have hh : ‖f‖*r/(ε*ρ) < ‖f‖ := (div_lt_iff₀ her).mpr (mul_lt_mul_of_pos_left hr hfpos)
    obtain ⟨v,hv,hfv⟩ := f.exists_lt_re_apply_of_lt_opNorm hh
    change ‖f‖*r/(ε*ρ) < f v at hfv
    have hm : ρ • v ∈ S := hin (by rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]; nlinarith [mul_lt_mul_of_pos_left hv hρ])
    let z := (1-ε) • y + ε • (ρ • v)
    have hz : z ∈ S := K.1.convex hy hm (sub_nonneg.mpr hε1.le) hε.le (sub_add_cancel 1 ε)
    obtain ⟨l,hl,hclose⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hz hr₀ hfin
    have hnorm : f z-f l ≤ ‖f‖*dist z l := by
      have H := f.le_opNorm (z-l)
      rw [map_sub,Real.norm_eq_abs,←dist_eq_norm] at H
      exact (le_abs_self _).trans H
    have hlt := hnorm.trans_lt (mul_lt_mul_of_pos_left hclose hfpos)
    have heq : f z = f ((1-ε) • y) + ε*ρ*f v := by simp [z]; ring
    rw [heq] at hlt
    have H := (div_lt_iff₀ her).mp hfv
    nlinarith [ha l hl]
  · intro x hx
    obtain ⟨y,hy,hclose⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx hdist hfin
    let v := ε⁻¹ • (x-y)
    have hv : v ∈ S := hin (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε)]
      rw [← dist_eq_norm, inv_mul_eq_div]
      apply (div_le_iff₀ hε).mpr
      linarith [dist_comm x y])
    let a := (1+ε)⁻¹
    let b := ε/(1+ε)
    have H : 0 < 1+ε := by linarith
    have hab : a+b=1 := by dsimp [a,b]; field_simp
    refine ⟨a • y + b • v, K.1.convex hy hv (inv_nonneg.mpr H.le) (div_nonneg hε.le H.le) hab, ?_⟩
    change (1+ε) • (a • y + b • v) = x
    rw [smul_add, smul_smul, smul_smul,show (1+ε)*a=1 from mul_inv_cancel₀ H.ne',one_smul,
      show (1+ε)*b=ε by dsimp [b]; field_simp]
    dsimp [v]; rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]; abel

private theorem scaled_objective_mem {d : ℕ} {U : Set (Ambient d)} {r b : ℝ} (hr : 0<r) (hU : IsCompact U)
    (hb : b ∈ ObjectiveValues U) : r^d*b ∈ ObjectiveValues (r • U) := by
  obtain ⟨f,hf,rfl⟩ := hb
  let g := fun x : Ambient d ↦ f (r⁻¹ • x)
  have hpd : PositiveDefinite g := by
    intro m x; simpa only [g,smul_sub] using hf.2.1 m (fun i ↦ r⁻¹ • x i)
  have hs : tsupport g ⊆ r • U := by
    apply closure_minimal _ (hU.smul r).isClosed
    intro x hx
    exact ⟨r⁻¹ • x,hf.2.2.2 (subset_tsupport f (Function.mem_support.mpr (Function.mem_support.mp hx))),
      by change r • r⁻¹ • x = x; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]⟩
  refine ⟨g, ⟨hf.1.comp (continuous_const_smul _),hpd,by simpa [g] using hf.2.2.1,hs⟩,?_⟩
  change _ = (∫ x : Ambient d, f (r⁻¹ • x)).re
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f hr.le,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp

/-- Positive dilations scale the actual Turán supremum by the Euclidean Jacobian. -/
theorem turanConstant_pos_smul {d : ℕ} (U : Set (Ambient d)) (r : ℝ) (hr : 0 < r)
    (hU : IsCompact U) (hne : (ObjectiveValues U).Nonempty) :
    turanConstant (r • U) = r^d * turanConstant U := by
  have H {S : Set (Ambient d)} {t : ℝ} (ht : 0<t) (hc : IsCompact S) (hn : (ObjectiveValues S).Nonempty) :
      t^d * turanConstant S ≤ turanConstant (t • S) := by
    have htp := pow_pos ht d
    rw [mul_comm,←le_div_iff₀ htp]
    apply csSup_le hn
    intro b hb
    apply (le_div_iff₀ htp).mpr
    rw [mul_comm]
    exact le_csSup (objectiveValues_bddAbove_isCompact (hc.smul t)) (scaled_objective_mem ht hc hb)
  obtain ⟨b,hb⟩ := hne
  have hi := H (inv_pos.mpr hr) (hU.smul r) ⟨_,scaled_objective_mem hr hU hb⟩
  rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul,inv_pow,inv_mul_eq_div] at hi
  exact le_antisymm (by simpa [mul_comm] using (div_le_iff₀ (pow_pos hr d)).mp hi) (H hr hU ⟨b,hb⟩)

private theorem objective_double_nonempty {d : ℕ} (K : SymmetricBody d) :
    (ObjectiveValues ((2:ℝ) • (K.1 : Set (Ambient d)))).Nonempty := by
  obtain ⟨hg,hm⟩ := normalized_bodyAutocorrelation_admissible K
  exact ⟨_,_,hg,hm.symm⟩

private theorem symmetricBody_closed_inball {d : ℕ} (K : SymmetricBody d) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall (0 : Ambient d) ρ ⊆ (K.1 : Set (Ambient d)) := by
  let s := (K.1 : Set (Ambient d))
  have hzero : (0 : Ambient d) ∈ interior s := by
    obtain ⟨x,hx⟩ := K.2.2
    have hn : -x ∈ interior s := by
      apply interior_maximal (t := (fun z : Ambient d ↦ -z) ⁻¹' interior s) (s:=s) ?_ (isOpen_interior.preimage continuous_neg)
      · simpa using hx
      · intro y hy; change y ∈ (K.1 : Set (Ambient d)); simpa using K.2.1 (-y) (interior_subset hy)
    simpa only [midpoint_self_neg] using K.1.convex.interior.midpoint_mem hx hn
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  exact ⟨R/2,by positivity,(Metric.closedBall_subset_ball (by linarith : R/2<R)).trans hs⟩

private theorem ratio_components_sandwich {d : ℕ} (K L : SymmetricBody d) (ρ ε : ℝ)
    (hρ : 0<ρ) (hε : 0<ε) (hε1 : ε<1) (hin : Metric.closedBall (0 : Ambient d) ρ ⊆ (K.1 : Set (Ambient d)))
    (hKL : dist K L < ε*ρ) :
    let s := (K.1 : Set (Ambient d)); let t := (L.1 : Set (Ambient d))
    ((1-ε)^d*turanConstant ((2:ℝ) • s) ≤ turanConstant ((2:ℝ) • t) ∧
       turanConstant ((2:ℝ) • t) ≤ (1+ε)^d*turanConstant ((2:ℝ) • s)) ∧
     ((1-ε)^d*(volume s).toReal ≤ (volume t).toReal ∧
       (volume t).toReal ≤ (1+ε)^d*(volume s).toReal) := by
  dsimp only
  let s := (K.1 : Set (Ambient d)); let t := (L.1 : Set (Ambient d))
  obtain ⟨hl,hu⟩ := symmetricBody_hausdorff_sandwich K L ρ ε hρ hε hε1 hin hKL
  have hlo : 0<1-ε := sub_pos.mpr hε1
  have hhi : 0<1+ε := by linarith
  have h₁ : (1-ε) • ((2:ℝ) • s) ⊆ (2:ℝ) • t := by
    rw [smul_comm]; exact Set.smul_set_mono hl
  have h₂ : (2:ℝ) • t ⊆ (1+ε) • ((2:ℝ) • s) := by
    rw [smul_comm (1+ε)]; exact Set.smul_set_mono hu
  have hc := K.1.isCompact.smul (2:ℝ)
  have hm {S T : Set (Ambient d)} (hst : S ⊆ T) (hn : (ObjectiveValues S).Nonempty) (hk : IsCompact T) :
      turanConstant S ≤ turanConstant T := csSup_le_csSup (objectiveValues_bddAbove_isCompact hk) hn (objectiveValues_mono hst)
  have hscl (r : ℝ) (hr : 0<r) : (volume (r • s)).toReal = r^d*(volume s).toReal := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    simp
  have vl : (volume ((1-ε) • s)).toReal ≤ (volume t).toReal := ENNReal.toReal_mono L.1.isCompact.measure_ne_top (measure_mono hl)
  have vu : (volume t).toReal ≤ (volume ((1+ε) • s)).toReal := ENNReal.toReal_mono (K.1.isCompact.smul (1+ε)).measure_ne_top (measure_mono hu)
  obtain ⟨b,hb⟩ := objective_double_nonempty K
  exact ⟨⟨(turanConstant_pos_smul _ _ hlo hc ⟨b,hb⟩) ▸ hm h₁ ⟨_,scaled_objective_mem hlo hc hb⟩ (L.1.isCompact.smul _),
    (turanConstant_pos_smul _ _ hhi hc ⟨b,hb⟩) ▸ hm h₂ (objective_double_nonempty L) (hc.smul _)⟩,
    ⟨(hscl _ hlo) ▸ vl,(hscl _ hhi) ▸ vu⟩⟩

/-- The genuine ratio is continuous for the inherited Hausdorff metric. -/
theorem continuous_turan_volume_ratio (d : ℕ) :
    Continuous (fun K : SymmetricBody d ↦
      turanConstant ((2:ℝ) • (K.1 : Set (Ambient d))) / (volume (K.1 : Set (Ambient d))).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro K
  obtain ⟨ρ,hρ,hin⟩ := symmetricBody_closed_inball K
  let e := fun L : SymmetricBody d ↦ (2/ρ)*dist K L
  let F := fun L : SymmetricBody d ↦ turanConstant ((2:ℝ) • (L.1 : Set (Ambient d)))
  let V := fun L : SymmetricBody d ↦ (volume (L.1 : Set (Ambient d))).toReal
  have he : Tendsto e (𝓝 K) (𝓝 0) := by
    have H : Continuous e := continuous_const.mul (continuous_const.dist continuous_id)
    simpa [e] using (H.continuousAt (x:=K)).tendsto
  have hbounds : ∀ᶠ L in 𝓝 K,
      ((1-e L)^d*F K ≤ F L ∧ F L ≤ (1+e L)^d*F K) ∧
      ((1-e L)^d*V K ≤ V L ∧ V L ≤ (1+e L)^d*V K) := by
    filter_upwards [he.eventually_lt_const (zero_lt_one : (0:ℝ)<1)] with L hL
    by_cases h : K=L
    · subst L; simp [e]
    have hdist : 0<dist K L := dist_pos.mpr h
    have hepos : 0<e L := mul_pos (div_pos (by norm_num) hρ) hdist
    have hclose : dist K L < e L*ρ := by
      have hmul : e L*ρ = 2*(dist K L) := by dsimp [e]; field_simp
      rw [hmul]; linarith
    exact ratio_components_sandwich K L ρ (e L) hρ hepos hL hin hclose
  have squeeze (G : SymmetricBody d → ℝ) (h : ∀ᶠ L in 𝓝 K, (1-e L)^d*G K ≤ G L ∧ G L ≤ (1+e L)^d*G K) :
      ContinuousAt G K := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (h.mono fun _ x ↦ x.1) (h.mono fun _ x ↦ x.2)
    · simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub he).pow d).mul_const (G K)
    · simpa using (((tendsto_const_nhds (x:=(1:ℝ))).add he).pow d).mul_const (G K)
  exact (squeeze F (hbounds.mono fun _ h ↦ h.1)).div (squeeze V (hbounds.mono fun _ h ↦ h.2)) (bodyAutocorrelation_identities K).1.ne'

/-- Openness, not density, of the strict failure locus in the stated body space. -/
theorem isOpen_turan_strict_locus (d : ℕ) :
    IsOpen {K : SymmetricBody d | (volume (K.1 : Set (Ambient d))).toReal <
      turanConstant ((2:ℝ) • (K.1 : Set (Ambient d)))} := by
  have hset : {K : SymmetricBody d | (volume (K.1 : Set (Ambient d))).toReal < turanConstant ((2:ℝ) • (K.1 : Set (Ambient d)))} =
      (fun K : SymmetricBody d ↦ turanConstant ((2:ℝ) • (K.1 : Set (Ambient d))) / (volume (K.1 : Set (Ambient d))).toReal) ⁻¹' Set.Ioi (1:ℝ) := by
    ext K
    change _ < _ ↔ 1 < _ / _
    rw [lt_div_iff₀ (bodyAutocorrelation_identities K).1,one_mul]
  rw [hset]
  exact isOpen_Ioi.preimage (continuous_turan_volume_ratio d)
end TuranConvex
