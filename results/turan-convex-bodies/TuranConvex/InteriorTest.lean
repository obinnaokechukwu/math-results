module
public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.ExplicitLower
import TuranConvex.BodyAutocorrelation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public section
open MeasureTheory Filter
open scoped Pointwise Topology
namespace TuranConvex

/-- A strict objective below the supremum on a compact convex set is realized away from the boundary. -/
theorem exists_interior_test_of_lt_turanConstant {d : ℕ} (U : Set (Ambient d)) (c : ℝ)
    (hU : IsCompact U) (hconv : Convex ℝ U) (h0 : (0 : Ambient d) ∈ interior U)
    (hne : (ObjectiveValues U).Nonempty) (hlt : c < turanConstant U) :
    ∃ f : Ambient d → ℂ, Admissible (interior U) f ∧ HasCompactSupport f ∧ c < (∫ x, f x).re := by
  obtain ⟨b,⟨f,hf,hb⟩,hcb⟩ := exists_lt_of_lt_csSup hne (show c < sSup (ObjectiveValues U) from hlt)
  let v := (∫ x, f x).re
  have hc : c < v := by rw [hb] at hcb; exact hcb
  let n := Module.finrank ℝ (Ambient d)
  have hcont : Continuous (fun r : ℝ ↦ r^n*v) := by fun_prop
  have hgt0 : c < (1:ℝ)^n*v := by simpa using hc
  have hlim : ∀ᶠ r : ℝ in 𝓝[<] 1, c < r^n*v :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hgt0)
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hlt1 : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  obtain ⟨r,hr,hr1,hrv⟩ := (hpos.and (hlt1.and hlim)).exists
  let g := fun x : Ambient d ↦ f (r⁻¹ • x)
  have hs : Function.support g ⊆ r • U := by
    intro x hx
    have hm : r⁻¹ • x ∈ U := hf.2.2.2 (subset_tsupport f (Function.mem_support.mpr (Function.mem_support.mp hx)))
    exact ⟨r⁻¹ • x,hm,by change r • r⁻¹ • x = x; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]⟩
  have hts : tsupport g ⊆ r • U := closure_minimal hs (hU.smul r).isClosed
  have hin : r • U ⊆ interior U := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [smul_zero,zero_add] using
      hconv.combo_interior_closure_mem_interior h0 (subset_closure hy)
        (sub_pos.mpr hr1) hr.le (sub_add_cancel 1 r)
  have hgpd : PositiveDefinite g := by
    intro m x
    have H := hf.2.1 m (fun i ↦ r⁻¹ • x i)
    simpa only [g, smul_sub] using H
  refine ⟨g,⟨hf.1.comp (continuous_const_smul _),hgpd,by simpa [g] using hf.2.2.1,hts.trans hin⟩,
    HasCompactSupport.of_support_subset_isCompact (hU.smul r) hs,?_⟩
  change c < (∫ x : Ambient d, f (r⁻¹ • x)).re
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f hr.le]
  rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact hrv

/-- The explicit strict planar lower margin persists with compact support in the open double body. -/
theorem planarStar_explicit_interior_test :
    ∃ f : Ambient 2 → ℂ, Admissible (interior ((2 : ℝ) • planarStarBody)) f ∧ HasCompactSupport f ∧
      (1 + 5/10^45) * (volume planarStarBody).toReal < (∫ x, f x).re := by
  obtain ⟨K,hK⟩ := planarStarBody_symmetricBody
  let s := (K.1 : Set (Ambient 2))
  let U := (2 : ℝ) • s
  have hV : 0 < (volume s).toReal := (bodyAutocorrelation_identities K).1
  have hc : (1+5/10^45)*(volume s).toReal < turanConstant U := by
    apply (lt_div_iff₀ hV).mp
    simpa only [s,U,hK] using planarStar_explicit_lower_ratio
  obtain ⟨f,hf⟩ := (show (ObjectiveValues U).Nonempty from by
    obtain ⟨hg,hm⟩ := normalized_bodyAutocorrelation_admissible K
    exact ⟨(volume s).toReal,_,hg,hm.symm⟩)
  have hzero : (0 : Ambient 2) ∈ interior s := by
    obtain ⟨x,hx⟩ := K.2.2
    have hn : -x ∈ interior s := by
      apply interior_maximal (t := (fun z : Ambient 2 ↦ -z) ⁻¹' interior s)
        (s := s) ?_ (isOpen_interior.preimage continuous_neg)
      · simpa using hx
      · intro y hy; change y ∈ (K.1 : Set (Ambient 2)); simpa using K.2.1 (-y) (interior_subset hy)
    simpa only [midpoint_self_neg] using K.1.convex.interior.midpoint_mem hx hn
  have hzU : (0 : Ambient 2) ∈ interior U := by
    rw [show interior U = (2:ℝ) • interior s from interior_smul₀ (by norm_num) s]
    simpa only [smul_zero] using Set.smul_mem_smul_set (a := (2:ℝ)) hzero
  have H := exists_interior_test_of_lt_turanConstant U _ (K.1.isCompact.smul _) (K.1.convex.smul _) hzU ⟨f,hf⟩ hc
  simpa only [U,s,hK] using H
end TuranConvex
