module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TuranConvex

/-- Exact numerical comparison cutoff when the reference error is
o(|s|), rather than requiring O(s²). It preserves the original
quadratic coefficient and both smallness gates. -/
public theorem comparison_little_o_reference_cutoff
    (Q Cstar Cτ Cε Cτ' Cδ : ℝ)
    (hCstar : 0≤Cstar) (hCτ : 0≤Cτ) (hCε : 0≤Cε)
    (hCτ' : 0≤Cτ') (hCδ : 0≤Cδ)
    (W τ δ η : ℝ→ℝ) (hEta0 : ∀ s,0≤η s)
    (hData : ∃ a>0, ∀ s:ℝ,s≠0→|s|<a →
      0≤τ s ∧ τ s≤Cτ'* |s| ∧ 0≤δ s ∧ δ s≤Cδ* |s|)
    (hEta : ∀ e>0, ∃ a>0, ∀ s:ℝ,s≠0→|s|<a→η s≤e* |s|)
    (hW : ∀ e>0, ∃ a>0, ∀ s:ℝ,s≠0→|s|<a→|W s-s^2*Q|≤e*s^2) :
    ∀ e>0, ∃ a>0, ∀ s:ℝ,s≠0→|s|<a→
      Cτ*τ s≤1/8 ∧ Cε*(η s+τ s*δ s)≤1/8 ∧
      4*W s+Cstar*(η s+τ s*δ s)^2≤(4*Q+e)*s^2 := by
  intro e he
  let err := fun s:ℝ=>η s+τ s*δ s
  obtain ⟨a,ha,hD⟩ := hData
  have hErrMod (z : ℝ) (hz : 0<z) :
      ∃ a' > 0, ∀ s : ℝ, s≠0 → |s|<a' → 0≤err s ∧ err s≤z* |s| := by
    obtain ⟨aη,haη,hη⟩ := hEta (z/2) (by positivity)
    let aProd := (z/2)/(Cτ'*Cδ+1)
    have haProd : 0<aProd := div_pos (by positivity) (by positivity)
    refine ⟨min a (min aη aProd),lt_min ha (lt_min haη haProd),?_⟩
    intro s hs hsmall
    have hsA := hsmall.trans_le (min_le_left _ _)
    have hsMin := hsmall.trans_le (min_le_right a _)
    have hsEta := hsMin.trans_le (min_le_left _ _)
    have hsProd := hsMin.trans_le (min_le_right aη _)
    obtain ⟨hτ,hτB,hδ,hδB⟩ := hD s hs hsA
    have hmul : τ s*δ s ≤ (Cτ'* |s|)*(Cδ* |s|) :=
      mul_le_mul hτB hδB hδ (mul_nonneg hCτ' (abs_nonneg _))
    have hProd : Cτ'*Cδ* |s|≤z/2 := by
      have hbound := ((lt_div_iff₀ (by positivity : 0 < Cτ'*Cδ+1)).mp hsProd).le
      nlinarith only [hbound,abs_nonneg s]
    have hmulB : τ s*δ s≤(z/2)* |s| := by
      calc
        _ ≤ _ := hmul
        _ = (Cτ'*Cδ* |s|)*|s| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hProd (abs_nonneg _)
    refine ⟨add_nonneg (hEta0 s) (mul_nonneg hτ hδ),?_⟩
    calc
      err s ≤ (z/2)*|s|+(z/2)*|s| := add_le_add (hη s hs hsEta) hmulB
      _ = z*|s| := by ring
  let z := min (1:ℝ) (e/(2*(Cstar+1)))
  have hz : 0 < z := lt_min zero_lt_one (div_pos he (by positivity))
  have hz1 : z≤1 := min_le_left _ _
  have hzCost : Cstar*z^2≤e/2 := by
    have hz' : z≤e/(2*(Cstar+1)) := min_le_right _ _
    have hb := (le_div_iff₀ (by positivity : 0<2*(Cstar+1))).mp hz'
    have hsq : z^2≤z := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1)]
    have hmul := mul_le_mul_of_nonneg_left hsq hCstar
    nlinarith only [hb,hmul,hz.le]
  obtain ⟨aErr,haErr,hErr⟩ := hErrMod z hz
  obtain ⟨aCut,haCut,hCut⟩ := hW (e/8) (by positivity)
  let aτ := (1/8)/(Cτ*Cτ'+1)
  let aε := (1/8)/(Cε+1)
  have haτ : 0 < aτ := div_pos (by norm_num) (by positivity)
  have haε : 0 < aε := div_pos (by norm_num) (by positivity)
  refine ⟨min a (min aCut (min aErr (min aτ aε))),lt_min ha
    (lt_min haCut (lt_min haErr (lt_min haτ haε))),?_⟩
  intro s hs hsmall
  have hsa := hsmall.trans_le (min_le_left _ _)
  have hsR := hsmall.trans_le (min_le_right a _)
  have hsCut := hsR.trans_le (min_le_left _ _)
  have hsR' := hsR.trans_le (min_le_right aCut _)
  have hsErr := hsR'.trans_le (min_le_left _ _)
  have hsR'' := hsR'.trans_le (min_le_right aErr _)
  have hsτ := hsR''.trans_le (min_le_left _ _)
  have hsε := hsR''.trans_le (min_le_right aτ _)
  obtain ⟨_hτ,hτB,_hδ,_hδB⟩ := hD s hs hsa
  have hτSmall : Cτ*τ s ≤ (1:ℝ)/8 := by
    have hbound := ((lt_div_iff₀ (by positivity : 0 < Cτ*Cτ'+1)).mp hsτ).le
    have hmul := mul_le_mul_of_nonneg_left hτB hCτ
    nlinarith only [hbound,hmul,abs_nonneg s]
  obtain ⟨hErr0,hErrBound⟩ := hErr s hs hsErr
  have hErrOne : err s≤|s| := hErrBound.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz1 (abs_nonneg s))
  have hεSmall : Cε*err s ≤ (1:ℝ)/8 := by
    have hbound := ((lt_div_iff₀ (by positivity : 0 < Cε+1)).mp hsε).le
    have hmul := mul_le_mul_of_nonneg_left hErrOne hCε
    nlinarith only [hbound,hmul,abs_nonneg s]
  let B := (4*Q+e)*s^2
  let ℰ := 4*W s+Cstar*(err s)^2
  have hWBound := (le_abs_self (W s-s^2*Q)).trans (hCut s hs hsCut)
  have hErrSq : (err s)^2≤z^2*s^2 := by
    have hsq : (err s)^2≤(z*|s|)^2 :=
      pow_le_pow_left₀ hErr0 hErrBound 2
    rw [mul_pow,sq_abs] at hsq
    exact hsq
  have hCost : Cstar*(err s)^2 ≤ (e/2)*s^2 := by
    calc
      _ ≤ Cstar*(z^2*s^2) := mul_le_mul_of_nonneg_left hErrSq hCstar
      _ = (Cstar*z^2)*s^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hzCost (sq_nonneg s)
  have hBound : ℰ≤B := by
    dsimp only [ℰ,B]
    nlinarith only [hWBound,hCost]
  exact ⟨hτSmall,hεSmall,hBound⟩

end TuranConvex
