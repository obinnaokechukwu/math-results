module

public import TuranConvex.CreasedPinnedGeometry
public import TuranConvex.ScalarImplicitGraph
import all TuranConvex.CreasedPinnedGeometry
import all TuranConvex.CreasedSections
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Section 5: actual creased-tip graphs on incident orthants -/

public section

open Filter

open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

abbrev CreaseHorizontalIndex {d : ℕ} (v : Fin d) := {j : Fin d // j ≠ v}

abbrev CreaseHorizontal {d : ℕ} (v : Fin d) := EuclideanSpace ℝ (CreaseHorizontalIndex v)

abbrev CreaseSignPattern {d : ℕ} (v : Fin d) := CreaseHorizontalIndex v → Bool

/-- The signed orthant variable is nonnegative on either side. -/
def creaseOrthantSign (σ : Bool) : ℝ := if σ then 1 else -1

/-- The scalar crease derivative, without κ, on the indicated side.
The middle and last section indices stand for offsets +a and −a. -/
def creaseIncidentSlope {d : ℕ} (h : Fin d) (i : Fin 3) (j : Fin d) (σ : Bool) : ℝ :=
  if j = h ∧ i = 1 then (if σ then 2 else 1)
  else if j = h ∧ i = 2 then (if σ then -1 else -2)
  else creaseOrthantSign σ

/-- Actual affine chart in the original orthonormal frame; t is relative
vertical height, and unsigned horizontal magnitudes are u. -/
noncomputable def creaseTipChart {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v : Fin d) (p : Ambient d) (σ : CreaseSignPattern v)
    (u : CreaseHorizontal v) (t : ℝ) : Ambient d :=
  p + (∑ j : CreaseHorizontalIndex v, (creaseOrthantSign (σ j) * u j) • b j.1) +
    t • b v

/-- The literal smooth extension of the level minus one on this incident
upper orthant. No differentiability of the ambient creased level is implied. -/
noncomputable def creaseUpperTipBranch {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d)
    (κ a : ℝ) (zUpper : Fin 3 → ℝ) (i : Fin 3) (σ : CreaseSignPattern v)
    (q : CreaseHorizontal v × ℝ) : ℝ :=
  Φ (creaseTipChart b v (creaseSectionPoint b v h a i (zUpper i)) σ q.1 q.2) +
    κ * (|creaseTipOffset a i| + ∑ j : CreaseHorizontalIndex v,
      creaseIncidentSlope h i j.1 (σ j) * creaseOrthantSign (σ j) * q.1 j) - 1

/-- Raw Cartesian one-sided boundary slope, before multiplying by
the sign from the unsigned orthant parametrization. -/
noncomputable def creaseUpperTipGraphSlope {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d)
    (κ a : ℝ) (zUpper : Fin 3 → ℝ) (i : Fin 3) (j : CreaseHorizontalIndex v)
    (σ : Bool) : ℝ :=
  let p := creaseSectionPoint b v h a i (zUpper i);
  (-((fderiv ℝ Φ p) (b j.1) + κ * creaseIncidentSlope h i j.1 σ)) /
    (fderiv ℝ Φ p) (b v)

private theorem creaseB3_coord_basis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (i j : Fin d) :
    creaseCoordinate b i (b j) = if i = j then 1 else 0 := by
  unfold creaseCoordinate
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
    norm_num
  · rw [ite_eq_right h, b.orthonormal.inner_eq_zero h]

private theorem creaseB3_coord_horizontal {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (p : Ambient d)
    (σ : CreaseSignPattern v) (u : CreaseHorizontal v) (t : ℝ)
    (j : CreaseHorizontalIndex v) :
    creaseCoordinate b j.1 (creaseTipChart b v p σ u t) =
      creaseCoordinate b j.1 p + creaseOrthantSign (σ j) * u j := by
  classical
  simp only [creaseTipChart, creaseCoordinate, inner_add_right, inner_sum, real_inner_smul_right]
  rw [b.orthonormal.inner_eq_zero j.2, mul_zero, add_zero]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
    ring
  · intro k _ hkj
    have h : j.1 ≠ k.1 := fun h ↦ hkj (Subtype.ext h.symm)
    rw [b.orthonormal.inner_eq_zero h, mul_zero]
  · simp

private theorem creaseB3_coord_tip {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) {v h : Fin d}
    (a : ℝ) (i : Fin 3) (z : ℝ) (j : CreaseHorizontalIndex v) :
    creaseCoordinate b j.1 (creaseSectionPoint b v h a i z) =
      if j.1 = h then creaseTipOffset a i else 0 := by
  simp only [creaseSectionPoint, creaseCoordinate, inner_add_right, real_inner_smul_right]
  rw [b.orthonormal.inner_eq_zero j.2, mul_zero, add_zero]
  change creaseTipOffset a i * creaseCoordinate b j.1 (b h) = _
  rw [creaseB3_coord_basis]
  split <;> simp_all

private theorem creaseB3_offset_abs_le (a : ℝ) (ha : 0 < a) (i : Fin 3) :
    |creaseTipOffset a i| ≤ a := by
  fin_cases i <;> simp [creaseTipOffset, abs_of_nonneg ha.le, ha.le]

private theorem creaseB3_scalar_incident {d : ℕ} (h j : Fin d)
    (a : ℝ) (ha : 0 < a) (i : Fin 3) (σ : Bool) (u : ℝ) (hu : 0 ≤ u) (hUa : u < a / 2) :
    creaseOneCoordinate (decide (j = h)) a
        ((if j = h then creaseTipOffset a i else 0) + creaseOrthantSign σ * u) =
      (if j = h then |creaseTipOffset a i| else 0) +
        creaseIncidentSlope h i j σ * creaseOrthantSign σ * u := by
  have hsmall : u ≤ a := by linarith
  by_cases hj : j = h
  · subst j
    fin_cases i
    · cases σ
      · suffices H : |0 + (-1) * u| + max (|0 + (-1) * u| - a) 0 =
          |(0 : ℝ)| + (-1) * (-1) * u by
          simpa [creaseOneCoordinate, creaseTipOffset, creaseIncidentSlope, creaseOrthantSign] using H
        simp [abs_of_nonneg hu, max_eq_right (sub_nonpos.mpr hsmall)]
      · suffices H : |0 + 1 * u| + max (|0 + 1 * u| - a) 0 =
          |(0 : ℝ)| + 1 * 1 * u by
          simpa [creaseOneCoordinate, creaseTipOffset, creaseIncidentSlope, creaseOrthantSign] using H
        simp [abs_of_nonneg hu, max_eq_right (sub_nonpos.mpr hsmall)]
    · cases σ
      · suffices H : |a + (-1) * u| + max (|a + (-1) * u| - a) 0 = |a| + 1 * (-1) * u by
          simpa [creaseOneCoordinate, creaseTipOffset, creaseIncidentSlope, creaseOrthantSign] using H
        rw [abs_of_nonneg ha.le, abs_of_nonneg (by linarith : 0 ≤ a + (-1) * u),
          max_eq_right (by linarith : a + (-1) * u - a ≤ 0)]
        ring
      · suffices H : |a + 1 * u| + max (|a + 1 * u| - a) 0 = |a| + 2 * 1 * u by
          simpa [creaseOneCoordinate, creaseTipOffset, creaseIncidentSlope, creaseOrthantSign] using H
        rw [abs_of_nonneg ha.le, abs_of_nonneg (by linarith : 0 ≤ a + 1 * u),
          max_eq_left (by linarith : 0 ≤ a + 1 * u - a)]
        ring
    · cases σ
      · suffices H : |-a + (-1) * u| + max (|-a + (-1) * u| - a) 0 =
          |-a| + (-2) * (-1) * u by
          simpa [creaseOneCoordinate, creaseTipOffset, creaseIncidentSlope, creaseOrthantSign] using H
        rw [abs_neg, abs_of_nonneg ha.le,
          abs_of_nonpos (by linarith : -a + (-1) * u ≤ 0),
          max_eq_left (by linarith : 0 ≤ -(-a + (-1) * u) - a)]
        ring
      · suffices H : |-a + 1 * u| + max (|-a + 1 * u| - a) 0 =
          |-a| + (-1) * 1 * u by
          simpa [creaseOneCoordinate, creaseTipOffset, creaseIncidentSlope, creaseOrthantSign] using H
        rw [abs_neg, abs_of_nonneg ha.le,
          abs_of_nonpos (by linarith : -a + 1 * u ≤ 0),
          max_eq_right (by linarith : -(-a + 1 * u) - a ≤ 0)]
        ring
  · cases σ <;> simp [creaseOneCoordinate, creaseIncidentSlope, creaseOrthantSign, hj,
      abs_of_nonneg hu]

private theorem creaseB3_level_horizontal_sum {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) {v h : Fin d} (hv : h ≠ v)
    (κ a : ℝ) (w : Ambient d) :
    creaseLevel Φ b v h κ a w = Φ w + κ * (∑ j : CreaseHorizontalIndex v,
      creaseOneCoordinate (decide (j.1 = h)) a (creaseCoordinate b j.1 w)) := by
  classical
  have hsum : (∑ j ∈ Finset.univ.erase v, if decide (j = h) then
      max (|creaseCoordinate b j w|-a) 0 else 0) = max (|creaseCoordinate b h w|-a) 0 := by
    rw [Finset.sum_eq_single h]
    · simp
    · intro j hj hjh
      simp [hjh]
    · intro hh
      exact (hh (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ h⟩)).elim
  rw [← Finset.sum_subtype (Finset.univ.erase v) (by simp) fun j ↦
    creaseOneCoordinate (decide (j = h)) a (creaseCoordinate b j w)]
  unfold creaseLevel creaseOneCoordinate
  rw [Finset.sum_add_distrib,hsum]

/-- Exact level identity on the actual half-orthant, including its walls.
The vertical height is unrestricted because the crease is horizontal. -/
theorem creaseUpperTipBranch_eq_level {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (hvh : h ≠ v) (ha : 0 < a)
    (zUpper : Fin 3 → ℝ) (i : Fin 3) (σ : CreaseSignPattern v)
    (u : CreaseHorizontal v) (t : ℝ)
    (hu : ∀ j, 0 ≤ u j ∧ u j < a / 2) :
    creaseUpperTipBranch Φ b v h κ a zUpper i σ (u,t) =
      creaseLevel Φ b v h κ a
        (creaseTipChart b v (creaseSectionPoint b v h a i (zUpper i)) σ u t) - 1 := by
  classical
  let p := creaseSectionPoint b v h a i (zUpper i)
  let w := creaseTipChart b v p σ u t
  have heach (j : CreaseHorizontalIndex v) :
      creaseOneCoordinate (decide (j.1 = h)) a (creaseCoordinate b j.1 w) =
        (if j.1 = h then |creaseTipOffset a i| else 0) +
          creaseIncidentSlope h i j.1 (σ j) * creaseOrthantSign (σ j) * u j := by
    dsimp only [w,p]
    rw [creaseB3_coord_horizontal, creaseB3_coord_tip]
    exact creaseB3_scalar_incident h j.1 a ha i (σ j) (u j) (hu j).1 (hu j).2
  have hbase : (∑ j : CreaseHorizontalIndex v, if j.1 = h then |creaseTipOffset a i| else 0) =
      |creaseTipOffset a i| := by
    let j₀ : CreaseHorizontalIndex v := ⟨h,hvh⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj
      exact ite_eq_right fun e ↦ hj (Subtype.ext e)
    · simp
  have hsum : (∑ j : CreaseHorizontalIndex v,
      creaseOneCoordinate (decide (j.1 = h)) a (creaseCoordinate b j.1 w)) =
      |creaseTipOffset a i| + (∑ j : CreaseHorizontalIndex v,
        creaseIncidentSlope h i j.1 (σ j) * creaseOrthantSign (σ j) * u j) := by
    rw [show (∑ j : CreaseHorizontalIndex v,
        creaseOneCoordinate (decide (j.1 = h)) a (creaseCoordinate b j.1 w)) =
        ∑ j : CreaseHorizontalIndex v, ((if j.1 = h then |creaseTipOffset a i| else 0) +
          creaseIncidentSlope h i j.1 (σ j) * creaseOrthantSign (σ j) * u j) from
      Finset.sum_congr rfl (fun j _ ↦ heach j)]
    rw [Finset.sum_add_distrib,hbase]
  unfold creaseUpperTipBranch
  change Φ w + _ - 1 = creaseLevel Φ b v h κ a w - 1
  rw [creaseB3_level_horizontal_sum Φ b hvh κ a w, hsum]

private noncomputable def creaseB3_proj {d : ℕ} {v : Fin d}
    (j : CreaseHorizontalIndex v) : (CreaseHorizontal v × ℝ) →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ (CreaseHorizontal v) ℝ)

private noncomputable def creaseB3_chartCLM {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (σ : CreaseSignPattern v) :
    (CreaseHorizontal v × ℝ) →L[ℝ] Ambient d :=
  (∑ j : CreaseHorizontalIndex v,
    (creaseB3_proj j).smulRight (creaseOrthantSign (σ j) • b j.1)) +
    (ContinuousLinearMap.snd ℝ (CreaseHorizontal v) ℝ).smulRight (b v)

private theorem creaseB3_chart_formula {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (σ : CreaseSignPattern v)
    (p : Ambient d) (q : CreaseHorizontal v × ℝ) :
    creaseTipChart b v p σ q.1 q.2 = p + creaseB3_chartCLM b v σ q := by
  simp [creaseTipChart, creaseB3_chartCLM, creaseB3_proj, sum_apply,
    smul_smul, mul_comm, add_assoc]

private theorem creaseB3_chartCLM_vertical {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (σ : CreaseSignPattern v) :
    creaseB3_chartCLM b v σ (0,1) = b v := by
  simp [creaseB3_chartCLM, creaseB3_proj, sum_apply]

private theorem creaseB3_chartCLM_horizontal {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (σ : CreaseSignPattern v)
    (j : CreaseHorizontalIndex v) :
    creaseB3_chartCLM b v σ (EuclideanSpace.single j (1 : ℝ),0) =
      creaseOrthantSign (σ j) • b j.1 := by
  classical
  trans ∑ k : CreaseHorizontalIndex v,
    (EuclideanSpace.single j (1 : ℝ) k) • (creaseOrthantSign (σ k) • b k.1)
  · simp [creaseB3_chartCLM, creaseB3_proj]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp

private noncomputable def creaseB3_scalarCLM {d : ℕ} (v h : Fin d)
    (i : Fin 3) (σ : CreaseSignPattern v) : (CreaseHorizontal v × ℝ) →L[ℝ] ℝ :=
  ∑ j : CreaseHorizontalIndex v, (creaseIncidentSlope h i j.1 (σ j) *
    creaseOrthantSign (σ j)) • creaseB3_proj j

private theorem creaseB3_scalarCLM_apply {d : ℕ} (v h : Fin d)
    (i : Fin 3) (σ : CreaseSignPattern v) (q : CreaseHorizontal v × ℝ) :
    creaseB3_scalarCLM v h i σ q = ∑ j : CreaseHorizontalIndex v,
      creaseIncidentSlope h i j.1 (σ j) * creaseOrthantSign (σ j) * q.1 j := by
  simp [creaseB3_scalarCLM, creaseB3_proj, sum_apply, smul_eq_mul]

private theorem creaseB3_scalarCLM_vertical {d : ℕ} (v h : Fin d)
    (i : Fin 3) (σ : CreaseSignPattern v) :
    creaseB3_scalarCLM v h i σ (0,1) = 0 := by
  simp [creaseB3_scalarCLM_apply]

private theorem creaseB3_scalarCLM_horizontal {d : ℕ} (v h : Fin d)
    (i : Fin 3) (σ : CreaseSignPattern v) (j : CreaseHorizontalIndex v) :
    creaseB3_scalarCLM v h i σ (EuclideanSpace.single j (1 : ℝ),0) =
      creaseIncidentSlope h i j.1 (σ j) * creaseOrthantSign (σ j) := by
  classical
  rw [creaseB3_scalarCLM_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- Exact derivatives of the smooth branch extension at the true upper tip. -/
theorem creaseUpperTipBranch_jet {d : ℕ} (Φ : Ambient d → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper)
    (i : Fin 3) (σ : CreaseSignPattern v) :
    let p := creaseSectionPoint b v h a i (zUpper i)
    let F := creaseUpperTipBranch Φ b v h κ a zUpper i σ
    ContDiff ℝ ∞ F ∧ F (0,0) = 0 ∧
      (fderiv ℝ F (0,0)) (0,1) = (fderiv ℝ Φ p) (b v) ∧
      0 < (fderiv ℝ F (0,0)) (0,1) ∧
      ∀ j : CreaseHorizontalIndex v,
        (fderiv ℝ F (0,0)) (EuclideanSpace.single j (1 : ℝ),0) =
          creaseOrthantSign (σ j) *
            ((fderiv ℝ Φ p) (b j.1) + κ * creaseIncidentSlope h i j.1 (σ j)) := by
  classical
  let p := creaseSectionPoint b v h a i (zUpper i)
  let F := creaseUpperTipBranch Φ b v h κ a zUpper i σ
  let L := creaseB3_chartCLM b v σ
  let M := creaseB3_scalarCLM v h i σ
  have eqF : F = fun q ↦ Φ (p + L q) + κ * (|creaseTipOffset a i| + M q) - 1 := by
    funext q
    dsimp only [F,L,M]
    rw [creaseUpperTipBranch, creaseB3_chart_formula, creaseB3_scalarCLM_apply]
  have hval : F (0,0) = 0 := by
    change creaseUpperTipBranch Φ b v h κ a zUpper i σ (0,0) = 0
    have hhu : ∀ j : CreaseHorizontalIndex v, 0 ≤ (0 : CreaseHorizontal v) j ∧
        (0 : CreaseHorizontal v) j < a / 2 := by
      intro j
      simp [half_pos hs.offset_pos]
    rw [creaseUpperTipBranch_eq_level Φ b v h κ a hs.horizontal_ne hs.offset_pos
      zUpper i σ 0 0 hhu]
    change creaseLevel Φ b v h κ a (creaseTipChart b v p σ 0 0) - 1 = 0
    have hz : creaseLevel Φ b v h κ a p = 1 := (hs.section_level i (zUpper i)).2 (Or.inr rfl)
    rw [show creaseTipChart b v p σ 0 0 = p by simp [creaseTipChart], hz, sub_self]
  have hF : ContDiff ℝ ∞ F := by
    rw [eqF]
    have hpL : ContDiff ℝ ∞ (fun q ↦ p + L q) := contDiff_const.add L.contDiff
    have hcM : ContDiff ℝ ∞ (fun q ↦ |creaseTipOffset a i| + M q) := contDiff_const.add M.contDiff
    exact ((hΦ.comp hpL).add (contDiff_const.mul hcM)).sub contDiff_const
  have hDL : HasFDerivAt (fun q ↦ p + L q) L (0,0) := L.hasFDerivAt.const_add p
  have hΦp : HasFDerivAt Φ (fderiv ℝ Φ p) (p + L (0,0)) := by
    rw [show ((0,0) : CreaseHorizontal v × ℝ) = 0 from rfl, map_zero, add_zero]
    exact (hΦ.differentiable (by simp) p).hasFDerivAt
  have hDM : HasFDerivAt (fun q ↦ |creaseTipOffset a i| + M q) M (0,0) :=
    M.hasFDerivAt.const_add _
  have hDerivative : HasFDerivAt F ((fderiv ℝ Φ p).comp L + κ • M) (0,0) := by
    rw [eqF]
    exact (((hΦp.comp (0,0) hDL).add (hDM.const_smul κ))).sub_const 1
  have hVert : (fderiv ℝ F (0,0)) (0,1) = (fderiv ℝ Φ p) (b v) := by
    rw [hDerivative.fderiv]
    simp [L,M,creaseB3_chartCLM_vertical,creaseB3_scalarCLM_vertical]
  refine ⟨hF,hval,hVert,by rw [hVert]; exact hs.upper_vertical i,?_⟩
  intro j
  rw [hDerivative.fderiv]
  simp [L,M,creaseB3_chartCLM_horizontal,creaseB3_scalarCLM_horizontal,smul_eq_mul]
  ring

/-- Both raw Cartesian slopes are nonzero and different. At the shoulders
they need not have opposite signs. -/
theorem creaseUpperTipGraphSlope_ne {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper)
    (i : Fin 3) (j : CreaseHorizontalIndex v) :
    let s := creaseUpperTipGraphSlope Φ b v h κ a zUpper i j
    s false ≠ 0 ∧ s true ≠ 0 ∧ s false ≠ s true := by
  dsimp only
  let p := creaseSectionPoint b v h a i (zUpper i)
  let e := (fderiv ℝ Φ p) (b j.1)
  let q := (fderiv ℝ Φ p) (b v)
  have he : |e| < κ / 2 := (hs.horizontal_small i j.1 j.2).2
  have hq : 0 < q := hs.upper_vertical i
  have hk := hs.strength_pos
  have ⟨heL,heU⟩ := abs_lt.mp he
  change -(e + κ * creaseIncidentSlope h i j.1 false) / q ≠ 0 ∧
    -(e + κ * creaseIncidentSlope h i j.1 true) / q ≠ 0 ∧
    -(e + κ * creaseIncidentSlope h i j.1 false) / q ≠
      -(e + κ * creaseIncidentSlope h i j.1 true) / q
  have hn : ∀ c : ℝ, c = -2 ∨ c = -1 ∨ c = 1 ∨ c = 2 → -(e + κ*c) ≠ 0 := by
    rintro c (rfl | rfl | rfl | rfl) hc <;> linarith
  let l := creaseIncidentSlope h i j.1 false
  let r := creaseIncidentSlope h i j.1 true
  have hpair : (l = 1 ∧ r = 2) ∨ (l = -2 ∧ r = -1) ∨ (l = -1 ∧ r = 1) := by
    by_cases h1 : j.1 = h ∧ i = 1
    · left
      dsimp only [l,r,creaseIncidentSlope]
      rw [ite_eq_left h1,ite_eq_left h1]
      exact ⟨rfl,rfl⟩
    · by_cases h2 : j.1 = h ∧ i = 2
      · right; left
        dsimp only [l,r,creaseIncidentSlope]
        rw [ite_eq_right h1,ite_eq_right h1,ite_eq_left h2,ite_eq_left h2]
        exact ⟨rfl,rfl⟩
      · right; right
        dsimp only [l,r,creaseIncidentSlope]
        rw [ite_eq_right h1,ite_eq_right h1,ite_eq_right h2,ite_eq_right h2]
        exact ⟨rfl,rfl⟩
  have hl : -(e + κ*l) ≠ 0 := hn l (by rcases hpair with h | h | h <;> simp [h.1])
  have hr : -(e + κ*r) ≠ 0 := hn r (by rcases hpair with h | h | h <;> simp [h.2])
  refine ⟨div_ne_zero hl hq.ne',div_ne_zero hr hq.ne',?_⟩
  intro hh
  have heq : -(e + κ*l) = -(e + κ*r) := (div_left_inj₀ hq.ne').mp hh
  rcases hpair with h | h | h <;> rw [h.1,h.2] at heq <;> linarith

/-- The upper graphs share a single neighborhood across all three tips and
all incident sign choices. Smoothness belongs to each open extension,
while physical sublevel and wall agreement are asserted on the half-orthants. -/
structure CreasedUpperTipGraphs {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zUpper : Fin 3 → ℝ) (r δ : ℝ)
    (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ) : Prop where
  baseRadius_pos : 0 < r
  baseRadius_lt : r < a / 2
  heightRadius_pos : 0 < δ
  graph_zero : ∀ i σ, g i σ 0 = 0
  graph_height : ∀ i σ u, u ∈ Metric.ball (0 : CreaseHorizontal v) r →
    g i σ u ∈ Set.Ioo (-δ) δ
  smooth : ∀ i σ, ContDiffOn ℝ ∞ (g i σ) (Metric.ball (0 : CreaseHorizontal v) r)
  branch_vertical : ∀ i σ u t, u ∈ Metric.ball (0 : CreaseHorizontal v) r →
    t ∈ Set.Ioo (-δ) δ →
    0 < (fderiv ℝ (creaseUpperTipBranch Φ b v h κ a zUpper i σ) (u,t)) (0,1)
  branch_graph : ∀ i σ u t, u ∈ Metric.ball (0 : CreaseHorizontal v) r →
    t ∈ Set.Ioo (-δ) δ →
    (creaseUpperTipBranch Φ b v h κ a zUpper i σ (u,t) = 0 ↔ t = g i σ u)
  physical_sublevel : ∀ i σ u t, u ∈ Metric.ball (0 : CreaseHorizontal v) r →
    (∀ j, 0 ≤ u j) → t ∈ Set.Ioo (-δ) δ →
    (creaseTipChart b v (creaseSectionPoint b v h a i (zUpper i)) σ u t ∈
      (K.1 : Set (Ambient d)) ↔ t ≤ g i σ u)
  wall_eq : ∀ i σ τ u w, u ∈ Metric.ball (0 : CreaseHorizontal v) r →
    w ∈ Metric.ball (0 : CreaseHorizontal v) r →
    (∀ j, 0 ≤ u j) → (∀ j, 0 ≤ w j) →
    (∀ j, creaseOrthantSign (σ j) * u j = creaseOrthantSign (τ j) * w j) →
    g i σ u = g i τ w
  signed_jet : ∀ i σ j,
    (fderiv ℝ (g i σ) 0) (EuclideanSpace.single j (1 : ℝ)) =
      creaseOrthantSign (σ j) * creaseUpperTipGraphSlope Φ b v h κ a zUpper i j (σ j)

private theorem creaseB3_branch_local_graph {d : ℕ} (Φ : Ambient d → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper)
    (i : Fin 3) (σ : CreaseSignPattern v) :
    let F := creaseUpperTipBranch Φ b v h κ a zUpper i σ
    ∃ (B : Set (CreaseHorizontal v)) (lo hi : ℝ) (g : CreaseHorizontal v → ℝ),
      IsOpen B ∧ (0 : CreaseHorizontal v) ∈ B ∧ (0 : ℝ) ∈ Set.Ioo lo hi ∧ g 0 = 0 ∧
      (∀ u ∈ B, g u ∈ Set.Ioo lo hi) ∧ ContDiffOn ℝ ∞ g B ∧
      (∀ u ∈ B, ∀ t ∈ Set.Ioo lo hi, F (u,t) = 0 ↔ t = g u) ∧
      (∀ u ∈ B, ∀ t ∈ Set.Ioo lo hi, 0 < (fderiv ℝ F (u,t)) (0,1)) ∧
      ∀ j : CreaseHorizontalIndex v,
        (fderiv ℝ g 0) (EuclideanSpace.single j (1 : ℝ)) =
          creaseOrthantSign (σ j) * creaseUpperTipGraphSlope Φ b v h κ a zUpper i j (σ j) := by
  let F := creaseUpperTipBranch Φ b v h κ a zUpper i σ
  obtain ⟨hSmooth,hZ,hV,hVp,hH⟩ := creaseUpperTipBranch_jet Φ hΦ b v h κ a K zLower zUpper hs i σ
  obtain ⟨B,l,r,g,hOpen,h0,hInterval,_,hg0,hgIn,hgSmooth,hEq,hBoth,hDif⟩ :=
    exists_scalar_implicit_graph (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      F Set.univ isOpen_univ 0 0 (Set.mem_univ _) hSmooth.contDiffOn hVp.ne'
  refine ⟨B,l,r,g,hOpen,h0,hInterval,hg0,hgIn,hgSmooth,?_,?_,?_⟩
  · intro u hu t ht
    simpa only [F, hZ] using hEq u hu t ht
  · intro u hu t ht
    exact pos_of_mul_pos_right (hBoth (u,t) ⟨hu,ht⟩) hVp.le
  · intro j
    have hAt := hDif 0 h0
    dsimp only at hAt
    rw [hg0] at hAt
    rw [hAt.fderiv]
    change -( (fderiv ℝ F (0,0)) (0,1))⁻¹ *
      (fderiv ℝ F (0,0)) (EuclideanSpace.single j (1 : ℝ),0) = _
    rw [hV,hH]
    unfold creaseUpperTipGraphSlope
    simp only [div_eq_mul_inv]
    ring

private theorem creaseB3_strictMono_vertical {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Y × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (u : Y) (l r : ℝ)
    (hVel : ∀ t ∈ Set.Ioo l r, 0 < (fderiv ℝ F (u,t)) (0,1)) :
    StrictMonoOn (fun t ↦ F (u,t)) (Set.Ioo l r) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo l r)
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  · intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    let R := ContinuousLinearMap.inr ℝ Y ℝ
    have hL : HasFDerivAt (fun t : ℝ ↦ (u,t)) R t := by
      simpa [R] using R.hasFDerivAt.const_add (u, (0 : ℝ))
    have hF' := (hF.differentiable (by simp) (u,t)).hasFDerivAt
    have hD : HasDerivAt (fun s : ℝ ↦ F (u,s)) ((fderiv ℝ F (u,t)) (0,1)) t := by
      simpa [R,Function.comp_def] using ((hF'.comp t hL).hasDerivAt)
    rw [hD.deriv]
    exact hVel t ht

/-- Apply the genuine scalar IFT to the true branch functions, shrink finitely
many neighborhoods, and identify the realized sublevel and common faces. -/
theorem exists_creased_upper_tip_graphs {d : ℕ} (Φ : Ambient d → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper) :
    ∃ (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ),
      CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g := by
  classical
  let Y := CreaseHorizontal v
  let F := creaseUpperTipBranch Φ b v h κ a zUpper
  have hLocal (i : Fin 3) (σ : CreaseSignPattern v) :=
    creaseB3_branch_local_graph Φ hΦ b v h κ a K zLower zUpper hs i σ
  choose B lo hi g hBopen hB0 hI0 hg0 hgIn hgSmooth hGE hGV hGD using hLocal
  have hCommonVertical : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i σ, t ∈ Set.Ioo (lo i σ) (hi i σ) := by
    exact Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun σ ↦
      isOpen_Ioo.mem_nhds (hI0 i σ)
  obtain ⟨δ,hδ,hδAll⟩ := Metric.mem_nhds_iff.mp hCommonVertical
  have δInterval {t : ℝ} (ht : t ∈ Set.Ioo (-δ) δ) (i : Fin 3) (σ : CreaseSignPattern v) :
      t ∈ Set.Ioo (lo i σ) (hi i σ) := by
    have hb : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    exact hδAll hb i σ
  have hEveryBase (i : Fin 3) (σ : CreaseSignPattern v) :
      ∀ᶠ u : Y in 𝓝 (0 : Y), u ∈ B i σ ∧ g i σ u ∈ Set.Ioo (-δ) δ := by
    have hb := (hBopen i σ).mem_nhds (hB0 i σ)
    have hC : ContinuousAt (g i σ) 0 :=
      ((hgSmooth i σ).continuousOn 0 (hB0 i σ)).continuousAt hb
    have hh : Set.Ioo (-δ) δ ∈ 𝓝 (g i σ 0) := by
      rw [hg0 i σ]
      exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ,hδ⟩
    exact Filter.Eventually.and hb (hC.eventually_mem hh)
  have hCommonBase : ∀ᶠ u : Y in 𝓝 (0 : Y), ∀ i σ,
      u ∈ B i σ ∧ g i σ u ∈ Set.Ioo (-δ) δ :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun σ ↦ hEveryBase i σ
  obtain ⟨r₀,hr₀,hrAll⟩ := Metric.mem_nhds_iff.mp hCommonBase
  let r := min r₀ (a / 4)
  have hr : 0 < r := lt_min hr₀ (by linarith [hs.offset_pos])
  have hrA : r < a / 2 := (min_le_right r₀ (a/4)).trans_lt (by linarith [hs.offset_pos])
  have hBase {u : Y} (hu : u ∈ Metric.ball (0 : Y) r) (i : Fin 3) (σ : CreaseSignPattern v) :
      u ∈ B i σ ∧ g i σ u ∈ Set.Ioo (-δ) δ :=
    hrAll (Metric.ball_subset_ball (min_le_left r₀ (a/4)) hu) i σ
  have coords {u : Y} (hu : u ∈ Metric.ball (0 : Y) r) (hU : ∀ j, 0 ≤ u j) :
      ∀ j, 0 ≤ u j ∧ u j < a / 2 := by
    intro j
    refine ⟨hU j, ?_⟩
    have hN : ‖u‖ < r := by simpa [Metric.mem_ball,dist_zero_right] using hu
    have hc : ‖u j‖ ≤ ‖u‖ := PiLp.norm_apply_le u j
    rw [Real.norm_eq_abs,abs_of_nonneg (hU j)] at hc
    exact hc.trans_lt (hN.trans hrA)
  have branchEq (i : Fin 3) (σ : CreaseSignPattern v) (u : Y) (t : ℝ)
      (hu : u ∈ Metric.ball (0 : Y) r) (hU : ∀ j, 0 ≤ u j) :
      F i σ (u,t) = creaseLevel Φ b v h κ a
         (creaseTipChart b v (creaseSectionPoint b v h a i (zUpper i)) σ u t) - 1 :=
    creaseUpperTipBranch_eq_level Φ b v h κ a hs.horizontal_ne hs.offset_pos
      zUpper i σ u t (coords hu hU)
  have roots (i : Fin 3) (σ : CreaseSignPattern v) (u : Y) (t : ℝ)
      (hu : u ∈ Metric.ball (0 : Y) r) (ht : t ∈ Set.Ioo (-δ) δ) :
      F i σ (u,t) = 0 ↔ t = g i σ u := hGE i σ u (hBase hu i σ).1 t (δInterval ht i σ)
  have vel (i : Fin 3) (σ : CreaseSignPattern v) (u : Y) (t : ℝ)
      (hu : u ∈ Metric.ball (0 : Y) r) (ht : t ∈ Set.Ioo (-δ) δ) :
      0 < (fderiv ℝ (F i σ) (u,t)) (0,1) := hGV i σ u (hBase hu i σ).1 t (δInterval ht i σ)
  refine ⟨r,δ,g,⟨hr,hrA,hδ,hg0,?_,?_,vel,roots,?_,?_,hGD⟩⟩
  · exact fun i σ u hu ↦ (hBase hu i σ).2
  · exact fun i σ ↦ (hgSmooth i σ).mono fun u hu ↦ (hBase hu i σ).1
  · intro i σ u t hu hU ht
    let f := F i σ
    have hSmooth : ContDiff ℝ ∞ f :=
      (creaseUpperTipBranch_jet Φ hΦ b v h κ a K zLower zUpper hs i σ).1
    have hMono := creaseB3_strictMono_vertical f hSmooth u (-δ) δ
      (fun t ht ↦ vel i σ u t hu ht)
    have hgM := (hBase hu i σ).2
    have hgZ := (roots i σ u (g i σ u) hu hgM).2 rfl
    have hFle : F i σ (u,t) ≤ 0 ↔ t ≤ g i σ u := by
      have hone := hMono.le_iff_le ht hgM
      change F i σ (u,t) ≤ F i σ (u,g i σ u) ↔ t ≤ g i σ u at hone
      rwa [hgZ] at hone
    rw [hs.carrier_eq,Set.mem_ofPred_eq,← hFle,branchEq i σ u t hu hU]
    constructor <;> intro hv <;> linarith
  · intro i σ τ u w hu hw hU hW hSame
    let t := g i σ u
    have hAt : t ∈ Set.Ioo (-δ) δ := (hBase hu i σ).2
    have hZero : F i σ (u,t) = 0 := (roots i σ u t hu hAt).2 rfl
    have hPoint : creaseTipChart b v (creaseSectionPoint b v h a i (zUpper i)) σ u t =
        creaseTipChart b v (creaseSectionPoint b v h a i (zUpper i)) τ w t := by
      unfold creaseTipChart
      simp only [hSame]
    have hOther : F i τ (w,t) = 0 := by
      rw [branchEq i τ w t hw hW, ← hPoint, ← branchEq i σ u t hu hU]
      exact hZero
    exact (roots i τ w t hw hAt).1 hOther

/-- The lower chart is the literal antipodal reflection with all signs
reversed and relative height negated. Its physical body side is the epigraph. -/
theorem creased_lower_tip_graph_reflection {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper)
    (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (hg : CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g)
    (i : Fin 3) (σ : CreaseSignPattern v) :
    let j := creaseOppositeSection i
    let τ : CreaseSignPattern v := fun k ↦ !(σ k)
    let pLower := creaseSectionPoint b v h a i (zLower i)
    let pUpper := creaseSectionPoint b v h a j (zUpper j)
    let gLower := fun u ↦ -g j τ u
    (∀ u t, creaseTipChart b v pLower σ u t = -creaseTipChart b v pUpper τ u (-t)) ∧
      ContDiffOn ℝ ∞ gLower (Metric.ball (0 : CreaseHorizontal v) r) ∧
      gLower 0 = 0 ∧
      ∀ u t, u ∈ Metric.ball (0 : CreaseHorizontal v) r →
        (∀ k, 0 ≤ u k) → t ∈ Set.Ioo (-δ) δ →
        (creaseTipChart b v pLower σ u t ∈ (K.1 : Set (Ambient d)) ↔ gLower u ≤ t) := by
  dsimp only
  let j := creaseOppositeSection i
  let τ : CreaseSignPattern v := fun k ↦ !(σ k)
  let pLower := creaseSectionPoint b v h a i (zLower i)
  let pUpper := creaseSectionPoint b v h a j (zUpper j)
  let gLower := fun u ↦ -g j τ u
  have hO : creaseTipOffset a i = -(creaseTipOffset a j) := by
    fin_cases i <;> simp [j,creaseTipOffset,creaseOppositeSection]
  have hP : pLower = -pUpper := by
    unfold pLower pUpper creaseSectionPoint
    rw [hO,hs.reflected_height i]
    simp [j,neg_smul,add_comm]
  have hSign (k : CreaseHorizontalIndex v) :
      creaseOrthantSign (τ k) = -creaseOrthantSign (σ k) := by
    cases hσ : σ k <;> norm_num [τ,hσ,creaseOrthantSign]
  have hChart (u : CreaseHorizontal v) (t : ℝ) :
      creaseTipChart b v pLower σ u t = -creaseTipChart b v pUpper τ u (-t) := by
    unfold creaseTipChart
    rw [hP]
    simp only [hSign,neg_mul,neg_smul,Finset.sum_neg_distrib,neg_add,neg_neg]
  have hSmooth : ContDiffOn ℝ ∞ gLower (Metric.ball (0 : CreaseHorizontal v) r) :=
    (hg.smooth j τ).neg
  have hgZ : gLower 0 = 0 := by simp [gLower,hg.graph_zero]
  refine ⟨hChart,hSmooth,hgZ,?_⟩
  intro u t hu hU ht
  have htneg : -t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have href (x : Ambient d) : (-x) ∈ (K.1 : Set (Ambient d)) ↔ x ∈ (K.1 : Set (Ambient d)) := by
    constructor
    · intro hx
      change x ∈ K.1
      have hnx : -(-x) ∈ K.1 := K.2.1 (-x) hx
      rwa [neg_neg] at hnx
    · intro hx
      exact K.2.1 x hx
  rw [hChart,href,hg.physical_sublevel j τ u (-t) hu hU htneg]
  change -t ≤ g j τ u ↔ -g j τ u ≤ t
  constructor <;> intro hh <;> linarith

end TuranConvex
