module

public import TuranConvex.CreasedTipCoefficient
public import TuranConvex.CreasedTipPhaseBoxes
public import TuranConvex.CreasedHorizontalTrace
public import TuranConvex.CreasedTipPhysicalVertical
import all TuranConvex.OrthantPhysicalCorner
import all TuranConvex.CreasedTipCoefficient
import all TuranConvex.CreasedTipTrace
import all TuranConvex.CreasedTipPhysicalFibers
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import all TuranConvex.CreasedSections
import all TuranConvex.Interface

/-! # Actual uniform upper-tip asymptotic from the signed vertical and horizontal estimates -/

public section
open Filter MeasureTheory
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- The scalar finite bookkeeping for the actual upper-tip producer:
only the k=0 trace is centered at its endpoint model; each k≥1 gains
the second vertical inverse power. -/
private theorem actualUpper_finite_trace_balance {S : Type*} [Fintype S]
    (d : ℕ) (hd : 0 < d) (L : ℝ) (hL : 1 ≤ L)
    (c : ℂ) (hc : ‖c‖ = L⁻¹) (J : S → ℕ → ℂ) (P : S → ℂ)
    (A : S → ℕ → ℝ) (hA : ∀ σ k, 0 ≤ A σ k)
    (h0 : ∀ σ, ‖J σ 0 - P σ‖ ≤ A σ 0/L^d)
    (hHigh : ∀ σ k, ‖J σ (k+1)‖ ≤ A σ (k+1)/L^(d-1)) :
    ‖(∑ σ : S, ∑ k ∈ Finset.range (d+1), c^(k+1) * J σ k) -
      ∑ σ : S, c * P σ‖ ≤
      (∑ σ : S, (A σ 0 + ∑ k ∈ Finset.range d, A σ (k+1)))/L^(d+1) := by
  classical
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hcp (j : ℕ) : ‖c^j‖ = (L^j)⁻¹ := by rw [norm_pow,hc,inv_pow]
  have hLow (σ : S) : ‖c * (J σ 0 - P σ)‖ ≤ A σ 0/L^(d+1) := by
    rw [norm_mul,hc]
    calc
      _ ≤ L⁻¹ * (A σ 0/L^d) := mul_le_mul_of_nonneg_left (h0 σ) (inv_nonneg.mpr hLpos.le)
      _ = _ := by rw [pow_succ L d]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hHigh' (σ : S) (k : ℕ) :
      ‖c^((k+1)+1) * J σ (k+1)‖ ≤ A σ (k+1)/L^(d+1) := by
    rw [norm_mul,hcp]
    calc
      _ ≤ (L^((k+1)+1))⁻¹ * (A σ (k+1)/L^(d-1)) :=
        mul_le_mul_of_nonneg_left (hHigh σ k) (inv_nonneg.mpr (pow_nonneg hLpos.le _))
      _ = A σ (k+1)/L^(((k+1)+1)+(d-1)) := by
        rw [pow_add L ((k+1)+1) (d-1)]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (hA σ (k+1)) (pow_pos hLpos _)
        (pow_le_pow_right₀ hL (by omega))
  let D (σ : S) := A σ 0 + ∑ k ∈ Finset.range d, A σ (k+1)
  have hσ (σ : S) :
      ‖(∑ k ∈ Finset.range (d+1), c^(k+1) * J σ k) - c * P σ‖ ≤ D σ/L^(d+1) := by
    rw [Finset.sum_range_succ' (fun k ↦ c^(k+1) * J σ k)]
    let Q := ∑ k ∈ Finset.range d, c^((k+1)+1) * J σ (k+1)
    have he : Q + c^(0+1) * J σ 0 - c * P σ = Q + c * (J σ 0 - P σ) := by
      simp only [zero_add,pow_one]
      ring
    change ‖Q + c^(0+1) * J σ 0 - c * P σ‖ ≤ _
    rw [he]
    calc
      _ ≤ ‖Q‖ + ‖c * (J σ 0 - P σ)‖ := norm_add_le _ _
      _ ≤ (∑ k ∈ Finset.range d, A σ (k+1)/L^(d+1)) + A σ 0/L^(d+1) :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hHigh' σ k)) (hLow σ)
      _ = _ := by
        simp only [D,div_eq_mul_inv,Finset.sum_mul,add_mul,add_comm]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ σ : S, ‖(∑ k ∈ Finset.range (d+1), c^(k+1) * J σ k) - c * P σ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ σ : S, D σ/L^(d+1) := Finset.sum_le_sum fun σ _ ↦ hσ σ
    _ = _ := by simp only [D,div_eq_mul_inv,Finset.sum_mul]

/-- The physical signed leading term, before the antipodal contribution. -/
private theorem actualUpper_exact_leading {d : ℕ}
    (Φ : Ambient d → ℝ) (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (κ a : ℝ) (K : SymmetricBody d) (zUpper : Fin 3 → ℝ)
    (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (hg : CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g) (i : Fin 3)
    (L : ℝ) (hL : 0 < L) (u : Ambient d) :
    let p := creaseSectionPoint b v h a i (zUpper i)
    let l := Complex.I * (L : ℂ)
    let Cy := Complex.exp (-Complex.I * ((L * inner ℝ p (b v) : ℝ) : ℂ))
    let e := Complex.exp (-Complex.I * (inner ℝ p u : ℂ))
    let D : CreaseSignPattern v → ℂ := fun σ ↦ ∏ j : CreaseHorizontalIndex v,
      Complex.ofReal (fderiv ℝ (g i σ) 0 (EuclideanSpace.single j (1 : ℝ)));
    (-(Cy * (∑ σ : CreaseSignPattern v, l⁻¹ * (e/(l^(d-1)*D σ))))) =
      (creaseUpperTipCoefficient Φ b v h κ a zUpper i *
        Complex.exp (-Complex.I * (inner ℝ p (L • b v + u) : ℂ)))/(L : ℂ)^d := by
  classical
  let p := creaseSectionPoint b v h a i (zUpper i)
  let l := Complex.I * (L : ℂ)
  let Cy := Complex.exp (-Complex.I * ((L * inner ℝ p (b v) : ℝ) : ℂ))
  let e := Complex.exp (-Complex.I * (inner ℝ p u : ℂ))
  let D (σ : CreaseSignPattern v) := ∏ j : CreaseHorizontalIndex v,
    Complex.ofReal (fderiv ℝ (g i σ) 0 (EuclideanSpace.single j (1 : ℝ)))
  let Q := creaseUpperTipOrthantReciprocal g i
  have hc : Fintype.card (CreaseHorizontalIndex v) = d-1 := by
    change Fintype.card {j : Fin d // ¬j = v} = d-1
    rw [Fintype.card_subtype_compl (fun j : Fin d ↦ j = v),Fintype.card_subtype_eq,Fintype.card_fin]
  have hinv (σ : CreaseSignPattern v) : (D σ)⁻¹ = Q σ := by
    unfold D Q creaseUpperTipOrthantReciprocal
    rw [Finset.prod_inv_distrib]
  have hsum : (∑ σ : CreaseSignPattern v, l⁻¹ * (e/(l^(d-1)*D σ))) =
      (l⁻¹ * (l^(d-1))⁻¹ * e) * ∑ σ : CreaseSignPattern v, Q σ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [div_eq_mul_inv,mul_inv_rev,hinv]
    ring
  have hPhase : Cy * e = Complex.exp (-Complex.I * (inner ℝ p (L • b v + u) : ℂ)) := by
    unfold Cy e
    rw [← Complex.exp_add,inner_add_right,real_inner_smul_right]
    congr 1
    push_cast
    ring_nf
  have hCoef := creaseUpperTip_scaled_orthant_sum Φ b v h κ a K zUpper r δ g hg i L hL
  change (-(l⁻¹)) * ((l ^ Fintype.card (CreaseHorizontalIndex v))⁻¹) *
      (∑ σ : CreaseSignPattern v, Q σ) =
      (((L : ℂ) ^ d)⁻¹) * creaseUpperTipCoefficient Φ b v h κ a zUpper i at hCoef
  rw [hc] at hCoef
  change -(Cy * (∑ σ : CreaseSignPattern v, l⁻¹ * (e/(l^(d-1)*D σ)))) = _
  rw [hsum]
  calc
    _ = ((-(l⁻¹)) * ((l ^ (d-1))⁻¹) * (∑ σ : CreaseSignPattern v, Q σ)) * (Cy * e) := by ring
    _ = _ := by rw [hCoef,hPhase,div_eq_mul_inv]; ring

/-- Target actual physical upper-tip expansion, for any cutoff in one
sufficiently small fixed ball chosen before the cutoff and transverse window.
No assumption of an endpoint expansion, window cosine, or nonzero surrogate
coefficient is admitted. -/
theorem exists_creaseActualUpperTipAsymptotic {d : ℕ} (hd : 2 ≤ d)
    (Φ : Ambient d → ℝ) (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (κ a : ℝ) (K : SymmetricBody d)
    (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper)
    (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (hg : CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ρ < δ ∧
      ∀ (i : Fin 3) (χ : Ambient d → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
        let p := creaseSectionPoint b v h a i (zUpper i)
        tsupport χ ⊆ Metric.ball p ρ → χ p = 1 →
        ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
          ∀ u : Ambient d, ‖u‖ ≤ R →
          let ξ := L • b v + u
          let c := creaseUpperTipCoefficient Φ b v h κ a zUpper i
          ‖angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ)) ξ -
            (c * Complex.exp (-Complex.I * (inner ℝ p ξ : ℂ))) / (L : ℂ)^d‖
            ≤ C / L^(d+1) := by
  classical
  obtain ⟨B,ρ₀,c₀,hρ₀,hρ₀B,hρ₀δ,hc₀,hSlope⟩ :=
    exists_crease_tip_uniform_partial_box hd Φ b v h κ a K zLower zUpper hs r δ g hg
  let ρ := min ρ₀ (r/2)
  have hρ : 0 < ρ := lt_min hρ₀ (half_pos hg.baseRadius_pos)
  have hρr : ρ < r := (min_le_right _ _).trans_lt (half_lt_self hg.baseRadius_pos)
  have hρB : ρ < B/2 := (min_le_left _ _).trans_lt hρ₀B
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt hρ₀δ
  have hd₀ : 0 < d := by omega
  let m := d-1
  have hmd : (d-1)+1 = d := by omega
  refine ⟨ρ,hρ,hρr,hρδ,?_⟩
  intro i χ hχ hχc p hχs hχone R hR
  let S := CreaseSignPattern v
  let Y := CreaseHorizontal v
  let H := {q : Y | ∀ j : CreaseHorizontalIndex v, 0 ≤ q j}
  let T (σ : S) (k : ℕ) := creaseTipVerticalTrace b v p σ χ (g i σ) k
  let D (σ : S) := ∏ j : CreaseHorizontalIndex v,
    Complex.ofReal (fderiv ℝ (g i σ) 0 (EuclideanSpace.single j (1 : ℝ)))
  have hDn (σ : S) : D σ ≠ 0 := by
    unfold D
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr
      (creaseUpperTipGraphDeriv_ne_zero Φ b v h κ a K zLower zUpper hs r δ g hg i σ j)
  let O := Metric.ball (0 : Y) r
  let Z : Set Y := {0}
  have hZO : Z ⊆ O := by
    intro q hq
    have hq0 : q = 0 := Set.mem_singleton_iff.mp hq
    rw [hq0]
    exact Metric.mem_ball_self hg.baseRadius_pos
  have hVertex (σ : S) (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ u : Ambient d, ‖u‖ ≤ R → ‖T σ k u 0‖ ≤ M := by
    obtain ⟨M,hM,hub⟩ := (creaseTipVerticalTrace_joint_control b v p σ χ hχ hχc
      ρ hρ hχs (g i σ) O Z Metric.isOpen_ball (hg.smooth i σ)
      isCompact_singleton hZO k).2.2 0 R hR
    refine ⟨M,hM,?_⟩
    intro u hu
    simpa only [norm_iteratedFDeriv_zero] using hub u hu 0 (Set.mem_singleton 0)
  choose M hM hVertex using hVertex
  have hHorizontal (σ : S) (k : ℕ) :=
    crease_tip_horizontal_trace_uniform hd₀ b v p σ χ hχ hχc B ρ c₀ r hρ hρB hc₀ hχs
      (g i σ) (hg.smooth i σ) (hSlope i σ) k R hR
  choose C hC hHorizontal using hHorizontal
  obtain ⟨V,hV,hVertical⟩ := creaseUpperTip_cutoff_vertical_expansion (d+1)
    Φ b v h κ a K zUpper r δ g hg i χ hχ hχc ρ hρ hρr.le hρδ.le hχs R hR
  let A (σ : S) (k : ℕ) := C σ k + M σ k/‖D σ‖
  have hA (σ : S) (k : ℕ) : 0 ≤ A σ k :=
    add_nonneg (hC σ k) (div_nonneg (hM σ k) (norm_nonneg _))
  let W := ∑ σ : S, (A σ 0 + ∑ k ∈ Finset.range d, A σ (k+1))
  have hW : 0 ≤ W :=
    Finset.sum_nonneg fun σ _ ↦ add_nonneg (hA σ 0) (Finset.sum_nonneg fun k _ ↦ hA σ (k+1))
  refine ⟨V+W,add_nonneg hV hW,?_⟩
  intro L hL u hu
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let l := Complex.I * (L : ℂ)
  let c := l⁻¹
  let E (t : ℝ) := Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
  let Cy := Complex.exp (-Complex.I * ((L * inner ℝ p (b v) : ℝ) : ℂ))
  let e := Complex.exp (-Complex.I * (inner ℝ p u : ℂ))
  let J (σ : S) (k : ℕ) := ∫ q in H, E (g i σ q) * T σ k u q
  let P (σ : S) (k : ℕ) := T σ k u 0/(l^m*D σ)
  have hE (t : ℝ) : orthantPhase L t = E t := by
    unfold orthantPhase E
    rw [Complex.ofReal_mul,mul_assoc]
  have hE0 : E 0 = 1 := by simp [E]
  have hErr (σ : S) (k : ℕ) : ‖J σ k - P σ k‖ ≤ C σ k/L^d := by
    have hB := hHorizontal σ k u hu L hL
    simp only [hE,hg.graph_zero,hE0,one_mul] at hB
    simpa only [J,P,l,m,T,D,H,hmd] using hB
  have hl : ‖l‖ = L := by
    unfold l
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hLp]
  have hc : ‖c‖ = L⁻¹ := by rw [show c=l⁻¹ by rfl,norm_inv,hl]
  have hNormP (σ : S) (k : ℕ) : ‖P σ k‖ ≤ (M σ k/‖D σ‖)/L^m := by
    change ‖T σ k u 0/(l^m*D σ)‖ ≤ _
    rw [norm_div,norm_mul,norm_pow,hl]
    calc
      _ ≤ M σ k/(L^m*‖D σ‖) :=
        div_le_div_of_nonneg_right (hVertex σ k u hu) (mul_nonneg (pow_nonneg hLp.le _) (norm_pos_iff.mpr (hDn σ)).le)
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hHigh (σ : S) (k : ℕ) : ‖J σ k‖ ≤ A σ k/L^m := by
    have h1 : C σ k/L^d ≤ C σ k/L^m :=
      div_le_div_of_nonneg_left (hC σ k) (pow_pos hLp _) (pow_le_pow_right₀ hL (by omega))
    have heq : J σ k = (J σ k-P σ k)+P σ k := by ring
    calc
      _ ≤ ‖J σ k-P σ k‖ + ‖P σ k‖ := by
        conv_lhs => rw [heq]
        exact norm_add_le _ _
      _ ≤ C σ k/L^m + (M σ k/‖D σ‖)/L^m :=
        add_le_add ((hErr σ k).trans h1) (hNormP σ k)
      _ = _ := by unfold A; ring
  have h0 (σ : S) : ‖J σ 0-P σ 0‖ ≤ A σ 0/L^d :=
    (hErr σ 0).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg (hM σ 0) (norm_nonneg _))) (pow_nonneg hLp.le _))
  have h0val (σ : S) : T σ 0 u 0 = e := by
    change iteratedDeriv 0 (fun t : ℝ ↦ creaseTipSpatialAmplitude b v p σ χ u (0,t))
      (g i σ 0) = e
    rw [iteratedDeriv_zero,hg.graph_zero,
      (creaseTipSpatialAmplitude_bounds b v p σ χ hχ hχc).2.2.2.1 u]
    rw [show χ p = 1 from hχone,Complex.ofReal_one,one_mul]
  let SAll := ∑ σ : S, ∑ k ∈ Finset.range (d+1), c^(k+1) * J σ k
  let S0 := ∑ σ : S, c * P σ 0
  have hBal : ‖SAll-S0‖ ≤ W/L^(d+1) :=
    actualUpper_finite_trace_balance d hd₀ L hL c hc J (fun σ ↦ P σ 0) A hA h0
      (fun σ k ↦ hHigh σ (k+1))
  have hMain := actualUpper_exact_leading Φ b v h κ a K zUpper r δ g hg i L hLp u
  let F := angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ))
    (L • b v + u)
  let Lead := (creaseUpperTipCoefficient Φ b v h κ a zUpper i *
    Complex.exp (-Complex.I * (inner ℝ p (L • b v + u) : ℂ)))/(L : ℂ)^d
  have hMain' : -(Cy*S0) = Lead := by
    unfold S0 P
    simp_rw [h0val]
    exact hMain
  have hVert : ‖F+Cy*SAll‖ ≤ V/L^(d+1) := hVertical L hL u hu
  have hCy : ‖Cy‖ = 1 := by
    rw [show Cy = Complex.exp (((-(L*inner ℝ p (b v)) : ℝ) : ℂ) * Complex.I) by
      unfold Cy
      push_cast
      ring_nf,Complex.norm_exp_ofReal_mul_I]
  have he : F-Lead = (F+Cy*SAll) + Cy*(S0-SAll) := by rw [← hMain']; ring
  change ‖F-Lead‖ ≤ (V+W)/L^(d+1)
  rw [he]
  calc
    _ ≤ ‖F+Cy*SAll‖+‖Cy*(S0-SAll)‖ := norm_add_le _ _
    _ ≤ V/L^(d+1)+W/L^(d+1) := by
      rw [norm_mul,hCy,one_mul,norm_sub_rev]
      exact add_le_add hVert hBal
    _ = _ := by ring

end TuranConvex
