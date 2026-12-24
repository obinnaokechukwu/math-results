module

public import TuranConvex.CreasedTipTrace
public import TuranConvex.OrthantPhysicalCorner
import all TuranConvex.OrthantPhysicalCorner
public import TuranConvex.CreasedTipPhysicalFibers
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import all TuranConvex.CreasedTipGraphs
import all TuranConvex.Interface

/-! # Physical horizontal trace decay and its exact Fin box transport -/

public section
open Filter MeasureTheory
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- Exact bridge from the signed physical chart's horizontal Euclidean
space to the ordinary Fin product box used by the corner expansion. -/
theorem exists_crease_horizontal_Fin_box_bridge {d : ℕ} (hd : 0 < d) (v : Fin d) :
    ∃ e : Fin (d-1) ≃ CreaseHorizontalIndex v,
    ∃ P : (Fin (d-1) → ℝ) ≃L[ℝ] CreaseHorizontal v,
      MeasurePreserving P volume volume ∧
      (∀ x j, P x j = x (e.symm j)) ∧
      (∀ j : Fin (d-1), P (Pi.single j (1 : ℝ)) = EuclideanSpace.single (e j) (1 : ℝ)) ∧
      (∀ (G : CreaseHorizontal v → ℝ) (x : Fin (d-1) → ℝ),
        DifferentiableAt ℝ G (P x) → ∀ j : Fin (d-1),
          fderiv ℝ (G ∘ P) x (Pi.single j (1 : ℝ)) =
            fderiv ℝ G (P x) (EuclideanSpace.single (e j) (1 : ℝ))) ∧
      (∀ (B : ℝ) (F : CreaseHorizontal v → ℂ),
        (∫ q in {q : CreaseHorizontal v | ∀ j : CreaseHorizontalIndex v, q j ∈ Set.Icc 0 B},
          F q) =
        ∫ x : Fin (d-1) → ℝ, F (P x) ∂(Measure.pi
          (fun _ : Fin (d-1) ↦ (volume : Measure ℝ).restrict (Set.Icc 0 B)))) := by
  classical
  let J := CreaseHorizontalIndex v
  have hcard : Fintype.card J = d - 1 := by
    have hdim : Fintype.card J + 1 = d := by
      change Fintype.card {j : Fin d // ¬ (j = v)} + 1 = d
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      exact Nat.sub_add_cancel hd
    exact Nat.add_right_cancel (hdim.trans (Nat.sub_add_cancel hd).symm)
  let e : Fin (d - 1) ≃ J := (Fintype.equivFinOfCardEq hcard).symm
  let R : (Fin (d - 1) → ℝ) ≃L[ℝ] (J → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : J => ℝ) e
  let L : (J → ℝ) ≃L[ℝ] CreaseHorizontal v :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm
  let P := R.trans L
  have hR : MeasurePreserving R volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) e
  have hL : MeasurePreserving L volume volume := PiLp.volume_preserving_toLp J
  have hP : MeasurePreserving P volume volume := hL.comp hR
  have hp (x : Fin (d - 1) → ℝ) (j : J) : P x j = x (e.symm j) := by
    change MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e x j = x (e.symm j)
    simpa only [Equiv.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : J => ℝ) x (e.symm j)
  have hu (j : Fin (d - 1)) :
      P (Pi.single j (1 : ℝ)) = EuclideanSpace.single (e j) (1 : ℝ) := by
    ext l
    change P (Pi.single j (1 : ℝ)) l = EuclideanSpace.single (e j) (1 : ℝ) l
    rw [hp, PiLp.single_apply, Pi.single_apply]
    by_cases h : e.symm l = j
    · have he : l = e j := by simpa only [Equiv.apply_symm_apply] using congrArg e h
      rw [ite_eq_left h, ite_eq_left he]
    · have he : l ≠ e j := fun hl => h (by simp only [hl, Equiv.symm_apply_apply])
      rw [ite_eq_right h, ite_eq_right he]
  refine ⟨e, P, hP, hp, hu, ?_, ?_⟩
  · intro G x hG j
    rw [(hG.hasFDerivAt.comp x P.toContinuousLinearMap.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ G (P x)) (hu j)
  · intro B F
    let S : Set (CreaseHorizontal v) := {q | ∀ j : J, q j ∈ Set.Icc 0 B}
    let Q : Set (Fin (d - 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 B
    have hpre : P ⁻¹' S = Q := by
      ext x
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Q, Set.mem_pi, Set.mem_univ,
        true_implies, hp]
      constructor
      · intro hx k
        simpa only [Equiv.symm_apply_apply] using hx (e k)
      · intro hx j
        exact hx (e.symm j)
    let E := P.toHomeomorph.toMeasurableEquiv
    have hPr : MeasurePreserving E (volume.restrict (P ⁻¹' S)) (volume.restrict S) :=
      hP.restrict_preimage_emb E.measurableEmbedding S
    have hI := (hPr.integral_comp' F).symm
    rw [hpre, volume_pi, Measure.restrict_pi_pi] at hI
    exact hI


/-- The actual compact physical trace integrated on the positive horizontal
sector has the signed corner term and one extra uniform power of Λ.
The doubled closed slope box is the literal B3 output, not an
assumption that an approximation or a finite-grid surrogate works. -/
theorem crease_tip_horizontal_trace_uniform {d : ℕ} (hd : 0 < d)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (p : Ambient d)
    (σ : CreaseSignPattern v) (χ : Ambient d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (B ρ c r : ℝ) (hρ : 0 < ρ) (hρB : ρ < B / 2) (hc : 0 < c)
    (hχs : tsupport χ ⊆ Metric.ball p ρ)
    (G : CreaseHorizontal v → ℝ)
    (hG : ContDiffOn ℝ ∞ G (Metric.ball (0 : CreaseHorizontal v) r))
    (hSlope : ∀ q : CreaseHorizontal v,
      (∀ j : CreaseHorizontalIndex v, |q j| ≤ 2 * B) →
      q ∈ Metric.ball (0 : CreaseHorizontal v) r ∧
      ∀ j : CreaseHorizontalIndex v,
        c ≤ |fderiv ℝ G q (EuclideanSpace.single j (1 : ℝ))|)
    (k : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ambient d, ‖u‖ ≤ R → ∀ Λ : ℝ, 1 ≤ Λ →
      ‖(∫ q in {q : CreaseHorizontal v | ∀ j : CreaseHorizontalIndex v, 0 ≤ q j},
            orthantPhase Λ (G q) * creaseTipVerticalTrace b v p σ χ G k u q) -
          orthantPhase Λ (G 0) * creaseTipVerticalTrace b v p σ χ G k u 0 /
            (((Complex.I * (Λ : ℂ)) ^ (d - 1)) *
              (∏ j : CreaseHorizontalIndex v,
                Complex.ofReal (fderiv ℝ G 0 (EuclideanSpace.single j (1 : ℝ)))))‖ ≤
        C / Λ ^ ((d - 1) + 1) := by
  classical
  obtain ⟨e, P, _hPvolume, hPcoord, _hPbasis, hPder, hPbox⟩ :=
    exists_crease_horizontal_Fin_box_bridge hd v
  let J := CreaseHorizontalIndex v
  let m := d - 1
  let O : Set (CreaseHorizontal v) := Metric.ball 0 r
  let V : Set (Fin m → ℝ) := P ⁻¹' O
  let W : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 B
  let T := creaseTipVerticalTrace b v p σ χ G k
  let Gp : (Fin m → ℝ) → ℝ := G ∘ P
  let E : (Fin d → ℝ) ≃L[ℝ] Ambient d :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm).trans
      b.repr.symm.toContinuousLinearEquiv
  let K : Set (Fin d → ℝ) := E ⁻¹' Metric.closedBall (0 : Ambient d) (max R 0)
  let Ap : (Fin d → ℝ) × (Fin m → ℝ) → ℂ := fun z => T (E z.1) (P z.2)
  have hB : 0 < B := by linarith
  have hO : IsOpen O := Metric.isOpen_ball
  have hV : IsOpen V := hO.preimage P.continuous
  have hK : IsCompact K := E.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hTwo (x : Fin m → ℝ) (hx : x ∈ W) (j : J) : |P x j| ≤ 2 * B := by
    have hj := hx (e.symm j) (Set.mem_univ _)
    rw [hPcoord, abs_of_nonneg hj.1]
    linarith [hj.2]
  have hWV : W ⊆ V := fun x hx => (hSlope (P x) (hTwo x hx)).1
  have hW : IsCompact W := isCompact_univ_pi fun _ => isCompact_Icc
  have hQ : IsCompact (P '' W) := hW.image P.continuous
  have hQO : P '' W ⊆ O := by
    rintro q ⟨x, hx, rfl⟩
    exact hWV hx
  obtain ⟨hTjoint, hTsupp, _hTjets⟩ :=
    creaseTipVerticalTrace_joint_control b v p σ χ hχ hχc ρ hρ hχs G O (P '' W)
      hO hG hQ hQO k
  have hGp : ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω) Gp V := by
    have hGfinite : ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω) G O :=
      hG.of_le (by simp)
    exact hGfinite.comp P.toContinuousLinearMap.contDiff.contDiffOn (fun _ hx => hx)
  have hAp : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) Ap (Set.univ ×ˢ V) := by
    have hTf := hTjoint.of_le (show ((m + 1 : ℕ) : ℕ∞ω) ≤ ∞ from by simp)
    have hpull : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω)
        (fun z : (Fin d → ℝ) × (Fin m → ℝ) => (E z.1, P z.2)) :=
      (E.toContinuousLinearMap.contDiff.fst').prodMk (P.toContinuousLinearMap.contDiff.snd')
    exact hTf.comp hpull.contDiffOn (fun _ hz => ⟨Set.mem_univ _, hz.2⟩)
  have hDp (x : Fin m → ℝ) (hx : x ∈ W) (j : Fin m) :
      fderiv ℝ Gp x (Pi.single j 1) =
        fderiv ℝ G (P x) (EuclideanSpace.single (e j) 1) := by
    have hG1 : ContDiffOn ℝ 1 G O := hG.of_le (by simp)
    exact hPder G x ((hG1 (P x) (hWV hx)).contDiffAt
      (hO.mem_nhds (hWV hx))).differentiableAt_one j
  have hSlopeP : ∀ x ∈ W, ∀ j : Fin m, c ≤ |fderiv ℝ Gp x (Pi.single j 1)| := by
    intro x hx j
    rw [hDp x hx j]
    exact (hSlope (P x) (hTwo x hx)).2 (e j)
  have hTzero (u : Ambient d) (q : CreaseHorizontal v) (hq : ρ < ‖q‖) : T u q = 0 := by
    by_contra hne
    have ht : q ∈ tsupport (T u) := subset_tsupport _ hne
    exact (not_lt_of_ge (mem_closedBall_zero_iff.mp (hTsupp u ht))) hq
  have hnormCoord (q : CreaseHorizontal v) (j : J) : q j ≤ ‖q‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le q j)
  have hCollar : ∀ u ∈ K, ∀ x ∈ V, ∀ j : Fin m, B - B / 2 < x j → Ap (u, x) = 0 := by
    intro u _ x _ j hj
    apply hTzero
    have hq := hnormCoord (P x) (e j)
    rw [hPcoord, Equiv.symm_apply_apply] at hq
    linarith
  obtain ⟨C, hC, hcorner⟩ := orthant_corner_uniform (fun _ : Fin m => B)
    (fun _ => hB) Gp Ap hK hV hWV hGp hAp hc (show 0 < B / 2 by linarith)
    hSlopeP hCollar
  refine ⟨C, hC, ?_⟩
  intro u hu Λ hΛ
  have huE : E.symm u ∈ K := by
    change E (E.symm u) ∈ Metric.closedBall (0 : Ambient d) (max R 0)
    rw [E.apply_symm_apply, mem_closedBall_zero_iff, max_eq_left hR.le]
    exact hu
  have h := hcorner (E.symm u) huE Λ hΛ
  have hWzero : (0 : Fin m → ℝ) ∈ W := by
    intro j _
    exact ⟨le_rfl, hB.le⟩
  have hGzero : Gp 0 = G 0 := by simp [Gp, P.map_zero]
  have hAzero : Ap (E.symm u, 0) = T u 0 := by simp [Ap]
  have hProd :
      (∏ j : Fin m, Complex.ofReal (fderiv ℝ Gp 0 (Pi.single j 1))) =
      ∏ j : J, Complex.ofReal (fderiv ℝ G 0 (EuclideanSpace.single j 1)) := by
    refine Fintype.prod_equiv e _ _ (fun j => ?_)
    rw [hDp 0 hWzero j, P.map_zero]
  let Pos : Set (CreaseHorizontal v) := {q | ∀ j : J, 0 ≤ q j}
  let Box : Set (CreaseHorizontal v) := {q | ∀ j : J, q j ∈ Set.Icc 0 B}
  let f : CreaseHorizontal v → ℂ := fun q => orthantPhase Λ (G q) * T u q
  have hmp : MeasurableSet Pos := by
    rw [show Pos = ⋂ j : J, (fun q : CreaseHorizontal v => q j) ⁻¹' Set.Ici 0 by
      ext q; simp [Pos]]
    exact MeasurableSet.iInter fun j => measurableSet_Ici.preimage (PiLp.continuous_apply 2 (fun _ : J => ℝ) j).measurable
  have hmb : MeasurableSet Box := by
    rw [show Box = ⋂ j : J, (fun q : CreaseHorizontal v => q j) ⁻¹' Set.Icc 0 B by
      ext q; simp [Box]]
    exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : J => ℝ) j).measurable
  have hsub : Box ⊆ Pos := fun q hq j => (hq j).1
  have hPosBox : (∫ q in Pos, f q) = ∫ q in Box, f q := by
    rw [← integral_indicator hmp, ← integral_indicator hmb]
    apply integral_congr_ae
    filter_upwards with q
    by_cases hb : q ∈ Box
    · simp only [Set.indicator_of_mem hb, Set.indicator_of_mem (hsub hb)]
    · by_cases hp : q ∈ Pos
      · have he : ∃ j : J, B < q j := by
          by_contra hn
          apply hb
          intro j
          exact ⟨hp j, le_of_not_gt (fun hq => hn ⟨j, hq⟩)⟩
        obtain ⟨j, hj⟩ := he
        have hz : T u q = 0 := hTzero u q (by linarith [hnormCoord q j])
        simp only [Set.indicator_of_mem hp, Set.indicator_of_notMem hb, f, hz, mul_zero]
      · simp only [Set.indicator_of_notMem hp, Set.indicator_of_notMem hb]
  have hPI : (∫ q in Pos, f q) =
      orthantOscIntegral Λ (fun _ : Fin m => B) Gp (fun x => Ap (E.symm u, x)) := by
    rw [hPosBox]
    have hh := hPbox B f
    simp only [orthantOscIntegral, orthantBoxMeasure, Gp, Ap, Function.comp_apply,
      E.apply_symm_apply]
    exact hh
  change ‖(∫ q in Pos, f q) - orthantPhase Λ (G 0) * T u 0 /
    ((Complex.I * (Λ : ℂ)) ^ m *
      ∏ j : J, Complex.ofReal (fderiv ℝ G 0 (EuclideanSpace.single j 1)))‖ ≤ _
  rw [← hPI, hGzero, hAzero, hProd] at h
  exact h

end TuranConvex
