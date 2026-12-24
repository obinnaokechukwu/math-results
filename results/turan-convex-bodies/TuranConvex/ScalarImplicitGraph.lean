module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! # Scalar implicit graph in a real Banach parameter space -/

public section

open scoped ContDiff Topology

namespace TuranConvex

/-- A genuine graph on one product neighborhood of a regular scalar level.
The derivative is the horizontal differential divided by the negative vertical
derivative, at each actual graph point. -/
theorem exists_scalar_implicit_graph
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (G : H × ℝ → ℝ) (U : Set (H × ℝ)) (hU : IsOpen U)
    (q₀ : H) (t₀ : ℝ) (hbase : (q₀, t₀) ∈ U)
    (hG : ContDiffOn ℝ n G U)
    (hvertical : (fderiv ℝ G (q₀, t₀)) (0, 1) ≠ 0) :
    ∃ (B : Set H) (a b : ℝ) (β : H → ℝ),
      IsOpen B ∧ q₀ ∈ B ∧ t₀ ∈ Set.Ioo a b ∧
      B ×ˢ Set.Ioo a b ⊆ U ∧ β q₀ = t₀ ∧
      (∀ q ∈ B, β q ∈ Set.Ioo a b) ∧ ContDiffOn ℝ n β B ∧
      (∀ q ∈ B, ∀ t ∈ Set.Ioo a b, G (q,t) = G (q₀,t₀) ↔ t = β q) ∧
      (∀ z ∈ B ×ˢ Set.Ioo a b,
        0 < (fderiv ℝ G (q₀,t₀)) (0,1) * (fderiv ℝ G z) (0,1)) ∧
      ∀ q ∈ B,
        let D := fderiv ℝ G (q,β q)
        HasFDerivAt β ((-((D (0,1))⁻¹)) • (D.comp (ContinuousLinearMap.inl ℝ H ℝ))) q := by
  let z₀ := (q₀,t₀)
  let D := fderiv ℝ G
  let c : H × ℝ → ℝ := fun z ↦ D z (0,1)
  let horizontal := ContinuousLinearMap.inl ℝ H ℝ
  let injection : H →L[ℝ] H × ℝ := horizontal
  let projection := ContinuousLinearMap.snd ℝ H ℝ
  let F : H × ℝ → H × ℝ := fun z ↦ (z.1,G z - G z₀)
  let T (z : H × ℝ) (hz : c z ≠ 0) : (H × ℝ) ≃L[ℝ] (H × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ H).skewProd
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (c z) hz)) ((D z).comp horizontal)
  have hT (z : H × ℝ) (hz : c z ≠ 0) (w : H × ℝ) :
      T z hz w = (w.1, D z w) := by
    have hw : (w.1, (0 : ℝ)) + w.2 • ((0 : H), (1 : ℝ)) = w := by
      apply Prod.ext
      · simp
      · simp
    have hsplit : D z (w.1, 0) + w.2 * c z = D z w := by
      calc
        _ = D z ((w.1,0) + w.2 • ((0 : H),(1 : ℝ))) := by rw [map_add, map_smul]; rfl
        _ = _ := congrArg (D z) hw
    rw [show T z hz w = (w.1, w.2 * c z + D z (w.1,0)) by
      simp only [T, ContinuousLinearEquiv.skewProd_apply, ContinuousLinearEquiv.refl_apply,
        ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0,
        ContinuousLinearMap.comp_apply, horizontal, ContinuousLinearMap.inl_apply]]
    rw [add_comm, hsplit]
  have hGT (z : H × ℝ) (hz : z ∈ U) (hc : c z ≠ 0) :
      HasFDerivAt F (T z hc : (H × ℝ) →L[ℝ] H × ℝ) z := by
    have hD := ((hG z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt hn
    have hDer := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
      (hD.hasFDerivAt.sub_const (G z₀))
    have heq : (T z hc : (H × ℝ) →L[ℝ] H × ℝ) =
        (ContinuousLinearMap.fst ℝ H ℝ).prod (D z) := by
      apply ContinuousLinearMap.ext
      intro w
      exact hT z hc w
    rw [heq]
    exact hDer
  have hFS (z : H × ℝ) (hz : z ∈ U) : ContDiffAt ℝ n F z :=
    contDiffAt_fst.prodMk (((hG z hz).contDiffAt (hU.mem_nhds hz)).sub contDiffAt_const)
  have hstrict := (hFS z₀ hbase).hasStrictFDerivAt (hGT z₀ hbase hvertical) hn
  let P := hstrict.toOpenPartialHomeomorph F
  have hP : (P : H × ℝ → H × ℝ) = F := rfl
  have hz₀ : z₀ ∈ P.source := hstrict.mem_toOpenPartialHomeomorph_source
  have htgt₀ : (q₀,0) ∈ P.target := by
    have hh := P.map_source hz₀
    rw [hP] at hh
    simpa only [F, z₀, sub_self] using hh
  have hinv₀ : P.symm (q₀,0) = z₀ := by
    have h := P.left_inv hz₀
    have he : P z₀ = (q₀,0) := by rw [hP]; simp [F, z₀]
    rw [he] at h
    exact h
  have hc : ContinuousOn c U :=
    (hG.continuousOn_fderiv_of_isOpen hU (ENat.one_le_iff_ne_zero_withTop.mpr hn)).clm_apply
      continuousOn_const
  let W := P.source ∩ (U ∩ (fun z ↦ c z₀ * c z) ⁻¹' Set.Ioi 0)
  have hW : IsOpen W := P.open_source.inter
    ((continuousOn_const.mul hc).isOpen_inter_preimage hU isOpen_Ioi)
  have hzW : z₀ ∈ W :=
    ⟨hz₀,hbase,mul_self_pos.mpr (show c z₀ ≠ 0 from hvertical)⟩
  obtain ⟨B₀,V,hB₀,hq₀,hV,ht₀,hWprod⟩ := mem_nhds_prod_iff'.mp (hW.mem_nhds hzW)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds ht₀)
  let a := t₀ - r
  let b := t₀ + r
  let I := Set.Ioo a b
  have hI : IsOpen I := isOpen_Ioo
  have htI : t₀ ∈ I := ⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩
  have hIV : I ⊆ V := by
    simpa only [Real.ball_eq_Ioo, I, a, b] using hrV
  have hR : B₀ ×ˢ I ⊆ W := fun z hz ↦ hWprod ⟨hz.1,hIV hz.2⟩
  let B := B₀ ∩ (injection ⁻¹' (P.target ∩ P.symm ⁻¹' (B₀ ×ˢ I)))
  let β : H → ℝ := fun q ↦ (P.symm (injection q)).2
  have hB : IsOpen B :=
    hB₀.inter ((P.isOpen_inter_preimage_symm (hB₀.prod hI)).preimage injection.continuous)
  have hBq : q₀ ∈ B := by
    refine ⟨hq₀,htgt₀,?_⟩
    change P.symm (q₀,0) ∈ B₀ ×ˢ I
    rw [hinv₀]
    exact ⟨hq₀,htI⟩
  have hX (q : H) (hq : q ∈ B) : P.symm (injection q) = (q,β q) := by
    have hh := P.right_inv hq.2.1
    have hh' : F (P.symm (injection q)) = injection q := by simpa only [hP] using hh
    have hf := congrArg Prod.fst hh'
    change (P.symm (injection q)).1 = q at hf
    exact Prod.ext hf rfl
  have hβI (q : H) (hq : q ∈ B) : β q ∈ I := hq.2.2.2
  have hβ₀ : β q₀ = t₀ := congrArg Prod.snd hinv₀
  have hR' : B ×ˢ I ⊆ W := fun z hz ↦ hR ⟨hz.1.1,hz.2⟩
  have hnode (q : H) (hq : q ∈ B) : (q, β q) ∈ W := hR' ⟨hq,hβI q hq⟩
  have hlevel (q : H) (hq : q ∈ B) : G (q,β q) = G z₀ := by
    have hh := P.right_inv hq.2.1
    have HH : F (q,β q) = injection q := by simpa only [hP, hX q hq] using hh
    exact sub_eq_zero.mp (congrArg Prod.snd HH)
  have hgraph (q : H) (hq : q ∈ B) (t : ℝ) (ht : t ∈ I) :
      G (q,t) = G z₀ ↔ t = β q := by
    constructor
    · intro h
      have he : P (q,t) = injection q := by
        rw [hP]
        change (q,G (q,t) - G z₀) = (q,0)
        rw [h, sub_self]
      have hs : (q,t) ∈ P.source := (hR' (show (q,t) ∈ B ×ˢ I from ⟨hq,ht⟩)).1
      have hh := P.left_inv hs
      rw [he, hX q hq] at hh
      exact congrArg Prod.snd hh.symm
    · rintro rfl
      exact hlevel q hq
  have hPre (q : H) (hq : q ∈ B) : P.symm (injection q) ∈ U :=
    (hX q hq).symm ▸ (hnode q hq).2.1
  have hNZ (q : H) (hq : q ∈ B) : c (P.symm (injection q)) ≠ 0 := by
    rw [hX q hq]
    have hPos : 0 < c z₀ * c (q,β q) := (hnode q hq).2.2
    exact (mul_ne_zero_iff.mp hPos.ne').2
  have hβS (q : H) (hq : q ∈ B) : ContDiffAt ℝ n β q := by
    have hf1 := hGT (P.symm (injection q)) (hPre q hq) (hNZ q hq)
    have hf2 := hFS (P.symm (injection q)) (hPre q hq)
    rw [← hP] at hf1 hf2
    have hm := P.contDiffAt_symm hq.2.1 hf1 hf2
    exact (hm.comp q injection.contDiff.contDiffAt).snd
  refine ⟨B,a,b,β,hB,hBq,htI,(fun z hz ↦ (hR' hz).2.1),hβ₀,hβI,
    (fun q hq ↦ (hβS q hq).contDiffWithinAt),hgraph,
    (fun z hz ↦ (hR' hz).2.2),?_⟩
  intro q hq
  have hf := hGT (P.symm (injection q)) (hPre q hq) (hNZ q hq)
  rw [← hP] at hf
  have hm := P.hasFDerivAt_symm hq.2.1 hf
  have hcomp := projection.hasFDerivAt.comp q (hm.comp q injection.hasFDerivAt)
  have he : (-((c (q,β q))⁻¹)) • ((D (q,β q)).comp horizontal) =
      projection.comp ((T (P.symm (injection q)) (hNZ q hq)).symm.toContinuousLinearMap.comp
        injection) := by
    apply ContinuousLinearMap.ext
    intro v
    change -((c (q,β q))⁻¹) * D (q,β q) (v,0) =
      projection ((T (P.symm (injection q)) (hNZ q hq)).symm (injection v))
    simp only [projection, T, ContinuousLinearEquiv.skewProd_symm_apply,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.unitsEquivAut_apply_symm, Units.val_inv_eq_inv_val, Units.val_mk0,
      ContinuousLinearMap.comp_apply, injection, horizontal, ContinuousLinearMap.inl_apply, zero_sub]
    change -((c (q,β q))⁻¹) * D (q,β q) (v,0) =
      -(D (P.symm (injection q)) (v,0)) * (c (P.symm (injection q)))⁻¹
    rw [hX q hq]
    ring
  change HasFDerivAt β ((-((c (q,β q))⁻¹)) • ((D (q,β q)).comp horizontal)) q
  rw [he]
  exact hcomp

end TuranConvex
