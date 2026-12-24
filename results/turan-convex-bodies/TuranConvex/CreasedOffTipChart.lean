module
public import TuranConvex.OffTipFixedSector
public import TuranConvex.CreasedPinnedGeometry
public import TuranConvex.OffTipAffineSectors
public import TuranConvex.ScalarImplicitGraph
import all TuranConvex.OffTipFixedSector
import all TuranConvex.CreasedPinnedGeometry
import all TuranConvex.CreasedSections
import all TuranConvex.StripPolynomialApproximation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical off-tip charts from the creased level equation -/

public section
open Filter MeasureTheory
open scoped BigOperators Pointwise RealInnerProductSpace Topology ContDiff
namespace TuranConvex

/-- Extract honest scalar intervals from the finite product topology. No
nonempty index set is needed. -/
private theorem offTip_box_in_base_nhds {ι : Type*} [Fintype ι]
    (y₀ : ι → ℝ) (z₀ : ℝ) (U : Set ((ι → ℝ) × ℝ)) (hU : U ∈ 𝓝 (y₀,z₀)) :
    ∃ (yl yr : ι → ℝ) (zl zr : ℝ),
      (∀ i, y₀ i ∈ Set.Ioo (yl i) (yr i)) ∧ z₀ ∈ Set.Ioo zl zr ∧
      Set.pi Set.univ (fun i ↦ Set.Ioo (yl i) (yr i)) ×ˢ Set.Ioo zl zr ⊆ U := by
  obtain ⟨Y,hY,Z,hZ,hsub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨zl,zr,hz,hzs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hZ
  rw [nhds_pi, Filter.mem_pi'] at hY
  obtain ⟨I,T,htn,htsub⟩ := hY
  choose yl yr hy hys using fun i ↦ mem_nhds_iff_exists_Ioo_subset.mp (htn i)
  refine ⟨yl,yr,zl,zr,hy,hz,?_⟩
  intro q hq
  exact hsub ⟨htsub (fun i _ ↦ hys i (hq.1 i (Set.mem_univ _))), hzs hq.2⟩

/-- The measure-preserving frame's free axis is precisely its given basis
vector, not a rescaled or reoriented direction. -/
private theorem offTip_frame_free_basis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) {j v : Fin d} (hjv : j ≠ v)
    (C : OffTipFrameCoordinates b j v) :
    C.frame (0,0,1) = b j := by
  classical
  apply b.repr.injective
  ext i
  simp only [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal]
  by_cases hj : i = j
  · subst i
    simp only [C.free_eq, ite_true]
  by_cases hv : i = v
  · subst i
    simp only [C.vertical_eq, ite_eq_right (Ne.symm hjv)]
  exact (C.other_eq (0,0,1) ⟨i,hj,hv⟩).trans (ite_eq_right hj).symm

/-- Fold the distinguished hinge into the actual coordinate summand; the
vertical coordinate is still removed. This is the exact algebraic
normalization from 059B2, reused here without a private-name dependency. -/
private theorem offTip_creaseLevel_sum {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) {v h : Fin d} (hv : h ≠ v)
    (κ a : ℝ) (w : Ambient d) :
    creaseLevel Φ b v h κ a w =
      Φ w + κ*(∑ j ∈ Finset.univ.erase v, creaseOneCoordinate (decide (j = h)) a (creaseCoordinate b j w)) := by
  classical
  have hsum : (∑ j ∈ Finset.univ.erase v, if decide (j = h) then
      max (|creaseCoordinate b j w|-a) 0 else 0) = max (|creaseCoordinate b h w|-a) 0 := by
    rw [Finset.sum_eq_single h]
    · simp
    · intro j hj hne
      simp [hne]
    · intro hh
      exact (hh (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ h⟩)).elim
  unfold creaseLevel creaseOneCoordinate
  rw [Finset.sum_add_distrib,hsum]

/-- Integrate the actual scalar derivative sign on a fixed open fiber, using
the true level equation at its graph point (not a graph-side premise). -/
private theorem offTip_signedGraph_sublevel {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (n : ℕ) (G : H × ℝ → ℝ) (B : Set H) (hB : IsOpen B)
    (a b c level : ℝ) (β : H → ℝ)
    (hG : ContDiffOn ℝ (n+1 : ℕ) G (B ×ˢ Set.Ioo a b))
    (hβ : ∀ q ∈ B, β q ∈ Set.Ioo a b ∧ G (q,β q) = level)
    (hsgn : ∀ p ∈ B ×ˢ Set.Ioo a b, 0 < c * (fderiv ℝ G p) (0,1))
    (q : H) (hq : q ∈ B) (t : ℝ) (ht : t ∈ Set.Ioo a b) :
    (G (q,t) ≤ level ↔ if 0 < c then t ≤ β q else β q ≤ t) := by
  let I := Set.Ioo a b
  have hI : IsOpen I := isOpen_Ioo
  have ho : IsOpen (B ×ˢ I) := hB.prod hI
  have hcont : ContinuousOn (fun t : ℝ ↦ G (q,t)) I :=
    hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h ↦ ⟨hq,h⟩)
  have htd (s : ℝ) (hs : s ∈ I) :
      HasDerivAt (fun t : ℝ ↦ G (q,t)) ((fderiv ℝ G (q,s)) (0,1)) s := by
    have hc : ContDiffAt ℝ (n+1 : ℕ) G (q,s) := hG.contDiffAt (ho.mem_nhds ⟨hq,hs⟩)
    have hfd := (hc.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (q,t)) (0,1) s :=
      (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (q,t)) s hfd hline
  obtain ⟨hβI,hroot⟩ := hβ q hq
  by_cases hcp : 0 < c
  · have hmono : StrictMonoOn (fun t : ℝ ↦ G (q,t)) I :=
      strictMonoOn_of_deriv_pos (convex_Ioo a b) hcont fun s hs ↦ by
        have hsI := interior_subset hs
        rw [(htd s hsI).deriv]
        exact pos_of_mul_pos_right (hsgn (q,s) ⟨hq,hsI⟩) hcp.le
    simpa only [hroot, ite_eq_left hcp] using (hmono.le_iff_le ht hβI)
  · have hanti : StrictAntiOn (fun t : ℝ ↦ G (q,t)) I :=
      strictAntiOn_of_deriv_neg (convex_Ioo a b) hcont fun s hs ↦ by
        have hsI := interior_subset hs
        rw [(htd s hsI).deriv]
        exact neg_of_mul_pos_right (hsgn (q,s) ⟨hq,hsI⟩) (le_of_not_gt hcp)
    simpa only [hroot, ite_eq_right hcp] using (hanti.le_iff_ge ht hβI)

/-- The literal creased sublevel has an honest, fixed-horizontal-sector graph
at every actual level-one point except the six specified tips. -/
theorem creased_exists_offTipFixedSectorPatch {d M n : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections (symmetricStripPolynomial ell k ε) b v h κ a K zLower zUpper)
    (w : Ambient d) (hw : creaseLevel (symmetricStripPolynomial ell k ε) b v h κ a w = 1)
    (hne : ∀ i, w ≠ creaseSectionPoint b v h a i (zLower i) ∧
      w ≠ creaseSectionPoint b v h a i (zUpper i)) :
    ∃ (j : Fin d) (c : ℝ) (P : OffTipFixedSectorPatch K b j v n),
      j ≠ v ∧ ¬ creaseCoordinateActive b h a j w ∧ c ≠ 0 ∧
      HasDerivAt (fun t : ℝ ↦
        creaseLevel (symmetricStripPolynomial ell k ε) b v h κ a (w + t • b j)) c 0 ∧
      w ∈ P.chartImage := by
  classical
  let Φ := symmetricStripPolynomial ell k ε
  let J := creaseLevel Φ b v h κ a
  have hΦ : ContDiff ℝ (n+1 : ℕ) Φ :=
    (symmetricStripPolynomial_properties ell k hk ε hε).1.of_le (by simp)
  obtain ⟨j,c,hjv,hfree,hc,hD⟩ :=
    creased_boundary_exists_free_partial ell k hk ε hε b v h κ a K zLower zUpper hs w hw hne
  obtain ⟨C⟩ := offTip_exists_frame_coordinates b j v hjv
  let y₀ := (C.frame.symm w).1
  let z₀ := (C.frame.symm w).2.1
  let t₀ := (C.frame.symm w).2.2
  let Y := OffTipY j v
  let q₀ : Y × ℝ := (y₀,z₀)
  let F : (Y × ℝ) × ℝ → Ambient d := fun p ↦ C.frame (p.1.1,p.1.2,p.2)
  have hF0 : F (q₀,t₀) = w := C.frame.apply_symm_apply w
  have hF : ContDiff ℝ (n+1 : ℕ) F := by
    apply C.frame.toContinuousLinearMap.contDiff.comp
    exact (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have ht0 : creaseCoordinate b j w = t₀ := by
    change inner ℝ (b j) w = t₀
    simpa only [C.frame.apply_symm_apply] using C.free_eq (C.frame.symm w)
  have hn0 : t₀ ≠ 0 := fun he ↦ hfree (Or.inl (ht0.trans he))
  have hna : (decide (j=h) : Bool) → t₀ ≠ a ∧ t₀ ≠ -a := by
    intro hjh
    exact ⟨fun he ↦ hfree (Or.inr ⟨of_decide_eq_true hjh,Or.inl (ht0.trans he)⟩),
      fun he ↦ hfree (Or.inr ⟨of_decide_eq_true hjh,Or.inr (ht0.trans he)⟩)⟩
  obtain ⟨lt,rt,αt,γt,ht₀,htaff⟩ :=
    offTip_freeCoordinate_affine (decide (j=h)) hs.offset_pos hn0 hna
  obtain ⟨N,ly,ry,D,α,γ,hy₀,hDms,hDdj,hDcovers,hAff0,hAffD⟩ :=
    offTip_creaseProduct_affineSectors
      (fun i : OffTipOther j v ↦ decide (i.1 = h)) a hs.offset_pos y₀
  let Yo := offTipOpenHorizontal ly ry
  let To := Set.Ioo lt rt
  let A (σ : Fin N) (i : Fin d) (p : (Y × ℝ) × ℝ) : ℝ :=
    if hij : i=j then αt*p.2+γt else if hiv : i=v then 0 else
      α σ ⟨i,hij,hiv⟩ * p.1.1 ⟨i,hij,hiv⟩ + γ σ ⟨i,hij,hiv⟩
  let G (σ : Fin N) (p : (Y × ℝ) × ℝ) : ℝ :=
    Φ (F p) + κ * ∑ i ∈ Finset.univ.erase v, A σ i p
  have hAG (σ : Fin N) (i : Fin d) : ContDiff ℝ (n+1 : ℕ) (A σ i) := by
    by_cases hij : i=j
    · simpa only [A, dite_eq_left hij] using
        ((contDiff_const.mul contDiff_snd).add contDiff_const :
          ContDiff ℝ (n+1 : ℕ) fun p : (Y × ℝ) × ℝ ↦ αt*p.2+γt)
    by_cases hiv : i=v
    · simpa only [A, dite_eq_right hij, dite_eq_left hiv] using
        (contDiff_const : ContDiff ℝ (n+1 : ℕ) fun _ : (Y × ℝ) × ℝ ↦ (0:ℝ))
    · have he : ContDiff ℝ (n+1 : ℕ) fun p : (Y × ℝ) × ℝ ↦
          p.1.1 ⟨i,hij,hiv⟩ :=
        (ContinuousLinearMap.proj ⟨i,hij,hiv⟩ : Y →L[ℝ] ℝ).contDiff.comp
          (contDiff_fst.comp contDiff_fst)
      simpa only [A, dite_eq_right hij, dite_eq_right hiv] using
        (contDiff_const.mul he).add contDiff_const
  have hG (σ : Fin N) : ContDiff ℝ (n+1 : ℕ) (G σ) :=
    (hΦ.comp hF).add (contDiff_const.mul (ContDiff.sum (s := Finset.univ.erase v) (fun i _ ↦ hAG σ i)))
  have hMatch (σ : Fin N) (y : Y) (hy : y = y₀ ∨ y ∈ D σ) (z t : ℝ) (ht : t ∈ To) :
      G σ ((y,z),t) = J (F ((y,z),t)) := by
    change Φ (F ((y,z),t)) + κ * (∑ i ∈ Finset.univ.erase v, A σ i ((y,z),t)) =
      creaseLevel Φ b v h κ a (F ((y,z),t))
    rw [offTip_creaseLevel_sum Φ b hs.horizontal_ne]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
    by_cases hij : i=j
    · subst i
      change A σ j ((y,z),t) =
        creaseOneCoordinate (decide (j=h)) a (inner ℝ (b j) (C.frame (y,z,t)))
      rw [C.free_eq]
      simpa only [A, dite_eq_left rfl] using htaff t ht
    · change A σ i ((y,z),t) =
        creaseOneCoordinate (decide (i=h)) a (inner ℝ (b i) (C.frame (y,z,t)))
      rw [C.other_eq (y,z,t) ⟨i,hij,hiv⟩]
      rcases hy with rfl | hy
      · simpa only [A, dite_eq_right hij, dite_eq_right hiv] using hAff0 σ ⟨i,hij,hiv⟩
      · simpa only [A, dite_eq_right hij, dite_eq_right hiv] using hAffD σ y hy ⟨i,hij,hiv⟩
  have hG₀ (σ : Fin N) : G σ (q₀,t₀) = 1 := by
    rw [hMatch σ y₀ (.inl rfl) z₀ t₀ ht₀, hF0]
    exact hw
  have haxis (t : ℝ) : F (q₀,t) = w + (t-t₀) • b j := by
    have hV := offTip_frame_free_basis b hjv C
    calc
      F (q₀,t) = C.frame (C.frame.symm w + (t-t₀) • ((0,0,1) : OffTipParameters j v)) := by
        apply congrArg C.frame
        change ((y₀,z₀,t) : OffTipParameters j v) =
          (y₀,z₀,t₀) + (t-t₀) • ((0,0,1) : OffTipParameters j v)
        have he : t₀+(t-t₀) = t := by ring
        simp [Prod.add_def,Prod.smul_mk,he]
      _ = _ := by rw [map_add,map_smul,hV,C.frame.apply_symm_apply]
  have hD' : HasDerivAt (fun t : ℝ ↦ J (w+(t-t₀) • b j)) c t₀ := by
    have houter : HasFDerivAt (fun t : ℝ ↦ J (w+t • b j))
        (ContinuousLinearMap.toSpanSingleton ℝ c) (t₀-t₀) := by
      rw [sub_self]
      exact hD.hasFDerivAt
    have hshift : HasFDerivAt (fun t : ℝ ↦ t-t₀)
        (ContinuousLinearMap.id ℝ ℝ) t₀ :=
      (hasFDerivAt_id (𝕜 := ℝ) t₀).sub_const t₀
    have hcomp : HasFDerivAt (fun t : ℝ ↦ J (w+(t-t₀) • b j))
        ((ContinuousLinearMap.toSpanSingleton ℝ c).comp (ContinuousLinearMap.id ℝ ℝ)) t₀ :=
      HasFDerivAt.comp (f := fun t : ℝ ↦ t-t₀) (f' := ContinuousLinearMap.id ℝ ℝ)
        (g := fun s : ℝ ↦ J (w+s • b j)) (g' := ContinuousLinearMap.toSpanSingleton ℝ c)
        t₀ houter hshift
    rw [ContinuousLinearMap.comp_id] at hcomp
    rw [← ContinuousLinearMap.toSpanSingleton_apply_one ℝ c]
    exact hcomp.hasDerivAt
  have hGc (σ : Fin N) : (fderiv ℝ (G σ) (q₀,t₀)) (0,1) = c := by
    have hder : HasDerivAt (fun t : ℝ ↦ G σ (q₀,t)) c t₀ := by
      apply hD'.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
      rw [hMatch σ y₀ (.inl rfl) z₀ t ht,haxis]
    have hline : HasDerivAt (fun t : ℝ ↦ (q₀,t)) (0,1) t₀ :=
      (hasDerivAt_const t₀ q₀).prodMk (hasDerivAt_id t₀)
    have hcG : HasFDerivAt (G σ) (fderiv ℝ (G σ) (q₀,t₀)) (q₀,t₀) :=
      ((hG σ).differentiable (by exact_mod_cast Nat.succ_ne_zero n) (q₀,t₀)).hasFDerivAt
    have hp := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (q₀,t)) t₀ hcG hline
    exact hp.deriv.symm.trans hder.deriv
  have hIFT (σ : Fin N) :=
    exists_scalar_implicit_graph (by exact_mod_cast Nat.succ_ne_zero n) (G σ) Set.univ isOpen_univ
      q₀ t₀ (Set.mem_univ _) (hG σ).contDiffOn (by rw [hGc σ]; exact hc)
  choose B tiL tiR β hBopen hB₀ htBase _hGdom hβ₀ hβOld hβdiff hβeq hSigned _hβderiv using hIFT
  let CommonT := To ∩ ⋂ σ : Fin N, Set.Ioo (tiL σ) (tiR σ)
  have htOpen : IsOpen CommonT := isOpen_Ioo.inter (isOpen_iInter_of_finite (fun _ ↦ isOpen_Ioo))
  have htCommon : t₀ ∈ CommonT := ⟨ht₀,Set.mem_iInter.2 htBase⟩
  obtain ⟨tl,tr,ht₀',htsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (htOpen.mem_nhds htCommon)
  let T := Set.Ioo tl tr
  let Uσ (σ : Fin N) := B σ ∩ β σ ⁻¹' T
  let CommonB := (Yo ×ˢ (Set.univ : Set ℝ)) ∩ ⋂ σ : Fin N, Uσ σ
  have hUσ (σ : Fin N) : Uσ σ ∈ 𝓝 q₀ := by
    have hbmem := (hBopen σ).mem_nhds (hB₀ σ)
    refine Filter.inter_mem hbmem ?_
    have hAt := (hβdiff σ).continuousOn.continuousAt hbmem
    have hval : β σ q₀ ∈ T := by simpa only [hβ₀] using ht₀'
    exact hAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hval)
  have hCommonB : CommonB ∈ 𝓝 q₀ :=
    Filter.inter_mem
      ((isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioo)).prod isOpen_univ |>.mem_nhds
        ⟨hy₀,Set.mem_univ _⟩)
      (Filter.iInter_mem.2 hUσ)
  obtain ⟨yl,yr,zl,zr,hy₀',hz₀',hbsub⟩ := offTip_box_in_base_nhds y₀ z₀ CommonB hCommonB
  let Y' := offTipOpenHorizontal yl yr
  let Z' := Set.Ioo zl zr
  let D' (σ : Fin N) := D σ ∩ Y'
  have hY' : IsOpen Y' := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hyo : Y' ⊆ Yo := fun y hy ↦ (hbsub (show (y,z₀) ∈ Y' ×ˢ Z' from ⟨hy,hz₀'⟩)).1.1
  have hsubB (σ : Fin N) {q : Y × ℝ} (hq : q ∈ Y' ×ˢ Z') : q ∈ B σ ∧ β σ q ∈ T :=
    (Set.mem_iInter.mp (hbsub hq).2) σ
  have htσ (σ : Fin N) : T ⊆ Set.Ioo (tiL σ) (tiR σ) :=
    fun t ht ↦ (Set.mem_iInter.mp (htsub ht).2) σ
  have hβlevel (σ : Fin N) (q : Y × ℝ) (hq : q ∈ B σ) :
      β σ q ∈ Set.Ioo (tiL σ) (tiR σ) ∧ G σ (q,β σ q) = 1 :=
    ⟨hβOld σ q hq, ((hβeq σ q hq (β σ q) (hβOld σ q hq)).2 rfl).trans (hG₀ σ)⟩
  have hβsign (σ : Fin N) (p : (Y × ℝ) × ℝ) (hp : p ∈ B σ ×ˢ Set.Ioo (tiL σ) (tiR σ)) :
      0 < c * (fderiv ℝ (G σ) p) (0,1) := by
    simpa only [hGc σ] using hSigned σ p hp
  let P : OffTipFixedSectorPatch K b j v n :=
    { coordinates := C
      yl := yl
      yr := yr
      zl := zl
      zr := zr
      tl := tl
      tr := tr
      ylt := fun i ↦ (hy₀' i).1.trans (hy₀' i).2
      zlt := hz₀'.1.trans hz₀'.2
      tlt := ht₀'.1.trans ht₀'.2
      sectorsN := N
      sector := D'
      sector_measurable := fun σ ↦ (hDms σ).1.inter hY'.measurableSet
      sector_inside := fun _ ↦ Set.inter_subset_right
      sector_disjoint := fun σ τ hne ↦
        (hDdj σ τ hne).mono Set.inter_subset_left Set.inter_subset_left
      sector_covers := by
        intro y hy
        obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp (hDcovers (hyo hy))
        exact Set.mem_iUnion.mpr ⟨σ,⟨hσ,hy⟩⟩
      β := β
      β_smooth := fun σ ↦ (hβdiff σ).mono (fun _ h ↦ (hsubB σ h).1)
      β_inside := fun σ y z hy hz ↦ (hsubB σ ⟨hy,hz⟩).2
      increasing := decide (0<c)
      fiber := by
        intro σ y z t hy hz ht
        rw [hs.carrier_eq]
        change (J (F ((y,z),t)) ≤ 1 ↔ if decide (0<c) then t ≤ β σ (y,z) else β σ (y,z) ≤ t)
        rw [← hMatch σ y (.inr hy.1) z t (htsub ht).1]
        have hSmooth :
            ContDiffOn ℝ (n+1 : ℕ) (G σ) (B σ ×ˢ Set.Ioo (tiL σ) (tiR σ)) :=
          (hG σ).contDiffOn
        simpa only [decide_eq_true_eq] using
          offTip_signedGraph_sublevel n (G σ) (B σ) (hBopen σ)
            (tiL σ) (tiR σ) c 1 (β σ) hSmooth (hβlevel σ) (hβsign σ)
            (y,z) (hsubB σ ⟨hy.2,hz⟩).1 t (htσ σ ht) }
  refine ⟨j,c,P,hjv,hfree,hc,hD,?_⟩
  exact ⟨C.frame.symm w,⟨(fun i _ ↦ hy₀' i),hz₀',ht₀'⟩,C.frame.apply_symm_apply w⟩

end TuranConvex
