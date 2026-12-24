module
public import TuranConvex.CreasedOffTipChart
public import TuranConvex.OffTipCutoffs
public import TuranConvex.OffTipInterior
import all TuranConvex.OffTipFixedSector
import all TuranConvex.CreasedSections
import all TuranConvex.StripPolynomialApproximation
import all TuranConvex.Interface

/-! # Uniform angular decay of the actual physical off-tip term -/

public section
open Filter MeasureTheory
open scoped BigOperators Pointwise RealInnerProductSpace Topology
namespace TuranConvex

/-- Physical rapid decay of a compact cutoff supported off all six tips.
The large frequency is L·b_v, and a single bound holds on the full fixed
R-window of the actual ambient Fourier transform. -/
theorem creased_offTip_fourier_decay {d M n : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections (symmetricStripPolynomial ell k ε) b v h κ a K zLower zUpper)
    (χ : Ambient d → ℝ) (hχ : ContDiff ℝ (n+1 : ℕ) χ) (hχc : HasCompactSupport χ)
    (hTip : ∀ i, creaseSectionPoint b v h a i (zLower i) ∉ tsupport χ ∧
      creaseSectionPoint b v h a i (zUpper i) ∉ tsupport χ)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ u : Ambient d, ‖u‖ ≤ R →
      ‖angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ))
        (L • b v + u)‖ ≤ C / L^n := by
  classical
  let Φ := symmetricStripPolynomial ell k ε
  let J := creaseLevel Φ b v h κ a
  let Kset : Set (Ambient d) := K.1
  let C := Kset ∩ tsupport χ
  have hC : IsCompact C := by
    change IsCompact (Kset ∩ tsupport χ)
    rw [Set.inter_comm]
    exact (show IsCompact (tsupport χ) from hχc).inter_right K.1.isCompact.isClosed
  have hΦ : Continuous Φ := (symmetricStripPolynomial_properties ell k hk ε hε).1.continuous
  have hcoord (i : Fin d) : Continuous (creaseCoordinate b i) :=
    continuous_const.inner continuous_id
  have hJ : Continuous J := by
    change Continuous (fun x ↦ Φ x + κ * ((∑ i ∈ Finset.univ.erase v, |creaseCoordinate b i x|) +
      max (|creaseCoordinate b h x|-a) 0))
    refine hΦ.add (continuous_const.mul ?_)
    exact (continuous_finsetSum _ (fun i _ ↦ (hcoord i).abs)).add
      ((((hcoord h).abs).sub continuous_const).max continuous_const)
  have patches (x : C) : ∃ U : Set (Ambient d), IsOpen U ∧ (x : Ambient d) ∈ U ∧
      (U ⊆ interior Kset ∨
        ∃ (j : Fin d) (P : OffTipFixedSectorPatch K b j v n), U = P.chartImage) := by
    by_cases hi : (x : Ambient d) ∈ interior Kset
    · exact ⟨interior Kset,isOpen_interior,hi,.inl (fun _ hx ↦ hx)⟩
    have hKx : (x : Ambient d) ∈ Kset := x.2.1
    have hJle : J x ≤ 1 := by
      change (x : Ambient d) ∈ (K.1 : Set (Ambient d)) at hKx
      rwa [hs.carrier_eq] at hKx
    have hjge : 1 ≤ J x := by
      apply le_of_not_gt
      intro hlt
      apply hi
      rw [mem_interior_iff_mem_nhds]
      refine Filter.mem_of_superset ((isOpen_Iio.preimage hJ).mem_nhds hlt) ?_
      intro y hy
      change y ∈ (K.1 : Set (Ambient d))
      rw [hs.carrier_eq]
      exact (show J y < 1 from hy).le
    have hJone : J x = 1 := le_antisymm hJle hjge
    have hne (i : Fin 3) :
        (x : Ambient d) ≠ creaseSectionPoint b v h a i (zLower i) ∧
          (x : Ambient d) ≠ creaseSectionPoint b v h a i (zUpper i) :=
      ⟨fun he ↦ (hTip i).1 (he ▸ x.2.2),fun he ↦ (hTip i).2 (he ▸ x.2.2)⟩
    obtain ⟨j,c,P,_hj,_hfree,_hc,_hd,hchart⟩ :=
      creased_exists_offTipFixedSectorPatch (n := n) ell k hk ε hε b v h κ a K
        zLower zUpper hs x hJone hne
    have hY : IsOpen (offTipOpenHorizontal P.yl P.yr) :=
      isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioo)
    have hOpen : IsOpen P.chartImage :=
      P.coordinates.frame.toHomeomorph.isOpenMap _
        (hY.prod (isOpen_Ioo.prod isOpen_Ioo))
    exact ⟨P.chartImage,hOpen,hchart,.inr ⟨j,P,rfl⟩⟩
  choose U hU hxU hcase using patches
  have hcover : C ⊆ ⋃ x : C, U x := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨N,p,ψ,hψ,hpart⟩ := offTip_finite_compact_partition (n := n) C hC U hU hcover
  let χi (i : Fin N) (x : Ambient d) : ℝ := χ x * ψ i x
  have hχid (i) : ContDiff ℝ (n+1 : ℕ) (χi i) := hχ.mul (hψ i).1
  have hχic (i) : HasCompactSupport (χi i) := (hψ i).2.1.mul_left
  have hχis (i) : tsupport (χi i) ⊆ U (p i) :=
    tsupport_mul_subset_right.trans (hψ i).2.2
  have term_decay (i : Fin N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ u : Ambient d, ‖u‖ ≤ R →
      ‖angularFourier (fun x ↦ bodyIndicator Kset x * (χi i x : ℂ)) (L • b v + u)‖
        ≤ C / L^n := by
    rcases hcase (p i) with hi | ⟨j,P,hU⟩
    · exact offTip_interior_patch_decay K b h v hs.horizontal_ne (χi i)
        (hχid i) (hχic i) ((hχis i).trans hi) R hR
    · exact offTip_fixedSector_patch_decay K b j v P (χi i) (hχid i) (hχic i)
        (by simpa only [hU] using hχis i) R hR
  choose D hD₀ hDecay using term_decay
  refine ⟨∑ i, D i,Finset.sum_nonneg (fun i _ ↦ hD₀ i),?_⟩
  intro L hL u hu
  let ξ := L • b v + u
  let f (i : Fin N) : Ambient d → ℂ := fun x ↦ bodyIndicator Kset x * (χi i x : ℂ)
  have hfEq : (fun x ↦ bodyIndicator Kset x * (χ x : ℂ)) =
      fun x ↦ ∑ i, f i x :=
    offTip_indicator_cutoff_partition Kset χ ψ hpart
  have hK : MeasurableSet Kset := K.1.isCompact.isClosed.measurableSet
  let phase : Ambient d → ℂ := fun x ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))
  have hphase : Continuous phase :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).cexp
  have hint (i : Fin N) : Integrable (fun x ↦ phase x * f i x) := by
    let g : Ambient d → ℂ := fun x ↦ phase x * (χi i x : ℂ)
    have hg₁ : Continuous g := hphase.mul (Complex.continuous_ofReal.comp (hχid i).continuous)
    have hg₂ : HasCompactSupport g := ((hχic i).comp_left Complex.ofReal_zero).mul_left
    refine ((hg₁.integrable_of_hasCompactSupport hg₂).indicator hK).congr ?_
    filter_upwards with x
    by_cases h : x ∈ Kset
    · simp [g,f,bodyIndicator,h]
    · simp [g,f,bodyIndicator,h]
  have hlin : angularFourier (fun x ↦ bodyIndicator Kset x * (χ x : ℂ)) ξ =
      ∑ i, angularFourier (f i) ξ := by
    rw [hfEq]
    simp only [angularFourier, Finset.mul_sum]
    exact integral_finsetSum Finset.univ (fun i _ ↦ hint i)
  change ‖angularFourier (fun x ↦ bodyIndicator Kset x * (χ x : ℂ)) ξ‖ ≤ _
  rw [hlin]
  calc
    _ ≤ ∑ i, ‖angularFourier (f i) ξ‖ := norm_sum_le _ _
    _ ≤ ∑ i, D i / L^n := Finset.sum_le_sum fun i _ ↦ hDecay i L hL u hu
    _ = _ := (Finset.sum_div _ _ _).symm

end TuranConvex
