module
public import TuranConvex.CoordinateSplineCorrection
import all TuranConvex.CoordinateSplineCorrection
import all TuranConvex.Interface
import all TuranConvex.ShiftedCorrection
/-! # One compact spline correction for all translated frequencies -/

public section
open MeasureTheory
open scoped BigOperators Laplacian
namespace TuranConvex

theorem exists_uniform_coordinateSplineCorrection_properties {d : ℕ}
    (U : Set (Ambient d)) (hU : IsOpen U) (h0 : 0 ∈ U)
    (q : Ambient d →₀ ℂ) (hq : (↑q.support : Set (Ambient d)) ⊆ U)
    (hmean : 0 < (q 0).re) :
    ∃ (h δ : ℝ), 0 < h ∧ 0 < δ ∧
      δ * (1 + 3 * (d : ℝ) / (4 * h ^ 2)) < (q 0).re ∧
      ∀ ω : Ambient d,
        let g := coordinateSplineCorrection h δ ω q
        let ψ0 := coordinateSplineWindow (d := d) h 0
        Continuous g ∧ HasCompactSupport g ∧ Integrable g ∧ tsupport g ⊆ U ∧
        g 0 = ((δ * ψ0 * (1 + 3 * (d : ℝ) / (4 * h ^ 2)) : ℝ) : ℂ)
          - q 0 * (ψ0 : ℂ) ∧
        (g 0).re = ψ0 * (δ * (1 + 3 * (d : ℝ) / (4 * h ^ 2)) - (q 0).re) ∧
        (g 0).re < 0 ∧
        ∀ ξ : Ambient d, angularFourier g ξ =
          (coordinateSplineSpectrum h (ξ-ω) : ℂ) *
            ((δ * (1 + ‖ξ-ω‖ ^ 2) : ℝ) -
              ∑ v ∈ q.support, q v * Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ))) := by
  classical
  obtain ⟨h,hh,hclear,havoid⟩ := exists_coordinateSpline_clearance U hU h0 q hq
  let ψ := coordinateSplineWindow (d:=d) h
  let D := coordinateSplineLaplacian (d:=d) h
  let W := coordinateSplineSpectrum (d:=d) h
  let R : ℝ := 1 + 3*(d:ℝ)/(4*h^2)
  have hR : 0<R := by unfold R; positivity
  let δ := (q 0).re/(2*R)
  have hδ : 0<δ := by unfold δ; positivity
  have hδR : δ*R<(q 0).re := by
    have he : δ*R=(q 0).re/2 := by unfold δ; field_simp [hR.ne']
    rw [he]
    linarith
  obtain ⟨hcψ,_,hcD,hψS,hDS,hiψ,hiD,hψ0,hD0⟩ :=
    coordinateSplineWindow_properties (d:=d) h hh
  have hψp : 0<ψ 0 := by change 0 < coordinateSplineWindow h (0 : Ambient d); rw [hψ0]; positivity
  refine ⟨h,δ,hh,hδ,hδR,?_⟩
  intro ω
  let f : Ambient d → ℂ := fun x => (ψ x:ℂ)
  let k : Ambient d → ℂ := fun x => ((ψ x-D x:ℝ):ℂ)
  let m : Ambient d → ℂ := fun x => Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*f x
  let a : Ambient d → ℂ := fun x => (δ:ℂ)*
    (Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*k x)
  let b (v : Ambient d) (x : Ambient d) : ℂ := q v*m (x-v)
  let g := coordinateSplineCorrection h δ ω q
  have hdecomp : g = fun x => a x-∑ v ∈ q.support, b v x := by
    funext x
    unfold g coordinateSplineCorrection a b m k f ψ D
    simp [real_inner_comm,mul_assoc]
  have hfc : Continuous f := Complex.continuous_ofReal.comp hcψ.continuous
  have hkc : Continuous k := Complex.continuous_ofReal.comp (hcψ.continuous.sub hcD)
  have hap : Continuous a := continuous_const.mul ((by fun_prop : Continuous
    (fun x : Ambient d => Complex.exp (Complex.I*(inner ℝ x ω:ℂ)))).mul hkc)
  have hmc : Continuous m := (by fun_prop : Continuous
    (fun x : Ambient d => Complex.exp (Complex.I*(inner ℝ x ω:ℂ)))).mul hfc
  have hgc : Continuous g := by
    rw [hdecomp]
    exact hap.sub (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (hmc.comp (continuous_id.sub continuous_const)))
  have hia : Integrable a := (correction_phase_pos_integrable (hiψ.sub hiD).ofReal ω).const_mul _
  have hib (v : Ambient d) : Integrable (b v) := by
    refine (correction_translated_integrable hiψ.ofReal ω v (q v)).congr ?_
    filter_upwards with x
    change q v * Complex.exp (Complex.I * (inner ℝ (x-v) ω : ℂ)) * (coordinateSplineWindow h (x-v) : ℂ) = _
    unfold b m f ψ
    ring
  have hig : Integrable g := by rw [hdecomp]; exact hia.sub (integrable_finsetSum _ fun v _ => hib v)
  let S := insert (0:Ambient d) q.support
  let C : Set (Ambient d) := ⋃ v ∈ S, (fun x : Ambient d => v+x) '' coordinateSplineBox h
  have hBox : IsCompact (coordinateSplineBox (d:=d) h) := by
    rw [show coordinateSplineBox (d:=d) h =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.pi Set.univ fun _ : Fin d => Set.Icc (-4*h) (4*h)) by
        ext x
        simp [coordinateSplineBox,abs_le,Pi.le_def,forall_and,EuclideanSpace.equiv]]
    exact ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage).mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hC : IsCompact C := S.isCompact_biUnion fun v _ =>
    hBox.image (continuous_const.add continuous_id)
  have hCU : C ⊆ U := by
    intro x hx
    obtain ⟨v,hv,hvx⟩ := Set.mem_iUnion₂.mp hx
    exact hclear v (by simpa [S] using hv) hvx
  have hz {F : Ambient d → ℝ} {x : Ambient d} (hFS : tsupport F ⊆ coordinateSplineBox h)
      (hx : x∉coordinateSplineBox h) : F x=0 :=
    Function.notMem_support.mp fun hm => hx (hFS (subset_tsupport F hm))
  have hgS : tsupport g ⊆ C := by
    apply closure_minimal _ hC.isClosed
    apply Function.support_subset_iff'.mpr
    intro x hx
    have hnot (v : Ambient d) (hv : v∈S) : x-v∉coordinateSplineBox h := fun hxv =>
      hx (Set.mem_iUnion₂.mpr ⟨v,hv,⟨x-v,hxv,by abel⟩⟩)
    have hx0 : x∉coordinateSplineBox h := by simpa using hnot 0 (Finset.mem_insert_self _ _)
    rw [hdecomp]
    change a x - (∑ v ∈ q.support, b v x) = 0
    have ha0 : a x = 0 := by unfold a k ψ D; simp [hz hψS hx0,hz hDS hx0]
    have hs : (∑ v ∈ q.support, b v x)=0 := Finset.sum_eq_zero fun v hv => by
      unfold b m f ψ
      simp [hz hψS (hnot v (Finset.mem_insert_of_mem hv))]
    rw [ha0,hs,sub_self]
  have hsum : (∑ v ∈ q.support, b v 0) = q 0 * (ψ 0:ℂ) := by
    rw [Finset.sum_eq_single (0:Ambient d)]
    · simp [b,m,f]
    · intro v hv hv0
      have hn : 0-v∉coordinateSplineBox h := fun he =>
        havoid v hv hv0 ⟨0-v,he,by abel⟩
      unfold b m f ψ
      rw [hz hψS hn]
      simp
    · intro hv
      unfold b
      rw [Finsupp.notMem_support_iff.mp hv,zero_mul]
  have hgComplex : g 0 =
      ((δ*ψ 0*R : ℝ) : ℂ) - q 0 * (ψ 0:ℂ) := by
    rw [hdecomp]
    change a 0 - (∑ v ∈ q.support, b v 0) = _
    rw [hsum]
    have he : a 0 = ((δ*(ψ 0-D 0):ℝ):ℂ) := by simp [a,k]
    rw [he]
    have hd0 : D 0 = -ψ 0 * (3 * (d : ℝ) / (4 * h^2)) := hD0
    rw [hd0]
    congr 1
    unfold R
    push_cast
    ring
  have hg0 : (g 0).re = ψ 0 * (δ*R-(q 0).re) := by
    rw [hdecomp]
    change (a 0 - (∑ v ∈ q.support, b v 0)).re = _
    rw [hsum]
    have he : a 0 = ((δ*(ψ 0-D 0):ℝ):ℂ) := by simp [a,k]
    rw [he]
    change (δ*(ψ 0-D 0):(ℝ)) - (q 0*(ψ 0:ℂ)).re = _
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    change δ*(ψ 0-coordinateSplineLaplacian h 0) - (q 0).re*ψ 0 = _
    rw [hD0]
    unfold R ψ
    ring
  refine ⟨hgc,hC.of_isClosed_subset (isClosed_tsupport _) hgS,hig,hgS.trans hCU,
    hgComplex,hg0,hg0.trans_lt (mul_neg_of_pos_of_neg hψp (sub_neg.mpr hδR)),?_⟩
  intro ξ
  change angularFourier g ξ = _
  have HF := coordinateSplineWindow_fourier h hh (ξ-ω)
  rw [hdecomp,correction_fourier_sub hia (integrable_finsetSum _ fun v _ => hib v),
    correction_fourier_sum _ (fun v _ => hib v)]
  change angularFourier (fun x => (δ:ℂ)*(Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*k x)) ξ -
    (∑ v ∈ q.support, angularFourier (fun x => q v*m (x-v)) ξ) = _
  simp_rw [correction_fourier_const_mul, angularFourier_translation]
  change (δ:ℂ)*angularFourier (fun x => Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*k x) ξ -
    (∑ v ∈ q.support, q v*(Complex.exp (-Complex.I*(inner ℝ v ξ:ℂ))*
      angularFourier (fun x => Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*f x) ξ)) = _
  simp_rw [angularFourier_modulation]
  change (δ:ℂ)*angularFourier k (ξ-ω) -
    (∑ v ∈ q.support, q v*(Complex.exp (-Complex.I*(inner ℝ v ξ:ℂ))*angularFourier f (ξ-ω))) = _
  have Hk : angularFourier k (ξ-ω) = (((1+‖ξ-ω‖^2)*W (ξ-ω):ℝ):ℂ) := HF.2.2.2
  have Hf : angularFourier f (ξ-ω) = (W (ξ-ω):ℂ) := HF.2.1
  rw [Hk,Hf]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  change _ = (W (ξ-ω):ℂ)*(((δ*(1+‖ξ-ω‖^2):ℝ):ℂ)-
    ∑ v ∈ q.support, q v*Complex.exp (-Complex.I*(inner ℝ v ξ:ℂ)))
  push_cast
  ring
end TuranConvex
