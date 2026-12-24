module

public import TuranConvex.CreasedTipGraphs
import all TuranConvex.CreasedTipGraphs
import all TuranConvex.CreasedSections
import all TuranConvex.Interface
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Physical Haar charts, smooth amplitudes and signed vertical fibers -/

public section
open Filter MeasureTheory
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- The actual chart with its fixed vertical axis, signed Euclidean horizontal
coordinates, and true normalized product Haar. -/
theorem creaseTipChart_affine_volume {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d)
    (p : Ambient d) (σ : CreaseSignPattern v) :
    ∃ E : (CreaseHorizontal v × ℝ) ≃L[ℝ] Ambient d,
      MeasurePreserving E volume volume ∧
      (∀ q : CreaseHorizontal v × ℝ, p + E q = creaseTipChart b v p σ q.1 q.2) ∧
      (∀ w : Ambient d,
        (∀ j : CreaseHorizontalIndex v,
          ((E.symm (w-p)).1) j =
            creaseOrthantSign (σ j) * inner ℝ (b j.1) (w-p)) ∧
        (E.symm (w-p)).2 = inner ℝ (b v) (w-p) ∧
        ‖(E.symm (w-p)).1‖ ≤ ‖w-p‖ ∧ |(E.symm (w-p)).2| ≤ ‖w-p‖) := by
  classical
  let J := CreaseHorizontalIndex v
  let f : J ⊕ Unit → Fin d := Sum.elim Subtype.val (fun _ ↦ v)
  have hfl (j : J) : f (.inl j) = j.1 := rfl
  have hfr (j : Unit) : f (.inr j) = v := rfl
  have hfi : Function.Injective f := by
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (Subtype.ext hij)
    · exact (i.2 hij).elim
    · exact (j.2 hij.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hfs : Function.Surjective f := by
    intro j
    by_cases hj : j = v
    · exact ⟨.inr (),hj.symm⟩
    · exact ⟨.inl ⟨j,hj⟩,rfl⟩
  let ei := Equiv.ofBijective f ⟨hfi,hfs⟩
  let rep : Ambient d ≃ᵐ EuclideanSpace ℝ (Fin d) := b.measurableEquiv
  let reprPi : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let perm : (Fin d → ℝ) ≃ᵐ (J ⊕ Unit → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ei.symm
  let split : (J ⊕ Unit → ℝ) ≃ᵐ (J → ℝ) × (Unit → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)
  let sgn (j : J) : ℝ ≃ᵐ ℝ :=
    if σ j then MeasurableEquiv.refl ℝ else (Homeomorph.neg ℝ).toMeasurableEquiv
  let signPi : (J → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrRight sgn
  let hor := signPi.trans (MeasurableEquiv.toLp 2 (J → ℝ))
  let ver := MeasurableEquiv.funUnique Unit ℝ
  let e := (((rep.trans reprPi).trans perm).trans split).trans (hor.prodCongr ver)
  have hp (g : Fin d → ℝ) (j : J ⊕ Unit) : perm g j = g (f j) := by
    have hh := MeasurableEquiv.piCongrLeft_apply_apply ei.symm
      (β := fun _ ↦ ℝ) g (ei j)
    change MeasurableEquiv.piCongrLeft (fun _ : J ⊕ Unit ↦ ℝ) ei.symm g j = g (ei j)
    simpa only [Equiv.symm_apply_apply] using hh
  have hs (j : J) (r : ℝ) : sgn j r = creaseOrthantSign (σ j) * r := by
    cases hσ : σ j <;> simp [sgn,creaseOrthantSign,hσ]
  have epH (x : Ambient d) (j : J) : (e x).1 j =
      creaseOrthantSign (σ j) * inner ℝ (b j.1) x := by
    change sgn j (perm (reprPi (rep x)) (.inl j)) = _
    rw [hs,hp,hfl]
    change creaseOrthantSign (σ j) * (b.repr x) j.1 = _
    rw [b.repr_apply_apply]
  have epV (x : Ambient d) : (e x).2 = inner ℝ (b v) x := by
    change perm (reprPi (rep x)) (.inr ()) = _
    rw [hp,hfr]
    change (b.repr x) v = _
    rw [b.repr_apply_apply]
  have mrep : MeasurePreserving rep volume volume := b.measurePreserving_measurableEquiv
  have mreprPi : MeasurePreserving reprPi volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  have mperm : MeasurePreserving perm volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) ei.symm
  have msplit : MeasurePreserving split volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)
  have msign (j : J) : MeasurePreserving (sgn j) volume volume := by
    cases hσ : σ j
    · change MeasurePreserving (sgn j) _ _
      simpa [sgn,hσ] using (Measure.measurePreserving_neg (volume : Measure ℝ))
    · have hsId : (sgn j : ℝ → ℝ) = id := by
        funext x
        change sgn j x = x
        rw [hs]
        simp [creaseOrthantSign,hσ]
      rw [hsId]
      exact MeasurePreserving.id (volume : Measure ℝ)
  have msignPi : MeasurePreserving signPi volume volume := volume_preserving_pi msign
  have mhor : MeasurePreserving hor volume volume :=
    (PiLp.volume_preserving_toLp J).comp msignPi
  have mver : MeasurePreserving ver volume volume := volume_preserving_funUnique Unit ℝ
  have me : MeasurePreserving e volume volume :=
    (mhor.prod mver).comp (msplit.comp (mperm.comp (mreprPi.comp mrep)))
  let eL : Ambient d ≃ₗ[ℝ] (CreaseHorizontal v × ℝ) :=
    { e.toEquiv with
      map_add' := by
        intro x y
        apply Prod.ext
        · ext j
          change (e (x+y)).1 j = (e x).1 j + (e y).1 j
          rw [epH,epH,epH,inner_add_right]
          ring
        · change (e (x+y)).2 = (e x).2 + (e y).2
          simp only [epV,inner_add_right]
      map_smul' := by
        intro r x
        apply Prod.ext
        · ext j
          change (e (r • x)).1 j = r * (e x).1 j
          rw [epH,epH,real_inner_smul_right]
          ring
        · change (e (r • x)).2 = r * (e x).2
          rw [epV,epV,real_inner_smul_right] }
  let E := eL.toContinuousLinearEquiv.symm
  have hSplit {G : Type} [AddCommMonoid G] (F : Fin d → G) :
      (∑ j : Fin d, F j) = (∑ j : J, F j.1) + F v := by
    calc
      _ = ∑ j : J ⊕ Unit, F (f j) := (ei.sum_comp F).symm
      _ = _ := by simp [Fintype.sum_sum_type,f]
  refine ⟨E,?_,?_,?_⟩
  · change MeasurePreserving e.symm volume volume
    exact me.symm
  · intro q
    have hEq : e (E q) = q := e.apply_symm_apply q
    have horE (j : J) : inner ℝ (b j.1) (E q) =
        creaseOrthantSign (σ j) * q.1 j := by
      have hh := congrArg (fun p0 : CreaseHorizontal v × ℝ ↦ p0.1 j) hEq
      change (e (E q)).1 j = q.1 j at hh
      rw [epH] at hh
      cases hσ : σ j
      · simp [creaseOrthantSign,hσ] at hh ⊢
        linarith only [hh]
      · simpa [creaseOrthantSign,hσ] using hh
    have verE : inner ℝ (b v) (E q) = q.2 := by
      have hh := congrArg Prod.snd hEq
      change (e (E q)).2 = q.2 at hh
      rwa [epV] at hh
    have heq : E q = (∑ j : J, (creaseOrthantSign (σ j) * q.1 j) • b j.1) + q.2 • b v := by
      calc
        E q = ∑ j : Fin d, inner ℝ (b j) (E q) • b j := (b.sum_repr' _).symm
        _ = _ := by rw [hSplit,verE]; simp_rw [horE]
    change p + E q = (p + (∑ j : J, (creaseOrthantSign (σ j) * q.1 j) • b j.1)) + q.2 • b v
    rw [heq]
    exact (add_assoc _ _ _).symm
  · intro w
    change (∀ j : J, (e (w-p)).1 j = _) ∧ (e (w-p)).2 = _ ∧
      ‖(e (w-p)).1‖ ≤ ‖w-p‖ ∧ |(e (w-p)).2| ≤ ‖w-p‖
    refine ⟨epH _,epV _,?_,?_⟩
    all_goals
      have hEnergy (x : Ambient d) : ‖(e x).1‖^2 + ((e x).2)^2 = ‖x‖^2 := by
        rw [← b.repr.norm_map x,PiLp.norm_sq_eq_of_L2 (fun _ : J ↦ ℝ),
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ),hSplit]
        simp only [epH,epV,b.repr_apply_apply,Real.norm_eq_abs,sq_abs]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        cases σ j <;> simp [creaseOrthantSign]
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by nlinarith only [hEnergy (w-p),sq_nonneg ((e (w-p)).2)])
    · exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
        (by rw [sq_abs]; nlinarith only [hEnergy (w-p),sq_nonneg ‖(e (w-p)).1‖])

/-- Coordinate walls in the actual horizontal Euclidean Haar have zero
measure. The empty-coordinate case is included. -/
theorem creaseHorizontal_ae_off_coordinate_walls {d : ℕ} (v : Fin d) :
    ∀ᵐ q : CreaseHorizontal v ∂volume, ∀ j : CreaseHorizontalIndex v, q j ≠ 0 := by
  have hPi : ∀ᵐ q : CreaseHorizontalIndex v → ℝ ∂volume,
      ∀ j : CreaseHorizontalIndex v, q j ≠ 0 := by
    exact Filter.eventually_all.mpr (fun j ↦
      Measure.ae_eval_ne (fun _ : CreaseHorizontalIndex v ↦ (volume : Measure ℝ)) j 0)
  exact (PiLp.volume_preserving_ofLp (CreaseHorizontalIndex v)).quasiMeasurePreserving.ae hPi
/-- The fixed spatial cutoff times the transverse phase in the actual
relative-height chart. The large vertical phase is deliberately separate. -/
noncomputable def creaseTipSpatialAmplitude {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (p : Ambient d)
    (σ : CreaseSignPattern v) (χ : Ambient d → ℝ) (u : Ambient d)
    (q : CreaseHorizontal v × ℝ) : ℂ :=
  let w := creaseTipChart b v p σ q.1 q.2
  (χ w : ℂ) * Complex.exp (-Complex.I * (inner ℝ w u : ℂ))

/-- Uniform ambient spatial derivative control for the actual compact cutoff
on a fixed physical transverse window. No estimate for graph derivatives or
leading Fourier coefficients is included. -/
theorem creaseTipSpatialAmplitude_bounds {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (p : Ambient d)
    (σ : CreaseSignPattern v) (χ : Ambient d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    let A := creaseTipSpatialAmplitude b v p σ χ
    let Q := fun q : CreaseHorizontal v × ℝ ↦ creaseTipChart b v p σ q.1 q.2
    ContDiff ℝ ∞ (fun z : Ambient d × (CreaseHorizontal v × ℝ) ↦ A z.1 z.2) ∧
    IsCompact (Q ⁻¹' tsupport χ) ∧
    (∀ u : Ambient d, tsupport (A u) ⊆ Q ⁻¹' tsupport χ) ∧
    (∀ u : Ambient d, A u (0,0) = (χ p : ℂ) * Complex.exp (-Complex.I * (inner ℝ p u : ℂ))) ∧
    ∀ n : ℕ, ∀ R : ℝ, 0 < R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ambient d, ‖u‖ ≤ R → ∀ q : CreaseHorizontal v × ℝ,
        ‖iteratedFDeriv ℝ n (A u) q‖ ≤ C := by
  classical
  let X := CreaseHorizontal v × ℝ
  let Q (q : X) := creaseTipChart b v p σ q.1 q.2
  let A := creaseTipSpatialAmplitude b v p σ χ
  let G : Ambient d × X → ℂ := fun z ↦ A z.1 z.2
  obtain ⟨E,_hm,hE,_hInv⟩ := creaseTipChart_affine_volume b v p σ
  have hQ : Q = fun q : X ↦ p + E q := funext fun q ↦ (hE q).symm
  have hQd : ContDiff ℝ ∞ Q := by
    rw [hQ]
    exact contDiff_const.add E.contDiff
  let H := E.toHomeomorph.trans (Homeomorph.addLeft p)
  have hHome : (H : X → Ambient d) = Q := funext hE
  have hC : IsCompact (Q ⁻¹' tsupport χ) := by
    rw [← hHome]
    exact H.isCompact_preimage.mpr hχc
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun z : Ambient d × X ↦ Q z.2) :=
      hQd.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun z : Ambient d × X ↦
        (inner ℝ (Q z.2) z.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (h1.inner ℝ (contDiff_fst : ContDiff ℝ ∞ (fun z : Ambient d × X ↦ z.1)))
    exact (Complex.ofRealCLM.contDiff.comp (hχ.comp h1)).mul
      ((contDiff_const.mul h2).cexp)
  have hSupport (u : Ambient d) : tsupport (A u) ⊆ Q ⁻¹' tsupport χ := by
    apply closure_minimal _ ((isClosed_tsupport χ).preimage hQd.continuous)
    intro q hq
    by_contra hn
    have hz : χ (Q q) = 0 := by
      by_contra hnz
      exact hn (subset_tsupport χ (Function.mem_support.mpr hnz))
    apply Function.mem_support.mp hq
    change (χ (Q q) : ℂ) * Complex.exp (-Complex.I * (inner ℝ (Q q) u : ℂ)) = 0
    rw [hz,Complex.ofReal_zero,zero_mul]
  have h0 : Q ((0,0) : X) = p := by
    rw [hQ]
    change p + E 0 = p
    rw [map_zero,add_zero]
  refine ⟨hG,hC,hSupport,?_,?_⟩
  · intro u
    change (χ (Q (0,0)) : ℂ) * Complex.exp (-Complex.I * (inner ℝ (Q (0,0)) u : ℂ)) = _
    rw [h0]
  · intro n R hR
    let B := Metric.closedBall (0 : Ambient d) (2*R) ×ˢ (Q ⁻¹' tsupport χ)
    have hBc : IsCompact B := (isCompact_closedBall _ _).prod hC
    let N (z : Ambient d × X) := ‖iteratedFDeriv ℝ n G z‖
    have hN : Continuous N := (hG.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨M,hM⟩ := hBc.bddAbove_image hN.continuousOn
    refine ⟨max M 0,le_max_right _ _,?_⟩
    intro u hu q
    by_cases hq : q ∈ Q ⁻¹' tsupport χ
    · have hu' : u ∈ Metric.closedBall (0 : Ambient d) (2*R) := by
        rw [Metric.mem_closedBall,dist_zero_right]
        linarith only [hu,hR]
      have hNbound : N (u,q) ≤ M := hM (Set.mem_image_of_mem N ⟨hu',hq⟩)
      let J := LinearIsometry.inr ℝ (Ambient d) X
      let Ju := J.toContinuousLinearMap
      let Gu : Ambient d × X → ℂ := fun z ↦ G ((u,0) + z)
      have hGu : ContDiff ℝ ∞ Gu :=
        hG.comp (contDiff_const.add contDiff_id)
      have hAu : A u = Gu ∘ Ju := by
        funext z
        change A u z = G ((u,0) + (0,z))
        simp [G]
      have hDer : iteratedFDeriv ℝ n (A u) q =
          (iteratedFDeriv ℝ n G (u,q)).compContinuousLinearMap (fun _ : Fin n ↦ Ju) := by
        rw [hAu,Ju.iteratedFDeriv_comp_right hGu q (by simp)]
        rw [show iteratedFDeriv ℝ n Gu (Ju q) = iteratedFDeriv ℝ n G (u,q) by
          rw [show Gu = fun z ↦ G ((u,0) + z) from rfl]
          rw [iteratedFDeriv_comp_add_left]
          change iteratedFDeriv ℝ n G ((u,0) + (0,q)) = _
          simp]
      rw [hDer]
      exact ((iteratedFDeriv ℝ n G (u,q)).norm_compContinuous_linearIsometry_le
        (fun _ : Fin n ↦ J)).trans (hNbound.trans (le_max_left _ _))
    · have hz : iteratedFDeriv ℝ n (A u) q = 0 := by
        by_contra hnz
        exact hq (hSupport u (support_iteratedFDeriv_subset n (Function.mem_support.mpr hnz)))
      rw [hz,norm_zero]
      exact le_max_right _ _

/-- Exact physical angular transform of the cut-off body near one genuine
upper tip, split by the actual signed orthants. It is not an asymptotic. -/
theorem creaseUpperTip_cutoff_fourier_signed_fibers {d : ℕ}
    (Φ : Ambient d → ℝ) (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (κ a : ℝ) (K : SymmetricBody d) (zUpper : Fin 3 → ℝ)
    (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (hg : CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g)
    (i : Fin 3) (χ : Ambient d → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hρδ : ρ ≤ δ)
    (hχs : tsupport χ ⊆ Metric.ball (creaseSectionPoint b v h a i (zUpper i)) ρ)
    (L : ℝ) (u : Ambient d) :
    let p := creaseSectionPoint b v h a i (zUpper i)
    let H := {q : CreaseHorizontal v | ∀ j : CreaseHorizontalIndex v, 0 ≤ q j}
    angularFourier (fun w ↦ bodyIndicator (K.1 : Set (Ambient d)) w * (χ w : ℂ)) (L • b v + u) =
      Complex.exp (-Complex.I * ((L * inner ℝ p (b v) : ℝ) : ℂ)) *
        ∑ σ : CreaseSignPattern v, ∫ q in H, ∫ t in Set.Iic (g i σ q),
          Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ)) *
            creaseTipSpatialAmplitude b v p σ χ u (q,t) := by
  classical
  let X := CreaseHorizontal v × ℝ
  let J := CreaseHorizontalIndex v
  let Signs := CreaseSignPattern v
  let p := creaseSectionPoint b v h a i (zUpper i)
  let H : Set (CreaseHorizontal v) := {q | ∀ j : J, 0 ≤ q j}
  let Kset := (K.1 : Set (Ambient d))
  let R := Metric.ball (0 : CreaseHorizontal v) r
  let ξ := L • b v + u
  let kphase (w : Ambient d) := Complex.exp (-Complex.I * (inner ℝ w ξ : ℂ))
  let raw (w : Ambient d) := kphase w * (bodyIndicator Kset w * (χ w : ℂ))
  let cy := Complex.exp (-Complex.I * ((L * inner ℝ p (b v) : ℝ) : ℂ))
  let tphase (t : ℝ) := Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
  choose E hEvol hEpoint hEinv using
    fun σ : Signs ↦ creaseTipChart_affine_volume b v p σ
  let Γ (σ : Signs) : X ≃ₜ Ambient d :=
    (E σ).toHomeomorph.trans (Homeomorph.addLeft p)
  have hΓ (σ : Signs) (q : X) : Γ σ q = creaseTipChart b v p σ q.1 q.2 :=
    hEpoint σ q
  have hmΓ (σ : Signs) : MeasurePreserving (Γ σ) volume volume :=
    (measurePreserving_add_left volume p).comp (hEvol σ)
  have hΓsub (σ : Signs) (q : X) : Γ σ q - p = E σ q := by
    change p + E σ q - p = _
    simp
  have hγInv (σ : Signs) (w : Ambient d) : (Γ σ).symm w = (E σ).symm (w-p) := by
    apply (E σ).injective
    rw [(E σ).apply_symm_apply,← hΓsub σ ((Γ σ).symm w),(Γ σ).apply_symm_apply]
  let sector (σ : Signs) : Set (Ambient d) :=
    {w | ∀ j : J, 0 ≤ creaseOrthantSign (σ j) * inner ℝ (b j.1) (w-p)}
  have hSec (σ : Signs) : MeasurableSet (sector σ) := by
    rw [show sector σ = ⋂ j : J, {w : Ambient d |
      0 ≤ creaseOrthantSign (σ j) * inner ℝ (b j.1) (w-p)} from by
        ext w
        simp [sector]]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const
      (measurable_const.mul (continuous_const.inner (continuous_id.sub continuous_const)).measurable)
  have hHH : MeasurableSet H := by
    rw [show H = ⋂ j : J, {q : CreaseHorizontal v | 0 ≤ q j} from by
      ext q
      simp [H]]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const
      (PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) j).measurable
  have hK : MeasurableSet Kset := K.1.isCompact.isClosed.measurableSet
  have hph : Continuous kphase := (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).cexp
  have hIntRaw : Integrable raw := by
    let f (w : Ambient d) := kphase w * (χ w : ℂ)
    have hfc : Continuous f := hph.mul (Complex.continuous_ofReal.comp hχ)
    have hfs : HasCompactSupport f := (hχc.comp_left Complex.ofReal_zero).mul_left
    refine ((hfc.integrable_of_hasCompactSupport hfs).indicator hK).congr ?_
    filter_upwards with w
    by_cases hw : w ∈ Kset <;> simp [f,raw,bodyIndicator,hw]
  have hZeroFree : ∀ᵐ w : Ambient d ∂volume, ∀ j : J, inner ℝ (b j.1) (w-p) ≠ 0 := by
    let σ : Signs := fun _ ↦ true
    have hP : ∀ᵐ q : X ∂volume, ∀ j : J, q.1 j ≠ 0 :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (CreaseHorizontal v)))
        (ν := (volume : Measure ℝ))).ae (creaseHorizontal_ae_off_coordinate_walls v)
    have hM :
        MeasurePreserving (Γ σ).toMeasurableEquiv volume volume := hmΓ σ
    filter_upwards [hM.symm.quasiMeasurePreserving.ae hP] with w hw j
    have hw' := hw j
    change ((Γ σ).symm w).1 j ≠ 0 at hw'
    rwa [hγInv,(hEinv σ w).1 j,show σ j = true from rfl,creaseOrthantSign,
      ite_eq_left rfl,one_mul] at hw'
  have hPart : raw =ᵐ[volume] fun w ↦ ∑ σ : Signs, (sector σ).indicator raw w := by
    filter_upwards [hZeroFree] with w hn
    let c (j : J) := inner ℝ (b j.1) (w-p)
    let σ₀ : Signs := fun j ↦ decide (0 ≤ c j)
    have hUnique (σ : Signs) : w ∈ sector σ ↔ σ = σ₀ := by
      constructor
      · intro hw
        funext j
        have hd : 0 ≤ creaseOrthantSign (σ j) * c j := hw j
        by_cases h : 0 ≤ c j
        · have hpos : 0 < c j := lt_of_le_of_ne h (hn j).symm
          cases hσ : σ j
          · simp [creaseOrthantSign,hσ] at hd
            linarith only [hpos,hd]
          · simp [σ₀,h]
        · have hneg : c j < 0 := lt_of_not_ge h
          cases hσ : σ j
          · simp [σ₀,h]
          · simp [creaseOrthantSign,hσ] at hd
            linarith only [hneg,hd]
      · intro h
        subst σ
        intro j
        change 0 ≤ creaseOrthantSign (σ₀ j) * c j
        by_cases hc : 0 ≤ c j
        · simp [σ₀,hc,creaseOrthantSign]
        · simp [σ₀,hc,creaseOrthantSign,le_of_lt (lt_of_not_ge hc)]
    simp only [Set.indicator_apply,hUnique,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hLin : angularFourier (fun w ↦ bodyIndicator Kset w * (χ w : ℂ)) ξ =
      ∑ σ : Signs, ∫ w, (sector σ).indicator raw w := by
    change (∫ w, raw w) = _
    rw [integral_congr_ae hPart]
    exact integral_finsetSum _ (fun σ _ ↦ hIntRaw.indicator (hSec σ))
  have hLocal (σ : Signs) (q : X) (hq : χ (Γ σ q) ≠ 0) :
      q.1 ∈ R ∧ q.2 ∈ Set.Ioo (-δ) δ := by
    have hs : Γ σ q ∈ Metric.ball p ρ :=
      hχs (subset_tsupport χ (Function.mem_support.mpr hq))
    have hdist0 : ‖Γ σ q - p‖ < ρ := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hs
    have hdist : ‖Γ σ q - p‖ < |ρ| := by simpa only [abs_of_pos hρ] using hdist0
    have hρδ' : |ρ| ≤ δ := by simpa only [abs_of_pos hρ] using hρδ
    have hq1 := (hEinv σ (Γ σ q)).2.2.1
    have hq2 := (hEinv σ (Γ σ q)).2.2.2
    have hqInv : (E σ).symm (Γ σ q - p) = q := by
      rw [hΓsub,(E σ).symm_apply_apply]
    rw [hqInv] at hq1 hq2
    exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact
        ((hq1.trans_lt hdist0).trans_le hρr)),
      abs_lt.mp ((hq2.trans_lt hdist).trans_le hρδ')⟩
  have hSecCoord (σ : Signs) (q : X) : Γ σ q ∈ sector σ ↔ q.1 ∈ H := by
    have hj (j : J) : q.1 j = creaseOrthantSign (σ j) *
        inner ℝ (b j.1) (Γ σ q - p) := by
      have hEq := (hEinv σ (Γ σ q)).1 j
      have hqInv : (E σ).symm (Γ σ q - p) = q := by
        rw [hΓsub,(E σ).symm_apply_apply]
      rwa [hqInv] at hEq
    simp only [sector,H,Set.mem_ofPred_eq,hj]
  have hPhase (σ : Signs) (q : X) :
      kphase (Γ σ q) = cy * tphase q.2 *
        Complex.exp (-Complex.I * (inner ℝ (Γ σ q) u : ℂ)) := by
    have hV := (hEinv σ (Γ σ q)).2.1
    have hqInv : (E σ).symm (Γ σ q - p) = q := by
      rw [hΓsub,(E σ).symm_apply_apply]
    rw [hqInv] at hV
    have hV' : inner ℝ (Γ σ q) (b v) = inner ℝ p (b v) + q.2 := by
      rw [inner_sub_right] at hV
      rw [real_inner_comm (b v) (Γ σ q),real_inner_comm (b v) p]
      linarith only [hV]
    unfold kphase ξ cy tphase
    rw [← Complex.exp_add,← Complex.exp_add,inner_add_right,real_inner_smul_right,hV']
    congr 1
    push_cast
    ring
  have hSectorIntegral (σ : Signs) :
      (∫ w, (sector σ).indicator raw w) =
      cy * ∫ q in H, ∫ t in Set.Iic (g i σ q), tphase t *
        creaseTipSpatialAmplitude b v p σ χ u (q,t) := by
    let gb : CreaseHorizontal v → ℝ := R.piecewise (g i σ) (fun _ ↦ 0)
    have hgb : Measurable gb := (hg.smooth i σ).continuousOn.measurable_piecewise
      continuousOn_const Metric.isOpen_ball.measurableSet
    let V : Set X := {q | q.1 ∈ H ∧ q.2 ≤ gb q.1}
    have hVmeas : MeasurableSet V :=
      (hHH.preimage measurable_fst).inter (measurableSet_le measurable_snd (hgb.comp measurable_fst))
    let amp (q : X) := tphase q.2 * creaseTipSpatialAmplitude b v p σ χ u q
    have hAmpE (q : X) : amp q = tphase q.2 * ((χ (Γ σ q) : ℂ) *
        Complex.exp (-Complex.I * (inner ℝ (Γ σ q) u : ℂ))) := by
      simp only [amp,creaseTipSpatialAmplitude,hΓ]
    have hAmpEq : amp = (fun q : X ↦ tphase q.2 * ((χ (Γ σ q) : ℂ) *
        Complex.exp (-Complex.I * (inner ℝ (Γ σ q) u : ℂ)))) := funext hAmpE
    have hAmpC : Continuous amp := by
      rw [hAmpEq]
      have he1 : Continuous (fun q : X ↦ tphase q.2) :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_snd))).cexp
      have he2 : Continuous (fun q : X ↦ (χ (Γ σ q) : ℂ)) :=
        Complex.continuous_ofReal.comp (hχ.comp (Γ σ).continuous)
      have he3 : Continuous (fun q : X ↦
          Complex.exp (-Complex.I * (inner ℝ (Γ σ q) u : ℂ))) :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((Γ σ).continuous.inner continuous_const))).cexp
      exact he1.mul (he2.mul he3)
    have hAmpS : HasCompactSupport amp := by
      rw [hAmpEq]
      have he : HasCompactSupport (fun q : X ↦ (χ (Γ σ q) : ℂ)) :=
        (hχc.comp_homeomorph (Γ σ)).comp_left Complex.ofReal_zero
      have h1 : HasCompactSupport (fun q : X ↦ (χ (Γ σ q) : ℂ) *
          Complex.exp (-Complex.I * (inner ℝ (Γ σ q) u : ℂ))) := he.mul_right
      exact h1.mul_left
    have hAInt : Integrable (V.indicator amp) :=
      (hAmpC.integrable_of_hasCompactSupport hAmpS).indicator hVmeas
    have hpoint (q : X) : (sector σ).indicator raw (Γ σ q) =
        cy * V.indicator amp q := by
      by_cases hz : χ (Γ σ q) = 0
      · by_cases hsec : Γ σ q ∈ sector σ <;>
          by_cases hve : q ∈ V <;> simp [raw,hsec,hve,hAmpE,hz]
      · have hLoc := hLocal σ q hz
        have hSub (hq : q.1 ∈ H) : Γ σ q ∈ Kset ↔ q.2 ≤ g i σ q.1 := by
          rw [hΓ]
          exact hg.physical_sublevel i σ q.1 q.2 hLoc.1 hq hLoc.2
        have hVq : q ∈ V ↔ q.1 ∈ H ∧ q.2 ≤ g i σ q.1 := by
          simp only [V,Set.mem_ofPred_eq,gb,Set.piecewise_eq_of_mem _ _ _ hLoc.1]
        by_cases hh : q.1 ∈ H
        · have hsec := (hSecCoord σ q).mpr hh
          by_cases ht : q.2 ≤ g i σ q.1
          · rw [Set.indicator_of_mem hsec,Set.indicator_of_mem (hVq.mpr ⟨hh,ht⟩)]
            change kphase (Γ σ q) * (bodyIndicator Kset (Γ σ q) * (χ (Γ σ q) : ℂ)) =
              cy * amp q
            rw [hPhase,hAmpE,bodyIndicator,Set.indicator_of_mem ((hSub hh).mpr ht),one_mul]
            ring
          · have hnK := mt (hSub hh).mp ht
            have hnV : q ∉ V := fun hv ↦ ht (hVq.mp hv).2
            simp [Set.indicator_of_mem hsec,hnV,raw,bodyIndicator,hnK]
        · have hnV : q ∉ V := fun hv ↦ hh (hVq.mp hv).1
          have hnSec : Γ σ q ∉ sector σ := mt (hSecCoord σ q).mp hh
          simp [hnSec,hnV]
    have hInner (q : CreaseHorizontal v) :
        (∫ t, V.indicator amp (q,t)) = H.indicator
          (fun y ↦ ∫ t in Set.Iic (g i σ y), amp (y,t)) q := by
      by_cases hq : q ∈ H
      · rw [Set.indicator_of_mem hq,← integral_indicator measurableSet_Iic]
        apply integral_congr_ae
        filter_upwards with t
        by_cases hz : χ (Γ σ (q,t)) = 0
        · by_cases hve : (q,t) ∈ V <;> by_cases ht : t ∈ Set.Iic (g i σ q) <;>
            simp [hve,ht,hAmpE,hz]
        · have hLoc := hLocal σ (q,t) hz
          have hh : ((q,t) : X) ∈ V ↔ t ∈ Set.Iic (g i σ q) := by
            change (q ∈ H ∧ t ≤ R.piecewise (g i σ) (fun _ ↦ 0) q) ↔ t ≤ g i σ q
            rw [R.piecewise_eq_of_mem _ _ hLoc.1,and_iff_right hq]
          by_cases ht : t ∈ Set.Iic (g i σ q)
          · rw [Set.indicator_of_mem (hh.mpr ht),Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem (mt hh.mp ht),Set.indicator_of_notMem ht]
      · rw [Set.indicator_of_notMem hq]
        have hz (t : ℝ) : V.indicator amp (q,t) = 0 := by
          apply Set.indicator_of_notMem
          intro hmem
          change q ∈ H ∧ t ≤ gb q at hmem
          exact hq hmem.1
        simp_rw [hz,integral_zero]
    calc
      _ = ∫ q : X, (sector σ).indicator raw (Γ σ q) :=
        ((hmΓ σ).integral_comp (Γ σ).measurableEmbedding _).symm
      _ = cy * ∫ q : X, V.indicator amp q := by simp_rw [hpoint,integral_const_mul]
      _ = _ := by
        change cy * (∫ q : X, V.indicator amp q ∂(volume.prod volume)) = _
        rw [integral_prod _ hAInt]
        simp only [hInner,integral_indicator hHH,amp]
  change angularFourier (fun w ↦ bodyIndicator Kset w * (χ w : ℂ)) ξ =
    cy * ∑ σ : Signs, ∫ q in H, ∫ t in Set.Iic (g i σ q), tphase t *
      creaseTipSpatialAmplitude b v p σ χ u (q,t)
  calc
    _ = ∑ σ : Signs, ∫ w, (sector σ).indicator raw w := hLin
    _ = ∑ σ : Signs, cy * (∫ q in H, ∫ t in Set.Iic (g i σ q), tphase t *
        creaseTipSpatialAmplitude b v p σ χ u (q,t)) :=
      Finset.sum_congr rfl (fun σ _ ↦ hSectorIntegral σ)
    _ = _ := (Finset.mul_sum _ _ _).symm

end TuranConvex
