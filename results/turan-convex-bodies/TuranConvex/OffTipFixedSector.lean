module
public import TuranConvex.Interface
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import TuranConvex.OffTipAnalytic
import all TuranConvex.Interface
import Mathlib.Tactic.Ring
/-! # Angular decay from an actual finite fixed-sector representation -/

public section
open MeasureTheory
open scoped Pointwise RealInnerProductSpace Topology
namespace TuranConvex

abbrev OffTipOther {d : ℕ} (j v : Fin d) := {i : Fin d // i ≠ j ∧ i ≠ v}
abbrev OffTipY {d : ℕ} (j v : Fin d) := OffTipOther j v → ℝ
abbrev OffTipParameters {d : ℕ} (j v : Fin d) := OffTipY j v × (ℝ × ℝ)

/-- Canonical physical coordinates p=(y,z,t), with t the chosen horizontal
coordinate and z the true distinguished vertical coordinate. -/
structure OffTipFrameCoordinates {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (j v : Fin d) where
  frame : OffTipParameters j v ≃L[ℝ] Ambient d
  volumePreserving : MeasurePreserving frame volume volume
  free_eq : ∀ p, inner ℝ (b j) (frame p) = p.2.2
  vertical_eq : ∀ p, inner ℝ (b v) (frame p) = p.2.1
  other_eq : ∀ p (i : OffTipOther j v), inner ℝ (b i.1) (frame p) = p.1 i

theorem offTip_exists_frame_coordinates {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (j v : Fin d) (hjv : j ≠ v) :
    Nonempty (OffTipFrameCoordinates b j v) := by
  classical
  let f : OffTipOther j v ⊕ Fin 2 → Fin d :=
    Sum.elim Subtype.val (fun i ↦ if i = 0 then v else j)
  have fl (i : OffTipOther j v) : f (.inl i) = i.1 := rfl
  have f0 : f (.inr 0) = v := by simp [f]
  have f1 : f (.inr 1) = j := by simp [f]
  have fi : Function.Injective f := by
    rintro (i | i) (k | k) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · fin_cases k
      · exact (i.2.2 ((fl i).symm.trans (h.trans f0))).elim
      · exact (i.2.1 ((fl i).symm.trans (h.trans f1))).elim
    · fin_cases i
      · exact (k.2.2 ((fl k).symm.trans (h.symm.trans f0))).elim
      · exact (k.2.1 ((fl k).symm.trans (h.symm.trans f1))).elim
    · fin_cases i <;> fin_cases k
      · rfl
      · exact (hjv ((f0.symm.trans (h.trans f1)).symm)).elim
      · exact (hjv (f1.symm.trans (h.trans f0))).elim
      · rfl
  have fs : Function.Surjective f := by
    intro i
    by_cases hij : i = j
    · exact ⟨.inr 1, f1.trans hij.symm⟩
    by_cases hiv : i = v
    · exact ⟨.inr 0, f0.trans hiv.symm⟩
    · exact ⟨.inl ⟨i, hij, hiv⟩, rfl⟩
  let ei := Equiv.ofBijective f ⟨fi, fs⟩
  let rep : Ambient d ≃ᵐ EuclideanSpace ℝ (Fin d) := b.measurableEquiv
  let reprPi : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let perm : (Fin d → ℝ) ≃ᵐ (OffTipOther j v ⊕ Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ei.symm
  let split : (OffTipOther j v ⊕ Fin 2 → ℝ) ≃ᵐ (OffTipY j v × (Fin 2 → ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)
  let pair : (OffTipY j v × (Fin 2 → ℝ)) ≃ᵐ OffTipParameters j v :=
    (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.finTwoArrow
  let e := (((rep.trans reprPi).trans perm).trans split).trans pair
  have perm_apply (g : Fin d → ℝ) (i : OffTipOther j v ⊕ Fin 2) :
      perm g i = g (ei i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply ei.symm
      (β := fun _ ↦ ℝ) g (ei i)
    simpa only [Equiv.symm_apply_apply] using h
  have ep (x : Ambient d) : e x =
      (fun i ↦ inner ℝ (b i.1) x, (inner ℝ (b v) x, inner ℝ (b j) x)) := by
    change ((fun i : OffTipOther j v ↦ perm (reprPi (rep x)) (.inl i)),
      (perm (reprPi (rep x)) (.inr 0), perm (reprPi (rep x)) (.inr 1))) = _
    simp only [perm_apply]
    change ((fun i : OffTipOther j v ↦ b.repr x (f (.inl i))),
      (b.repr x (f (.inr 0)), b.repr x (f (.inr 1)))) = _
    simp only [fl, f0, f1, b.repr_apply_apply]
  have mrep : MeasurePreserving rep volume volume := b.measurePreserving_measurableEquiv
  have mreprPi : MeasurePreserving reprPi volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  have mperm : MeasurePreserving perm volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) ei.symm
  have msplit : MeasurePreserving split volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)
  have mpair : MeasurePreserving pair volume volume :=
    (MeasurePreserving.id (volume : Measure (OffTipY j v))).prod
      (volume_preserving_finTwoArrow ℝ)
  have me : MeasurePreserving e volume volume :=
    mpair.comp (msplit.comp (mperm.comp (mreprPi.comp mrep)))
  let eLin : Ambient d ≃ₗ[ℝ] OffTipParameters j v :=
    { e.toEquiv with
      map_add' := by
        intro x y
        change e (x+y) = e x + e y
        simp only [ep, inner_add_right]
        rfl
      map_smul' := by
        intro a x
        change e (a • x) = a • e x
        simp only [ep, inner_smul_right]
        rfl }
  let frame := eLin.toContinuousLinearEquiv.symm
  have frameE (p : OffTipParameters j v) : frame p = e.symm p := rfl
  refine ⟨⟨frame, ?_, ?_, ?_, ?_⟩⟩
  · change MeasurePreserving e.symm volume volume
    exact me.symm
  · intro p
    rw [frameE]
    have hp := e.apply_symm_apply p
    rw [ep] at hp
    exact congrArg (fun q : OffTipParameters j v ↦ q.2.2) hp
  · intro p
    rw [frameE]
    have hp := e.apply_symm_apply p
    rw [ep] at hp
    exact congrArg (fun q : OffTipParameters j v ↦ q.2.1) hp
  · intro p i
    rw [frameE]
    have hp := e.apply_symm_apply p
    rw [ep] at hp
    exact congrArg (fun q : OffTipParameters j v ↦ q.1 i) hp


/-- A rectangular open base. Scalar product intervals, never the
strict partial order on function-valued data. -/
def offTipOpenHorizontal {d : ℕ} {j v : Fin d} (l r : OffTipY j v) :
    Set (OffTipY j v) :=
  Set.pi Set.univ (fun i ↦ Set.Ioo (l i) (r i))

/-- A local actual sublevel-set chart on a finite disjoint partition
of the other horizontal variables only. No Fourier estimate is a field. -/
structure OffTipFixedSectorPatch {d : ℕ}
    (K : SymmetricBody d) (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (j v : Fin d) (n : ℕ) where
  coordinates : OffTipFrameCoordinates b j v
  yl : OffTipY j v
  yr : OffTipY j v
  zl : ℝ
  zr : ℝ
  tl : ℝ
  tr : ℝ
  ylt : ∀ i, yl i < yr i
  zlt : zl < zr
  tlt : tl < tr
  sectorsN : ℕ
  sector : Fin sectorsN → Set (OffTipY j v)
  sector_measurable : ∀ σ, MeasurableSet (sector σ)
  sector_inside : ∀ σ, sector σ ⊆ offTipOpenHorizontal yl yr
  sector_disjoint : ∀ σ τ, σ ≠ τ → Disjoint (sector σ) (sector τ)
  sector_covers : offTipOpenHorizontal yl yr ⊆ ⋃ σ, sector σ
  β : Fin sectorsN → OffTipY j v × ℝ → ℝ
  β_smooth : ∀ σ, ContDiffOn ℝ (n+1 : ℕ) (β σ)
    (offTipOpenHorizontal yl yr ×ˢ Set.Ioo zl zr)
  β_inside : ∀ σ y z, y ∈ offTipOpenHorizontal yl yr → z ∈ Set.Ioo zl zr →
    β σ (y,z) ∈ Set.Ioo tl tr
  increasing : Bool
  fiber : ∀ σ y z t, y ∈ sector σ → z ∈ Set.Ioo zl zr → t ∈ Set.Ioo tl tr →
    (coordinates.frame (y,z,t) ∈ (K.1 : Set (Ambient d)) ↔
      if increasing then t ≤ β σ (y,z) else β σ (y,z) ≤ t)

/-- Physical chart image; the cutoff must have topological support strictly
inside it, not merely vanish pointwise at the box faces. -/
def OffTipFixedSectorPatch.chartImage {d n : ℕ}
    {K : SymmetricBody d} {b : OrthonormalBasis (Fin d) ℝ (Ambient d)}
    {ji vi : Fin d} (P : OffTipFixedSectorPatch K b ji vi n) : Set (Ambient d) :=
  P.coordinates.frame ''
    (offTipOpenHorizontal P.yl P.yr ×ˢ (Set.Ioo P.zl P.zr ×ˢ Set.Ioo P.tl P.tr))

/-- A true uniform bound after differentiating in the last variable only. The
function is jointly smooth, and the common z support is geometric, not an
a priori hypothesis about its derivative or Fourier decay. -/
private theorem offTip_uniform_vertical_decay {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (n : ℕ)
    (S : Set H) (hS : IsCompact S) (A : H × ℝ → ℂ)
    (hA : ContDiff ℝ (n+1 : ℕ) A) (a b : ℝ)
    (hzero : ∀ p z, z ∉ Set.Icc a b → A (p,z) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ L : ℝ, 0 < L →
      ‖∫ z : ℝ, Complex.exp (-Complex.I * ((L*z : ℝ) : ℂ)) * A (p,z)‖ ≤ C / L^n := by
  let U : ℝ →L[ℝ] H × ℝ := (0 : ℝ →L[ℝ] H).prod (ContinuousLinearMap.id ℝ ℝ)
  have hu (z : ℝ) : U z = (0,z) := rfl
  have hform (p : H) (z : ℝ) :
      iteratedDeriv n (fun w : ℝ ↦ A (p,w)) z =
        iteratedFDeriv ℝ n A (p,z) (fun _ ↦ (0,1)) := by
    let F : H × ℝ → ℂ := fun w ↦ A ((p,0)+w)
    have hF : ContDiff ℝ (n+1 : ℕ) F :=
      hA.comp (contDiff_const.add contDiff_id)
    have heq : (fun w : ℝ ↦ A (p,w)) = F ∘ U := by
      funext w
      simp only [Function.comp_apply, F, hu, Prod.add_def, add_zero, zero_add]
    rw [heq, iteratedDeriv_eq_iteratedFDeriv,
      U.iteratedFDeriv_comp_right hF z (by exact_mod_cast Nat.le_succ n)]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ n (fun w : H × ℝ ↦ A ((p,0)+w)) (U z)
        (fun _ ↦ U 1) = _
    rw [iteratedFDeriv_comp_add_left]
    simp only [hu, Prod.add_def, add_zero, zero_add]
  let J : H × ℝ → ℝ := fun p ↦ ‖iteratedFDeriv ℝ n A p‖
  have hJ : Continuous J :=
    (hA.continuous_iteratedFDeriv (m := n) (by exact_mod_cast Nat.le_succ n)).norm
  let Z := Set.Icc a b
  have hZ : IsCompact Z := isCompact_Icc
  have hZclosed : IsClosed Z := isClosed_Icc
  obtain ⟨M, hM⟩ := (hS.prod hZ).bddAbove_image hJ.continuousOn
  let M₀ := max 0 M
  let C := (volume : Measure ℝ).real Z * M₀
  have hC : 0 ≤ C :=
    mul_nonneg ENNReal.toReal_nonneg (le_max_left 0 M)
  refine ⟨C, hC, ?_⟩
  intro p hp L hL
  let B : ℝ → ℂ := fun w ↦ A (p,w)
  have hB' : ContDiff ℝ (n+1 : ℕ) B :=
    hA.comp (contDiff_const.prodMk contDiff_id)
  have hB : ContDiff ℝ n B := hB'.of_le (by exact_mod_cast Nat.le_succ n)
  have B_zero (z : ℝ) (hz : z ∉ Z) : B z = 0 := hzero p z hz
  have d_zero (z : ℝ) (hz : z ∉ Z) : iteratedDeriv n B z = 0 := by
    have hEq : B =ᶠ[𝓝 z] (0 : ℝ → ℂ) := by
      filter_upwards [hZclosed.isOpen_compl.mem_nhds hz] with w hw
      exact B_zero w hw
    rw [hEq.iteratedDeriv_eq n, iteratedDeriv_const_zero]
  have compact_of_zero (f : ℝ → ℂ) (hf : ∀ z, z ∉ Z → f z = 0) :
      HasCompactSupport f := by
    refine hZ.of_isClosed_subset (isClosed_tsupport f) (closure_minimal ?_ hZclosed)
    intro z hz
    by_contra h
    exact (Function.mem_support.mp hz) (hf z h)
  have hbcompact : HasCompactSupport B := compact_of_zero B B_zero
  have hdcompact : HasCompactSupport (iteratedDeriv n B) :=
    compact_of_zero _ d_zero
  have hdint : Integrable (fun z ↦ ‖iteratedDeriv n B z‖) :=
    ((hB.continuous_iteratedDeriv n le_rfl).integrable_of_hasCompactSupport hdcompact).norm
  have hdBound (z : ℝ) (hz : z ∈ Z) : ‖iteratedDeriv n B z‖ ≤ M₀ := by
    change ‖iteratedDeriv n (fun w : ℝ ↦ A (p,w)) z‖ ≤ M₀
    rw [hform]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n A (p,z)‖ *
          ∏ i : Fin n, ‖((0,1) : H × ℝ)‖ :=
        (iteratedFDeriv ℝ n A (p,z)).le_opNorm (fun _ ↦ (0,1))
      _ = J (p,z) := by
        have hv : ‖((0,1) : H × ℝ)‖ = 1 := by
          simp [Prod.norm_def]
        simp only [hv, Finset.prod_const_one, mul_one, J]
      _ ≤ M := hM (Set.mem_image_of_mem _ ⟨hp,hz⟩)
      _ ≤ M₀ := le_max_right _ _
  have hI : (∫ z : ℝ, ‖iteratedDeriv n B z‖) ≤ C := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Z) (fun z hz ↦ by simp only [d_zero z hz, norm_zero])]
    calc
      _ ≤ ∫ _z in Z, M₀ :=
        setIntegral_mono_on hdint.integrableOn
          (integrableOn_const hZ.measure_ne_top) measurableSet_Icc hdBound
      _ = C := by rw [setIntegral_const, smul_eq_mul]
  exact (offTip_interval_fourier_bound n B hB hbcompact L hL).trans
    (div_le_div_of_nonneg_right hI (by positivity))

/-- One actual physical patch; the large frequency is in its literal
vertical direction, with a single constant for the full fixed u ball. -/
theorem offTip_fixedSector_patch_decay {d n : ℕ} (K : SymmetricBody d)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (j v : Fin d)
    (P : OffTipFixedSectorPatch K b j v n) (χ : Ambient d → ℝ)
    (hχ : ContDiff ℝ (n+1 : ℕ) χ) (hχc : HasCompactSupport χ)
    (hχp : tsupport χ ⊆ P.chartImage) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ u : Ambient d, ‖u‖ ≤ R →
      ‖angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ))
        (L • b v + u)‖ ≤ C / L^n := by
  classical
  let frame := P.coordinates.frame
  let Y := OffTipY j v
  let Yo := offTipOpenHorizontal P.yl P.yr
  let Yc : Set Y := Set.pi Set.univ (fun i ↦ Set.Icc (P.yl i) (P.yr i))
  let Zo := Set.Ioo P.zl P.zr
  let Zc := Set.Icc P.zl P.zr
  let To := Set.Ioo P.tl P.tr
  let U : Set ((Ambient d × Y) × ℝ) := (Set.univ ×ˢ Yo) ×ˢ Zo
  let S : Set (Ambient d × Y) := Metric.closedBall 0 |R| ×ˢ Yc
  have hYo : IsOpen Yo := isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioo)
  have hU : IsOpen U := (isOpen_univ.prod hYo).prod isOpen_Ioo
  have hYc : IsCompact Yc := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS : IsCompact S := (isCompact_closedBall 0 |R|).prod hYc
  have hyc : Yo ⊆ Yc := by
    intro y hy i hi
    exact Set.Ioo_subset_Icc_self (hy i hi)
  have hchart (p : OffTipParameters j v) (hp : frame p ∈ tsupport χ) :
      p.1 ∈ Yo ∧ p.2.1 ∈ Zo ∧ p.2.2 ∈ To := by
    obtain ⟨q,hq,hqp⟩ := hχp hp
    exact (frame.injective hqp) ▸ hq
  have hcoord (y : Y) (z t : ℝ) (h : χ (frame (y,z,t)) ≠ 0) :
      y ∈ Yo ∧ z ∈ Zo ∧ t ∈ To :=
    hchart _ (subset_tsupport χ (Function.mem_support.mpr h))
  let π : Ambient d → Y × ℝ :=
    fun x ↦ ((frame.symm x).1, (frame.symm x).2.1)
  let D := π '' tsupport χ
  have hπ : Continuous π :=
    (continuous_fst.comp frame.symm.continuous).prodMk
      (continuous_fst.comp (continuous_snd.comp frame.symm.continuous))
  have hD : IsCompact D := (show IsCompact (tsupport χ) from hχc).image hπ
  have hDinside : D ⊆ Yo ×ˢ Zo := by
    rintro yz ⟨x,hx,rfl⟩
    have h := hchart (frame.symm x) (by simpa only [frame.apply_symm_apply] using hx)
    exact ⟨h.1,h.2.1⟩
  have hχzero (y : Y) (z t : ℝ) (h : (y,z) ∉ D) : χ (frame (y,z,t)) = 0 := by
    by_contra hn
    refine h ⟨frame (y,z,t), subset_tsupport χ (Function.mem_support.mpr hn), ?_⟩
    simp only [π, frame.symm_apply_apply]
  let κ : (((Ambient d × Y) × ℝ) × ℝ) → Ambient d :=
    fun q ↦ frame (q.1.1.2,q.1.2,q.2)
  let A : (((Ambient d × Y) × ℝ) × ℝ) → ℂ :=
    fun q ↦ Complex.exp (-Complex.I * (inner ℝ (κ q) q.1.1.1 : ℂ)) * (χ (κ q) : ℂ)
  have hκ : ContDiff ℝ (n+1 : ℕ) κ := by
    apply frame.toContinuousLinearMap.contDiff.comp
    exact ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have hu : ContDiff ℝ (n+1 : ℕ)
      (fun q : (((Ambient d × Y) × ℝ) × ℝ) ↦ q.1.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have hA : ContDiff ℝ (n+1 : ℕ) A :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hκ.inner ℝ hu))).cexp).mul
      (Complex.ofRealCLM.contDiff.comp (hχ.comp hκ))
  let B (σ : Fin P.sectorsN) (q : (Ambient d × Y) × ℝ) : ℂ :=
    if P.increasing then ∫ t in P.tl..P.β σ (q.1.2,q.2), A (q,t)
    else ∫ t in P.β σ (q.1.2,q.2)..P.tr, A (q,t)
  have hBzero (σ : Fin P.sectorsN) (q : (Ambient d × Y) × ℝ)
      (hq : (q.1.2,q.2) ∉ D) : B σ q = 0 := by
    have h0 (t : ℝ) : A (q,t) = 0 := by
      simp only [A, κ, hχzero _ _ t hq, Complex.ofReal_zero, mul_zero]
    simp only [B, h0, intervalIntegral.integral_zero, ite_self]
  have hB (σ : Fin P.sectorsN) : ContDiff ℝ (n+1 : ℕ) (B σ) := by
    have hβ : ContDiffOn ℝ (n+1 : ℕ) (fun q : (Ambient d × Y) × ℝ ↦
        P.β σ (q.1.2,q.2)) U :=
      (P.β_smooth σ).comp
        (((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
        (fun _ h ↦ ⟨h.1.2,h.2⟩)
    obtain ⟨hL,hR'⟩ := offTip_movingInterval_contDiffOn (n+1) U hU _ hβ
      A hA.contDiffOn P.tl P.tr
    have hBon : ContDiffOn ℝ (n+1 : ℕ) (B σ) U := by
      by_cases h : P.increasing
      · simpa only [B, ite_eq_left h] using hL
      · simpa only [B, ite_eq_right h] using hR'
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ U
    · exact hBon.contDiffAt (hU.mem_nhds hq)
    have hnot : (q.1.2,q.2) ∉ D := fun h ↦ hq ⟨⟨Set.mem_univ _,(hDinside h).1⟩,(hDinside h).2⟩
    have hopen : IsOpen {q : (Ambient d × Y) × ℝ | (q.1.2,q.2) ∉ D} :=
      hD.isClosed.isOpen_compl.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hnot] with w hw
    exact hBzero σ w hw
  have hBZ (σ : Fin P.sectorsN) (p : Ambient d × Y) (z : ℝ)
      (hz : z ∉ Zc) : B σ (p,z) = 0 :=
    hBzero σ (p,z) fun h ↦ hz (Set.Ioo_subset_Icc_self (hDinside h).2)
  choose M hM0 hM using fun σ ↦
    offTip_uniform_vertical_decay n S hS (B σ) (hB σ) P.zl P.zr (hBZ σ)
  have hsub (σ : Fin P.sectorsN) : P.sector σ ⊆ Yc := (P.sector_inside σ).trans hyc
  have hfinite (σ : Fin P.sectorsN) :
      (volume : Measure Y) (P.sector σ) ≠ ⊤ :=
    ((measure_mono (hsub σ)).trans_lt hYc.measure_lt_top).ne
  let C := ∑ σ : Fin P.sectorsN, (volume : Measure Y).real (P.sector σ) * M σ
  have hC : 0 ≤ C :=
    Finset.sum_nonneg (fun σ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM0 σ))
  refine ⟨C,hC,?_⟩
  intro L hL u huR
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let V : ℝ → ℂ := fun z ↦ Complex.exp (-Complex.I * ((L*z : ℝ) : ℂ))
  let ξ := L • b v + u
  let T : Ambient d → ℂ := fun x ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (χ x : ℂ)
  let f : Ambient d → ℂ := fun x ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
    (bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ))
  let F : OffTipParameters j v → ℂ := f ∘ frame
  have hT : Continuous T := by
    dsimp only [T]
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).cexp).mul
      (Complex.continuous_ofReal.comp hχ.continuous)
  have hTc : HasCompactSupport T :=
    HasCompactSupport.of_support_subset_isCompact hχc fun x hx ↦ by
      by_contra h
      have h0 : χ x = 0 :=
        not_not.mp (fun hn ↦ h (subset_tsupport χ (Function.mem_support.mpr hn)))
      exact (Function.mem_support.mp hx) (by simp only [T, h0, Complex.ofReal_zero, mul_zero])
  have hKmeas : MeasurableSet (K.1 : Set (Ambient d)) :=
    K.1.isCompact.isClosed.measurableSet
  have hf : Integrable f := by
    refine ((hT.integrable_of_hasCompactSupport hTc).indicator hKmeas).congr ?_
    filter_upwards with x
    by_cases hx : x ∈ (K.1 : Set (Ambient d))
    · simp [f, T, bodyIndicator, hx]
    · simp [f, T, bodyIndicator, hx]
  have hF : Integrable F := P.coordinates.volumePreserving.integrable_comp_of_integrable hf
  have phase (p : OffTipParameters j v) :
      Complex.exp (-Complex.I * (inner ℝ (frame p) ξ : ℂ)) =
        V p.2.1 * Complex.exp (-Complex.I * (inner ℝ (frame p) u : ℂ)) := by
    have he : inner ℝ (frame p) (b v) = p.2.1 := by
      rw [real_inner_comm]
      exact P.coordinates.vertical_eq p
    rw [show inner ℝ (frame p) ξ = L * p.2.1 + inner ℝ (frame p) u by
      rw [show ξ = L • b v + u from rfl, inner_add_right, inner_smul_right, he]]
    simp only [V, Complex.ofReal_add, mul_add, Complex.exp_add]
  have Ffactor (y : Y) (z t : ℝ) :
      F (y,z,t) = V z *
        (if frame (y,z,t) ∈ (K.1 : Set (Ambient d)) then A (((u,y),z),t) else 0) := by
    change f (frame (y,z,t)) = _
    dsimp only [f]
    rw [phase (y,z,t)]
    by_cases hk : frame (y,z,t) ∈ (K.1 : Set (Ambient d))
    · simp only [A, κ, bodyIndicator, Set.indicator_of_mem hk, one_mul, ite_eq_left hk, mul_assoc]
    · simp only [bodyIndicator, Set.indicator_of_notMem hk, zero_mul, mul_zero, ite_eq_right hk]
  have A0ofχ (y : Y) (z t : ℝ) (h : χ (frame (y,z,t)) = 0) :
      A (((u,y),z),t) = 0 := by
    simp only [A, κ, h, Complex.ofReal_zero, mul_zero]
  have tIntegral (σ : Fin P.sectorsN) (y : Y) (hys : y ∈ P.sector σ) (z : ℝ) :
      (∫ t : ℝ, F (y,z,t)) = V z * B σ ((u,y),z) := by
    by_cases hz : z ∈ Zo
    · obtain ⟨hβl,hβr⟩ := P.β_inside σ y z (P.sector_inside σ hys) hz
      have integrate (a b : ℝ) (hab : a ≤ b)
          (hg : ∀ t : ℝ, t ∈ To →
            (frame (y,z,t) ∈ (K.1 : Set (Ambient d)) ↔ t ∈ Set.Icc a b)) :
          (∫ t : ℝ, F (y,z,t)) = V z * (∫ t in a..b, A (((u,y),z),t)) := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
          ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        change F (y,z,t) = (Set.Icc a b).indicator (fun w ↦ V z * A (((u,y),z),w)) t
        rw [Ffactor]
        by_cases ht : t ∈ To
        · by_cases hn : t ∈ Set.Icc a b
          · simp only [ite_eq_left ((hg t ht).2 hn), Set.indicator_of_mem hn]
          · simp only [ite_eq_right (fun h ↦ hn ((hg t ht).1 h)), Set.indicator_of_notMem hn, mul_zero]
        · have hc : χ (frame (y,z,t)) = 0 :=
            not_not.mp (fun h ↦ ht (hcoord y z t h).2.2)
          by_cases hn : t ∈ Set.Icc a b
          · simp only [A0ofχ y z t hc, ite_self, mul_zero, Set.indicator_of_mem hn]
          · simp only [A0ofχ y z t hc, ite_self, mul_zero, Set.indicator_of_notMem hn]
      by_cases hi : P.increasing
      · simp only [B, ite_eq_left hi]
        refine integrate P.tl (P.β σ (y,z)) hβl.le (fun t ht ↦ ?_)
        have hg := P.fiber σ y z t hys hz ht
        simpa only [ite_eq_left hi, Set.mem_Icc, ht.1.le, true_and] using hg
      · simp only [B, ite_eq_right hi]
        refine integrate (P.β σ (y,z)) P.tr hβr.le (fun t ht ↦ ?_)
        have hg := P.fiber σ y z t hys hz ht
        simpa only [ite_eq_right hi, Set.mem_Icc, ht.2.le, and_true] using hg
    · have hr : B σ ((u,y),z) = 0 :=
        hBzero σ _ fun h ↦ hz (hDinside h).2
      have hl (t : ℝ) : F (y,z,t) = 0 := by
        have hχ0 : χ (frame (y,z,t)) = 0 :=
          not_not.mp (fun h ↦ hz (hcoord y z t h).2.1)
        simp only [Ffactor, A0ofχ y z t hχ0, ite_self, mul_zero]
      simp only [hl, hr, integral_zero, mul_zero]
  let J : Y → ℂ := fun y ↦ ∫ p : ℝ × ℝ, F (y,p)
  have hJ : Integrable J := hF.integral_prod_left
  have physical : angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ))
      (L • b v + u) = ∫ y : Y, J y := by
    change (∫ x, f x) = _
    rw [← P.coordinates.volumePreserving.integral_comp
      frame.toHomeomorph.measurableEmbedding f]
    exact integral_prod F hF
  have hsplit : (∫ y : Y, J y) =
      ∑ σ : Fin P.sectorsN, ∫ y in P.sector σ, J y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ σ, P.sector σ) ?_]
    · exact integral_iUnion_fintype P.sector_measurable
        (fun _ _ h ↦ P.sector_disjoint _ _ h) (fun _ ↦ hJ.integrableOn)
    · intro y hy
      have hyo : y ∉ Yo := fun g ↦ hy (P.sector_covers g)
      have hfzero (p : ℝ × ℝ) : F (y,p) = 0 := by
        have h0 : χ (frame (y,p)) = 0 := by
          by_contra h
          exact hyo (hcoord y p.1 p.2 h).1
        simp only [F, Function.comp_apply, f, h0, Complex.ofReal_zero, mul_zero]
      simp only [J, hfzero, integral_zero]
  have sector_estimate (σ : Fin P.sectorsN) :
      ‖∫ y in P.sector σ, J y‖ ≤
        ((volume : Measure Y).real (P.sector σ) * M σ) / L^n := by
    have hbound : ∀ᵐ y ∂(volume : Measure Y), y ∈ P.sector σ →
        ‖J y‖ ≤ M σ / L^n := by
      filter_upwards [hF.prod_right_ae] with y hint hy
      have hJy : J y = ∫ z : ℝ, V z * B σ ((u,y),z) := by
        calc
          J y = ∫ z : ℝ, ∫ t : ℝ, F (y,z,t) :=
            integral_prod (fun p : ℝ × ℝ ↦ F (y,p)) hint
          _ = _ := integral_congr_ae
            (Filter.Eventually.of_forall fun z ↦ tIntegral σ y hy z)
      have hmem : (u,y) ∈ S :=
        ⟨by simpa only [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR] using huR, hsub σ hy⟩
      rw [hJy]
      exact hM σ (u,y) hmem L hL0
    calc
      _ ≤ ∫ y in P.sector σ, ‖J y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y in P.sector σ, M σ / L^n :=
        setIntegral_mono_on_ae hJ.norm.integrableOn
          (integrableOn_const (hfinite σ)) (P.sector_measurable σ) hbound
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_div_assoc]
  rw [physical, hsplit]
  calc
    _ ≤ ∑ σ : Fin P.sectorsN, ‖∫ y in P.sector σ, J y‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Fin P.sectorsN, ((volume : Measure Y).real (P.sector σ) * M σ) / L^n :=
      Finset.sum_le_sum fun σ _ ↦ sector_estimate σ
    _ = C / L^n := (Finset.sum_div _ _ _).symm

end TuranConvex
