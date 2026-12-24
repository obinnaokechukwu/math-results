module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Abel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

/-! # Most convex bodies are not Turán domains
The published statement interface repeats the exact mathematical definitions of the
verified library under a separate API namespace. The Solution connects these statements
to the original named mathematical proofs by checked typed transport.
-/

namespace TuranPublished
open MeasureTheory
open scoped ComplexOrder
/-- The Euclidean ambient space of the specified dimension. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Full-dimensional origin-symmetric convex bodies with their inherited
Hausdorff metric from Mathlib's compact convex body type. -/
abbrev SymmetricBody (d : ℕ) :=
  {K : ConvexBody (Ambient d) //
    (∀ x ∈ K, -x ∈ K) ∧ (interior (K : Set (Ambient d))).Nonempty}

/-- Positivity of every Gram matrix for finite lists (repetitions allowed). -/
@[expose] def PositiveDefinite {d : ℕ} (f : Ambient d → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ambient d),
    (Matrix.of (fun i j ↦ f (x i - x j))).PosSemidef

attribute [-instance] instCommCStarAlgebraComplex in
/-- Normalized continuous positive definite test with closed support in the requested set. -/
@[expose] def Admissible {d : ℕ} (U : Set (Ambient d)) (f : Ambient d → ℂ) : Prop :=
  Continuous f ∧ PositiveDefinite f ∧ f 0 = 1 ∧ tsupport f ⊆ U

/-- A named finite-dimensionality witness keeps the canonical Euclidean volume's
elaborated dependency identical in independent declaration interfaces. -/
theorem ambient_moduleFinite (d : ℕ) : Module.Finite ℝ (Ambient d) := inferInstance

theorem ambient_borelSpace (d : ℕ) : BorelSpace (Ambient d) := inferInstance

theorem four_atLeastTwo : Nat.AtLeastTwo 4 := inferInstance
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped ComplexOrder
attribute [local instance 2000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo
/-- Integrals of admissible tests, taking the real part of their Bochner integral. -/
@[expose] def ObjectiveValues {d : ℕ} (U : Set (Ambient d)) : Set ℝ :=
  {r | ∃ f : Ambient d → ℂ, Admissible U f ∧ r = (∫ x, f x).re}

/-- Real Turán objective, used for the paper's compact, nondegenerate domains. -/
@[expose] noncomputable def turanConstant {d : ℕ} (U : Set (Ambient d)) : ℝ :=
  sSup (ObjectiveValues U)
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped ComplexOrder
attribute [local instance 2000] four_atLeastTwo
/-- The coefficient of the square in the scalar polar penalty. -/
@[expose] noncomputable def polarPenaltyCoefficient (d : ℕ) : ℝ :=
  (d : ℝ) * ((d : ℝ) + 4) / 4

/-- The real cost corresponding to a trial odd moment, before minimization. -/
@[expose] noncomputable def polarPenaltyCost (d : ℕ) (s y : ℝ) : ℝ :=
  polarPenaltyCoefficient d * (s + y) ^ 2 + (d : ℝ) * y

/-- The infimum of the polar penalty costs over nonnegative odd moments. -/
@[expose] noncomputable def polarPenalty (d : ℕ) (s : ℝ) : ℝ :=
  sInf (polarPenaltyCost d s '' Set.Ici 0)
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped ComplexOrder
theorem six_atLeastTwo : Nat.AtLeastTwo 6 := inferInstance

theorem twelve_atLeastTwo : Nat.AtLeastTwo 12 := inferInstance

theorem three_atLeastTwo : Nat.AtLeastTwo 3 := inferInstance

theorem two_atLeastTwo : Nat.AtLeastTwo 2 := inferInstance
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped ComplexOrder Matrix RealInnerProductSpace
theorem planeModuleFinite : Module.Finite ℝ (Ambient 2) := ambient_moduleFinite 2

theorem planeBorelSpace : BorelSpace (Ambient 2) := ambient_borelSpace 2

theorem planeIndexNeZero : NeZero (1+1 : ℕ) := inferInstance

theorem planeIndexAtLeastTwo : Nat.AtLeastTwo (1+1) := inferInstance
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped ComplexOrder Matrix RealInnerProductSpace
attribute [local instance 2000] four_atLeastTwo two_atLeastTwo
attribute [local instance 3000] planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- The actual star body given by the inequality in the main manuscript. -/
@[expose] def planarStarBody : Set (Ambient 2) :=
  {p | |p 1| + (p 0)^2 + |p 0| + max 0 (|p 0| - 1/4) ≤ 1}
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped ComplexOrder Matrix RealInnerProductSpace FourierTransform
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- The paper's unnormalized physical Fourier transform with angular frequency. -/
@[expose] noncomputable def angularFourier {d : ℕ} (f : Ambient d → ℂ) (ξ : Ambient d) : ℂ :=
  ∫ x : Ambient d, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x
end TuranPublished

namespace TuranPublished
open MeasureTheory Filter
open scoped ComplexOrder Matrix RealInnerProductSpace FourierTransform Laplacian Pointwise Topology Convolution ENNReal
/-- Named canonical scalar-tower witness for normalized Haar measures. -/
theorem ennrealMeasureScalarTower : IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ := inferInstance
end TuranPublished

namespace TuranPublished
open MeasureTheory Filter
open scoped ComplexOrder Matrix RealInnerProductSpace FourierTransform Laplacian Pointwise Topology Convolution ENNReal
attribute [local instance 2000] ambient_moduleFinite ambient_borelSpace
/-- The closed Euclidean unit ball used in the physical moment identities. -/
@[expose] noncomputable def polarUnitBall (d : ℕ) : Set (Ambient d) :=
  Metric.closedBall 0 1

/-- The actual unit-sphere subtype for Euclidean angular integration. -/
abbrev polarUnitSphere (d : ℕ) :=
  ↥(Metric.sphere (0 : Ambient d) 1)

/-- The real Haar volume of the Euclidean unit ball. -/
@[expose] noncomputable def polarUnitBallVolume (d : ℕ) : ℝ :=
  (volume : Measure (Ambient d)).real (polarUnitBall d)

/-- Haar-induced spherical measure divided by its total mass. -/
@[expose] noncomputable def unitSphereHaarProb (d : ℕ) : Measure (polarUnitSphere d) :=
  let σ := (volume : Measure (Ambient d)).toSphere
  @SMul.smul ℝ≥0∞ (Measure (polarUnitSphere d))
    (@MeasureTheory.Measure.instSMul (polarUnitSphere d) ℝ≥0∞ _ _ ennrealMeasureScalarTower)
    (σ Set.univ)⁻¹ σ

/-- The positively oriented ray weight of the manuscript, dω = h⁻ᵈ dσ. -/
@[expose] noncomputable def polarRayWeight {d : ℕ} (h : polarUnitSphere d → ℝ) :
    Measure (polarUnitSphere d) :=
  (unitSphereHaarProb d).withDensity (fun θ ↦ ENNReal.ofReal (((h θ)^d)⁻¹))

/-- The body's support function is the supremum of the actual linear
functional over the compact convex body. -/
@[expose] noncomputable def convexBodySupport {d : ℕ} (K : SymmetricBody d) (y : Ambient d) : ℝ :=
  sSup ((fun x : Ambient d ↦ inner ℝ x y) '' (K.val : Set (Ambient d)))

/-- The manuscript's Euclidean polar body, with its actual support sublevel. -/
@[expose] noncomputable def euclideanPolarBody {d : ℕ} (K : SymmetricBody d) : Set (Ambient d) :=
  {y | convexBodySupport K y ≤ 1}
end TuranPublished

namespace TuranPublished
open MeasureTheory Filter
open scoped ComplexOrder Matrix RealInnerProductSpace FourierTransform Laplacian Pointwise Topology Convolution ENNReal
attribute [local instance 2000] ambient_moduleFinite ambient_borelSpace two_atLeastTwo
/-- The real quadratic form in ambient Euclidean coordinates, with no positivity restriction. -/
@[expose] noncomputable def polarQuadratic {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Ambient d) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- The literal normalized (h^{-d}d\sigma) average of the scalar line penalty. -/
@[expose] noncomputable def polarDefectObjective {d : ℕ} (K : SymmetricBody d)
    (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let ω := polarRayWeight h
  (∫ θ : polarUnitSphere d,
      polarPenalty d (polarQuadratic A (θ : Ambient d) / (h θ)^2 - 1) ∂ω) /
    ω.real Set.univ

/-- The infimum over all real symmetric matrices; attainment is a separate result. -/
@[expose] noncomputable def polarDelta {d : ℕ} (K : SymmetricBody d) : ℝ :=
  sInf (polarDefectObjective K '' {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm})

/-- An actual invertible linear image of the closed Euclidean unit ball, centered at zero. -/
@[expose] def IsCenteredEllipsoid {d : ℕ} (K : SymmetricBody d) : Prop :=
  ∃ L : Ambient d ≃ₗ[ℝ] Ambient d,
    (K.val : Set (Ambient d)) = (fun x ↦ L x) '' polarUnitBall d
end TuranPublished

namespace TuranPublished
open Filter
open scoped ContDiff Topology
/-- The Euclidean gradient is the inverse Riesz image of the actual Fréchet
derivative. This is the definition underlying Mathlib's gradient. -/
@[expose] noncomputable def levelRieszGradient {d : ℕ} (Φ : Ambient d → ℝ)
    (x : Ambient d) : Ambient d :=
  (InnerProductSpace.toDual ℝ (Ambient d)).symm (fderiv ℝ Φ x)

/-- The actual tangent directions of a regular level; no direction may be
introduced by a derivative bound or by the choice of a chart. -/
@[expose] noncomputable def levelTangent {d : ℕ} (Φ : Ambient d → ℝ) (p : Ambient d) :
    Submodule ℝ (Ambient d) :=
  (fderiv ℝ Φ p).ker

/-- The normalized gradient for the sublevel side, totalized at zero.
At a nonzero gradient its sign is that of the outward Gauss normal. -/
@[expose] noncomputable def levelOutwardUnitNormal {d : ℕ} (Φ : Ambient d → ℝ)
    (x : Ambient d) : Ambient d :=
  ‖levelRieszGradient Φ x‖⁻¹ • levelRieszGradient Φ x
end TuranPublished

namespace TuranPublished
open Filter
open scoped ContDiff RealInnerProductSpace Topology
/-- A real smooth graph of the actual frontier at each point. A single
smooth defining function defines the physical body and frontier throughout
the graph cylinder. Its own unit Gauss field is outward and supports the
body at every point of the graph. The differentiated actual field has
strictly positive quadratic form on nonzero tangent vectors at the center. -/
@[expose] def HasPhysicalPositiveCurvatureBoundary {d : ℕ} (K : SymmetricBody d) : Prop :=
  ∀ p ∈ frontier (K.1 : Set (Ambient d)),
    ∃ (Φ : Ambient d → ℝ)
      (A : (levelTangent Φ p × ℝ) ≃L[ℝ] Ambient d)
      (B : Set (levelTangent Φ p)) (a b : ℝ) (β : levelTangent Φ p → ℝ),
      let Γ := fun q : levelTangent Φ p ↦ p + A (q,β q)
      let N := levelOutwardUnitNormal Φ
      ContDiff ℝ ∞ Φ ∧ (∀ q t, A (q,t) = (q : Ambient d) + t • N p) ∧
      IsOpen B ∧ (0 : levelTangent Φ p) ∈ B ∧ (0 : ℝ) ∈ Set.Ioo a b ∧
      β 0 = 0 ∧ (∀ q ∈ B, β q ∈ Set.Ioo a b) ∧ ContDiffOn ℝ ∞ β B ∧
      (∀ q ∈ B, ∀ t ∈ Set.Ioo a b,
        let x := p + A (q,t)
        ((x ∈ (K.1 : Set (Ambient d)) ↔ Φ x ≤ Φ p) ∧
          (x ∈ frontier (K.1 : Set (Ambient d)) ↔ Φ x = Φ p))) ∧
      (∀ q ∈ B, ∀ t ∈ Set.Ioo a b,
        ((p + A (q,t) ∈ (K.1 : Set (Ambient d)) ↔ t ≤ β q) ∧
          (p + A (q,t) ∈ frontier (K.1 : Set (Ambient d)) ↔ t = β q))) ∧
      (∀ q ∈ B,
        let x := Γ q
        Φ x = Φ p ∧ levelRieszGradient Φ x ≠ 0 ∧ ‖N x‖ = 1 ∧
        ∀ y ∈ (K.1 : Set (Ambient d)), inner ℝ (N x) (y-x) ≤ 0) ∧
      HasFDerivAt Γ (levelTangent Φ p).subtypeL 0 ∧
      ∀ v : levelTangent Φ p, v ≠ 0 →
        0 < inner ℝ ((fderiv ℝ (N ∘ Γ) 0) v) (v : Ambient d)
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped Pointwise
/-- A genuine finite V-representation with an origin-symmetric generator set. -/
@[expose] def IsSymmetricVPolytope {d : ℕ} (P : SymmetricBody d) : Prop :=
  ∃ A : Finset (Ambient d),
    (∀ x ∈ A, -x ∈ A) ∧
      (P.1 : Set (Ambient d)) = convexHull ℝ (A : Set (Ambient d))

/-- The manuscript's actual strict Turán failure locus in body Hausdorff space. -/
@[expose] def turanStrictLocus (d : ℕ) : Set (SymmetricBody d) :=
  {K | (volume (K.1 : Set (Ambient d))).toReal <
    turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d)))}
end TuranPublished

namespace TuranPublished
open MeasureTheory Filter
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace
attribute [-instance] instCommCStarAlgebraComplex in
/-- The ordinary volume L² functions that vanish almost everywhere off
the literal carrier of K. This models exactly zero extension from L²(K),
not topological support or a weakened signed condition. -/
@[expose] def SamplingL2On {d : ℕ} (K : SymmetricBody d) (g : Ambient d → ℂ) : Prop :=
  MemLp g 2 volume ∧
    ∀ᵐ x ∂(volume : Measure (Ambient d)), x ∉ (K.1 : Set (Ambient d)) → g x = 0

/-- Manuscript (parseval), in angular frequency and ordinary Haar volume.
The nonnegative integrals are extended-real so divergent energies cannot
silently satisfy a Bochner equality. Any Borel measure is admitted;
no probability, finiteness, or prior dual witness is imposed. -/
@[expose] def ExactSampling {d : ℕ} (K : SymmetricBody d) (μ : Measure (Ambient d)) : Prop :=
  ∀ g : Ambient d → ℂ, SamplingL2On K g →
    (∫⁻ ξ, ENNReal.ofReal (‖angularFourier g ξ‖ ^ (2 : ℕ)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ (2 : ℕ)) ∂(volume.restrict (K.1 : Set (Ambient d)))
end TuranPublished

namespace TuranPublished
open MeasureTheory Filter
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace
/-- Positive-frequency angular exponential with unit L²(K) normalization;
its conjugate is the kernel printed in the manuscript. -/
@[expose] noncomputable def angularSpectrumCharacter {d : ℕ} (K : SymmetricBody d)
    (ξ x : Ambient d) : ℂ :=
  ((Real.sqrt ((volume (K.1 : Set (Ambient d))).toReal))⁻¹ : ℝ) *
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ))

/-- Spectral means an actual complete orthonormal family of the indicated
exponentials in restricted Haar L², not a hypothesis about Fourier sampling. -/
@[expose] def IsAngularSpectrumFor {d : ℕ} (K : SymmetricBody d) (freqs : Set (Ambient d)) : Prop :=
  freqs.Countable ∧
    ∃ b : HilbertBasis freqs ℂ (Lp ℂ 2 (volume.restrict (K.1 : Set (Ambient d)))),
      ∀ i : freqs, (b i : Ambient d → ℂ) =ᵐ[volume.restrict (K.1 : Set (Ambient d))]
        angularSpectrumCharacter K (i : Ambient d)
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped BigOperators RealInnerProductSpace Pointwise ComplexOrder
/-- The genuine first-block, second-block Euclidean join. -/
@[expose] noncomputable def turanProductJoin (m n : ℕ) :
    (Ambient m × Ambient n) ≃L[ℝ] Ambient (m + n) :=
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
  let B := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin m) (Fin n)
    (fun _ => ℝ)).symm
  let C := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (m + n) => ℝ) finSumFinEquiv
  let D := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + n) => ℝ)).symm
  A.trans (B.trans (C.trans D))

/-- Actual product of origin-symmetric convex bodies in the named Euclidean
join, with genuine compactness and nonempty interior. -/
@[expose] noncomputable def turanBodyProduct {m n : ℕ} (K : SymmetricBody m) (L : SymmetricBody n) :
    SymmetricBody (m + n) := by
  let E := turanProductJoin m n
  let U : Set (Ambient m) := K.1
  let V : Set (Ambient n) := L.1
  let S := E '' (U ×ˢ V)
  have hSconv : Convex ℝ S := (K.1.convex.prod L.1.convex).linear_image E.toLinearEquiv.toLinearMap
  have hScomp : IsCompact S := (K.1.isCompact.prod L.1.isCompact).image E.continuous
  have hSne : S.Nonempty := (K.1.nonempty.prod L.1.nonempty).image E
  refine ⟨⟨S,hSconv,hScomp,hSne⟩, ?_, ?_⟩
  · rintro z ⟨p,hp,rfl⟩
    exact ⟨-p,⟨K.2.1 _ hp.1,L.2.1 _ hp.2⟩,map_neg E p⟩
  · let Q := E '' (interior U ×ˢ interior V)
    have hQ : IsOpen Q := E.toHomeomorph.isOpenMap _ (isOpen_interior.prod isOpen_interior)
    have hQS : Q ⊆ S :=
      Set.image_mono (Set.prod_mono interior_subset interior_subset)
    have hin : Q ⊆ interior S := interior_maximal hQS hQ
    exact ((K.2.2.prod L.2.2).image E).mono hin

/-- The doubled-body Turán constant divided by the actual Haar volume of the body. -/
@[expose] noncomputable def turanBodyRatio {d : ℕ} (K : SymmetricBody d) : ℝ :=
  turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))) /
    (volume (K.1 : Set (Ambient d))).toReal

/-- Arity of a positive power; r=0 denotes one copy. -/
@[expose] def turanPositivePowerDim (d : ℕ) : ℕ → ℕ
  | 0 => d
  | r + 1 => turanPositivePowerDim d r + d

/-- The recursively joined positive power of a symmetric body, with index zero denoting one copy. -/
@[expose] noncomputable def turanPositiveBodyPower {d : ℕ} (K : SymmetricBody d) :
    (r : ℕ) → SymmetricBody (turanPositivePowerDim d r)
  | 0 => K
  | r + 1 => turanBodyProduct (turanPositiveBodyPower K r) K
end TuranPublished

namespace TuranPublished
open MeasureTheory
/-- The physical Fourier phase, with the manuscript's unscaled frequency.
The sign and frequency convention are explicit; no stock Fourier wrapper. -/
@[expose] noncomputable def compareShapeVariation_manuscriptLiteralFourier
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x, Complex.exp ((↑(-inner ℝ x ξ) : ℂ) * Complex.I) * f x
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped ComplexConjugate
/-- The actual correlation of the physical density, on its original
Lebesgue space. No Schwartz or Plancherel representative enters. -/
@[expose] noncomputable def compareShapeVariation_literalAutocorrelation
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun t => ∫ x, f (x+t) * conj (f x)
end TuranPublished

namespace TuranPublished
open scoped BigOperators ComplexConjugate
/-- The complex positive-definiteness condition: every finite complex Gram quadratic form is real and nonnegative. -/
@[expose] public def ManuscriptComplexPositiveDefinite {E : Type*} [AddGroup E] (f : E → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E) (c : Fin n → ℂ),
    let Q := ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * f (x i - x j)
    Q.im = 0 ∧ 0 ≤ Q.re
end TuranPublished

namespace TuranPublished
open scoped BigOperators ComplexConjugate
/-- The same finite complex Gram quadratic-form condition for a real-valued function. -/
@[expose] public def ManuscriptRealPositiveDefinite {E : Type*} [AddGroup E] (f : E → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E) (c : Fin n → ℂ),
    let Q := ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (f (x i - x j) : ℂ)
    Q.im = 0 ∧ 0 ≤ Q.re
end TuranPublished

namespace TuranPublished
open MeasureTheory Set Metric
open scoped BigOperators ComplexConjugate Pointwise ENNReal
/-- A continuous, positive-definite real-valued function, normalized at zero and supported in the doubled body. -/
@[expose] public def ManuscriptRealTuranAdmissible {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous f ∧ ManuscriptRealPositiveDefinite f ∧ f 0 = 1 ∧
    Function.support f ⊆ (2 : ℝ) • K
end TuranPublished

namespace TuranPublished
open MeasureTheory Set
open scoped Pointwise
attribute [-instance] instCommCStarAlgebraComplex in
/-- The corresponding continuous normalized complex-valued admissible function with literal support in the doubled body. -/
@[expose] public def ManuscriptComplexTuranAdmissible {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  Continuous f ∧ ManuscriptComplexPositiveDefinite f ∧ f 0 = 1 ∧
    Function.support f ⊆ (2 : ℝ) • K

/-- The real masses of the actual complex-valued admissible functions, expressed by equality of the complex integral. -/
@[expose] public noncomputable def manuscriptComplexTuranMasses {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {I | ∃ f, ManuscriptComplexTuranAdmissible K f ∧ (∫ x, f x) = (I : ℂ)}

/-- The supremum of these literal complex-admissible real masses. -/
@[expose] public noncomputable def manuscriptComplexTuranValue {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (manuscriptComplexTuranMasses K)
end TuranPublished

namespace TuranPublished
open Set Metric MeasureTheory Filter
open scoped Topology
/-- The relative Turán excess over the actual body volume, minus one. -/
@[expose] public noncomputable def manuscriptActualBodyGain {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d+1)))) : ℝ :=
  manuscriptComplexTuranValue K /
    (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K-1
end TuranPublished

namespace TuranPublished
open Set Metric MeasureTheory
open scoped BigOperators
/-- Literal even polynomial inducing the fourfold angular deformation
on the Euclidean unit sphere. -/
@[expose] public noncomputable def manuscriptFourfoldOvalPolynomial :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C 8 * MvPolynomial.X 0 ^ 4 -
    MvPolynomial.C 8 * MvPolynomial.X 0 ^ 2 + 1
end TuranPublished

namespace TuranPublished
open Filter
open scoped ContDiff Topology
theorem isOpen_dense_turanStrictLocus {d : ℕ} (hd : 2 ≤ d) :
    IsOpen (turanStrictLocus d) ∧ Dense (turanStrictLocus d) := by
  sorry

theorem dense_strict_regular_subclasses {d : ℕ} (hd : 2 ≤ d) :
    Dense (turanStrictLocus d ∩ {K | HasPhysicalPositiveCurvatureBoundary K}) ∧
      Dense (turanStrictLocus d ∩ {K | IsSymmetricVPolytope K}) := by
  sorry
end TuranPublished

namespace TuranPublished
theorem planarStarBody_strictConvex : StrictConvex ℝ planarStarBody := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped Pointwise ENNReal
theorem planarStar_explicit_ratio_interval :
    let R := turanConstant ((2 : ℝ) • planarStarBody) / (volume planarStarBody).toReal
    1 + 5 / 10^45 < R ∧ R < 1.02081 := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate
public theorem manuscript_actual_original_C1_shape
    {d : ℕ}
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let D_K := fun s (f : E → ℝ) =>
      let Ff := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
      let CK := fun x : E => ((μ.real (K s) : ℂ)⁻¹) *
        compareShapeVariation_literalAutocorrelation ((K s).indicator (fun _ : E => (1 : ℂ))) x
      κ * ∫ ξ : E, ‖Ff ξ-compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    ContinuousOn F₀ S → ContinuousOn G₀ S →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, |F s x-F₀ x| < ε) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, ‖G s x-G₀ x‖ < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) →
    (∀ s : ℝ, s ≠ 0 → ContinuousOn (G s) S) →
    ∀ ε > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      let V := manuscriptComplexTuranValue (K s)/μ.real (K s)-1
      0 ≤ V ∧ V ≤ ε*s^2 ∧
      ∀ f : E → ℝ, ManuscriptRealTuranAdmissible (K s) f → μ.real (K s) ≤ ∫ x, f x →
        D_K s f ≤ ε* |s| := by
  sorry
end TuranPublished

namespace TuranPublished
open Set
public theorem manuscript_actual_original_C2_max_norm_near_gain
    {d : ℕ} :
    let E := EuclideanSpace ℝ (Fin (d+1))
    ∀ ε > 0, ∃ δ > 0,
      ∀ (K : Set E) (G : E → E)
        (A : ∀ x : E, LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E),
      IsCompact K → Convex ℝ K → (∀ z ∈ K,-z ∈ K) → (interior K).Nonempty →
      let h := fun x : E => sSup ((fun z : E => inner ℝ z x) '' K)
      let Q := fun (x : E) (z : LinearMap.ker ((innerSL ℝ x).toLinearMap)) =>
        A x z-inner ℝ x (A x z) • x
      let R : Set ℝ := {r |
        r=0 ∨
        (∃ x : E, ‖x‖=1 ∧ r=|h x-1|) ∨
        (∃ x : E, ‖x‖=1 ∧ r=‖G x‖) ∨
        (∃ x : E, ‖x‖=1 ∧ ∃ z : LinearMap.ker ((innerSL ℝ x).toLinearMap),
          ‖z‖≤1 ∧ r=‖Q x z‖)}
      let s := sSup R
      BddAbove R → 0 < s → s < δ →
      (∀ x : E, ‖x‖=1 → inner ℝ (G x) x=0) →
      (∀ x : E, ‖x‖=1 → HasFDerivAt
        (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
          h ((v:E)+Real.sqrt (1-‖(v:E)‖^2) • x))
        ((innerSL ℝ (G x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
      (∀ x : E, ‖x‖=1 → HasFDerivAt
        (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
          G ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) (A x) 0) →
      |manuscriptActualBodyGain K| ≤ ε*s^2 := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory Set Metric
open scoped ENNReal BigOperators Pointwise
public theorem manuscript_actual_polynomial_all_order_gain_and_competitive_discrepancy
    (d m k : ℕ) (hd : 0<d) (hk : 0<k)
    (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j, ∀ z : Fin (d+1) → ℝ,
      MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let S := sphere (0:E) 1
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    ∃ δ Cgain Cdist : ℝ, 0<δ ∧ 0≤Cgain ∧ 0≤Cdist ∧
      ∀ s : ℝ, |s|<δ →
        let T := manuscriptComplexTuranValue (K s)
        0≤T/(μ.real (K s))-1 ∧
          T/(μ.real (K s))-1≤Cgain*|s|^(2*(k+1)) ∧
          ∀ f : E → ℝ, ManuscriptRealTuranAdmissible (K s) f → μ.real (K s)≤∫ x, f x →
            let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
            let CK := fun x : E => ((μ.real (K s) : ℂ)⁻¹) *
              compareShapeVariation_literalAutocorrelation ((K s).indicator (fun _ : E => (1 : ℂ))) x
            ((κ)*∫ ξ : E, ‖F ξ-compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ)≤
              Cdist*|s|^(k+1) := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory Set Metric
public theorem manuscript_actual_original_ellipsoid_turan_value_and_real_uniqueness
    {d : ℕ} (L : EuclideanSpace ℝ (Fin (d+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let K := L '' B
    let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
    manuscriptComplexTuranValue K = μ.real K ∧
      ∀ f : E → ℝ, ManuscriptRealTuranAdmissible K f → μ.real K ≤ ∫ x, f x →
        ∀ x : E, (f x : ℂ) = CK x := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory Set Metric
open scoped Pointwise
public theorem manuscript_actual_original_global_stability
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hf : ManuscriptRealTuranAdmissible K f)
    (hCompetitive : (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K ≤ ∫ x, f x) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let polarK : Set E := {y | H y ≤ 1}
    let p := μ.real K * μ.real polarK / b^2
    let CK := fun x : E => ((μ.real K : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (K.indicator (fun _ : E => (1 : ℂ))) x
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x : E => (f x : ℂ))
    let dK := ((2*Real.pi)^(d+1))⁻¹ *
      ∫ ξ : E, ‖F ξ - compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ
    sSup (range (fun x : E => ‖(f x : ℂ)-CK x‖)) ≤ dK ∧
      dK ≤ 4 * Real.sqrt (1-p) := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped Pointwise ComplexOrder ENNReal
theorem turan_polar_volume_bounds {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    let S := (K.val : Set (Ambient d))
    let T := turanConstant ((2 : ℝ) • S)
    let b := polarUnitBallVolume d
    (volume S).toReal ≤ T ∧
      T ≤ b^2 / (((volume : Measure (Ambient d)).real (euclideanPolarBody K)) * (1 + polarDelta K)) := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Elementwise MatrixOrder
theorem polarDelta_eq_zero_iff_centeredEllipsoid {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) :
    polarDelta K = 0 ↔ IsCenteredEllipsoid K := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped Pointwise
theorem turan_polar_volume_bounds_eq_of_centeredEllipsoid {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) (hK : IsCenteredEllipsoid K) :
    let S := (K.val : Set (Ambient d))
    let T := turanConstant ((2 : ℝ) • S)
    let b := polarUnitBallVolume d
    (volume S).toReal = T ∧
      T = b^2 / (((volume : Measure (Ambient d)).real (euclideanPolarBody K)) *
        (1 + polarDelta K)) := by
  sorry

theorem santalo_deficit_with_polarDelta {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    let S := (K.val : Set (Ambient d))
    let P := (volume S).toReal *
      (volume : Measure (Ambient d)).real (euclideanPolarBody K)
    P * polarDelta K ≤ (polarUnitBallVolume d)^2 - P := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory Filter
open scoped BigOperators ComplexOrder ENNReal Pointwise RealInnerProductSpace Topology
theorem exactSampling_atom_le_inv_turanConstant {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d) :
    μ ({ω} : Set (Ambient d)) ≤
      ENNReal.ofReal ((turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))))⁻¹) := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory Filter
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace
theorem turanConstant_eq_volume_of_angularSpectrum {d : ℕ} (K : SymmetricBody d)
    (freqs : Set (Ambient d)) (hfreqs : IsAngularSpectrumFor K freqs) :
    turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))) =
      (volume (K.1 : Set (Ambient d))).toReal := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped ENNReal Pointwise
theorem exactSampling_atom_lt_inv_volume_of_mem_turanStrictLocus {d : ℕ}
    (K : SymmetricBody d) (hK : K ∈ turanStrictLocus d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d) :
    μ ({ω} : Set (Ambient d)) <
      ENNReal.ofReal (((volume (K.1 : Set (Ambient d))).toReal)⁻¹) := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory
open scoped BigOperators RealInnerProductSpace Pointwise ComplexOrder
theorem turanConstant_bodyProduct {m n : ℕ} (K : SymmetricBody m) (L : SymmetricBody n) :
    turanConstant ((2 : ℝ) • ((turanBodyProduct K L).1 : Set (Ambient (m + n)))) =
      turanConstant ((2 : ℝ) • (K.1 : Set (Ambient m))) *
        turanConstant ((2 : ℝ) • (L.1 : Set (Ambient n))) := by
  sorry

theorem planarStar_product_ratios_unbounded (M : ℝ) :
    ∃ (K : SymmetricBody 2) (r : ℕ),
      (K.1 : Set (Ambient 2)) = planarStarBody ∧
      M < turanBodyRatio (turanPositiveBodyPower K r) := by
  sorry
end TuranPublished

namespace TuranPublished
open Set Metric MeasureTheory
public theorem manuscript_actual_fourfold_oval_support_area
    (s : ℝ) (hs : |s|<1/15) :
    let h := fun t : ℝ => 1+s*Real.cos (4*t)
    let hp := fun t : ℝ => -4*s*Real.sin (4*t)
    let hpp := fun t : ℝ => -16*s*Real.cos (4*t)
    let K := {z : ℝ×ℝ | ∀ φ : ℝ, z.1*Real.cos φ+z.2*Real.sin φ≤h φ}
    (∀ t : ℝ, HasDerivAt h (hp t) t) ∧
      (∀ t : ℝ, HasDerivAt hp (hpp t) t) ∧
      (∀ t : ℝ, 0<h t+hpp t) ∧
      IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (∀ z∈K, -z∈K) ∧
      (∀ t : ℝ, sSup ((fun z : ℝ×ℝ => z.1*Real.cos t+z.2*Real.sin t) '' K)=h t) ∧
      (volume : Measure (ℝ×ℝ)).real K=Real.pi*(1-15*s^2/2) := by
  sorry
end TuranPublished

namespace TuranPublished
open MeasureTheory Set Metric
open scoped BigOperators
public theorem manuscript_actual_fourfold_oval_all_order_flatness (j : ℕ) :
    let E := EuclideanSpace ℝ (Fin 2)
    let S := sphere (0:E) 1
    let P : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ => manuscriptFourfoldOvalPolynomial
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤
      1+∑ i : Fin 1, s^(i.val+1)*MvPolynomial.eval θ.val.ofLp (P i)}
    ∃ δ C : ℝ, 0<δ ∧ δ≤1/15 ∧ 0≤C ∧
      ∀ s : ℝ, |s|<δ →
        (volume : Measure E).real (K s)=Real.pi*(1-15*s^2/2) ∧
        0≤manuscriptComplexTuranValue (K s)-Real.pi*(1-15*s^2/2) ∧
        manuscriptComplexTuranValue (K s)-Real.pi*(1-15*s^2/2)≤C*|s|^j := by
  sorry
end TuranPublished
