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
/-! # Euclidean convex bodies and the Turán integral objective
The admissible function is complex; its kernel is tested on arbitrary
finite lists. Support means topological (closed) support. For general sets
the real supremum below is totalized; its extremal interpretation requires
the nonempty, bounded situation in the manuscript.
-/
public section
open MeasureTheory
open scoped ComplexOrder
namespace TuranConvex
/-- The Euclidean ambient space of the specified dimension. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Full-dimensional origin-symmetric convex bodies with their inherited
Hausdorff metric from Mathlib's compact convex body type. -/
abbrev SymmetricBody (d : ℕ) :=
  {K : ConvexBody (Ambient d) //
    (∀ x ∈ K, -x ∈ K) ∧ (interior (K : Set (Ambient d))).Nonempty}
/-- Positivity of every Gram matrix for finite lists (repetitions allowed). -/
def PositiveDefinite {d : ℕ} (f : Ambient d → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ambient d),
    (Matrix.of (fun i j ↦ f (x i - x j))).PosSemidef
/-- Normalized continuous positive definite test with closed support in the requested set. -/
def Admissible {d : ℕ} (U : Set (Ambient d)) (f : Ambient d → ℂ) : Prop :=
  Continuous f ∧ PositiveDefinite f ∧ f 0 = 1 ∧ tsupport f ⊆ U
/-- A named finite-dimensionality witness keeps the canonical Euclidean volume's
elaborated dependency identical in independent declaration interfaces. -/
theorem ambient_moduleFinite (d : ℕ) : Module.Finite ℝ (Ambient d) := inferInstance
theorem ambient_borelSpace (d : ℕ) : BorelSpace (Ambient d) := inferInstance
theorem four_atLeastTwo : Nat.AtLeastTwo 4 := inferInstance
attribute [local instance 2000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo
/-- Integrals of admissible tests, taking the real part of their Bochner integral. -/
def ObjectiveValues {d : ℕ} (U : Set (Ambient d)) : Set ℝ :=
  {r | ∃ f : Ambient d → ℂ, Admissible U f ∧ r = (∫ x, f x).re}
/-- Real Turán objective, used for the paper's compact, nondegenerate domains. -/
noncomputable def turanConstant {d : ℕ} (U : Set (Ambient d)) : ℝ :=
  sSup (ObjectiveValues U)
end TuranConvex
namespace TuranConvex
attribute [local instance 2000] four_atLeastTwo
/-- The coefficient of the square in the scalar polar penalty. -/
noncomputable def polarPenaltyCoefficient (d : ℕ) : ℝ :=
  (d : ℝ) * ((d : ℝ) + 4) / 4
/-- The real cost corresponding to a trial odd moment, before minimization. -/
noncomputable def polarPenaltyCost (d : ℕ) (s y : ℝ) : ℝ :=
  polarPenaltyCoefficient d * (s + y) ^ 2 + (d : ℝ) * y
/-- The infimum of the polar penalty costs over nonnegative odd moments. -/
noncomputable def polarPenalty (d : ℕ) (s : ℝ) : ℝ :=
  sInf (polarPenaltyCost d s '' Set.Ici 0)
end TuranConvex
namespace TuranConvex
/-- The jth half-open cell of width 1/n in the standard half-support interval. -/
noncomputable def factorCellInterval (n : ℕ) (j : Fin (2 * n)) : Set ℝ :=
  Set.Ioc (-1 + (j.val : ℝ) / (n : ℝ))
    (-1 + ((j.val : ℝ) + 1) / (n : ℝ))
/-- Spread each complex coefficient uniformly on its mesh cell, preserving its integral. -/
noncomputable def factorCellDensity (n : ℕ) (a : Fin (2 * n) → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin (2 * n), (factorCellInterval n j).indicator (fun _cellPoint : ℝ ↦ (n : ℂ) * a j) x
end TuranConvex
namespace TuranConvex
theorem six_atLeastTwo : Nat.AtLeastTwo 6 := inferInstance
theorem twelve_atLeastTwo : Nat.AtLeastTwo 12 := inferInstance
theorem three_atLeastTwo : Nat.AtLeastTwo 3 := inferInstance
theorem two_atLeastTwo : Nat.AtLeastTwo 2 := inferInstance
attribute [local instance 2000] four_atLeastTwo six_atLeastTwo twelve_atLeastTwo three_atLeastTwo two_atLeastTwo
/-- Upper boundary on a single quadratic panel. -/
def panelHeight (a b x : ℝ) : ℝ := a + b*x - x^2
/-- The slope on this same panel, including its one-sided endpoint values. -/
def panelSlope (b x : ℝ) : ℝ := b - 2*x
/-- The horizontal Fourier character, with angular frequency. -/
noncomputable def panelPhase (s x : ℝ) : ℂ := Complex.exp (-Complex.I * (s : ℂ) * (x : ℂ))
/-- First boundary amplitude. -/
noncomputable def panelB0 (b s x : ℝ) : ℂ := panelPhase s x / (panelSlope b x : ℂ)
/-- Second boundary amplitude. -/
noncomputable def panelB1 (b s x : ℝ) : ℂ :=
  panelPhase s x * ((-Complex.I * (s : ℂ)) / (panelSlope b x : ℂ)^2 + 2 / (panelSlope b x : ℂ)^3)
/-- Residual amplitude after the second integration by parts. -/
noncomputable def panelB2 (b s x : ℝ) : ℂ :=
  panelPhase s x * ((-Complex.I * (s : ℂ))^2 / (panelSlope b x : ℂ)^2 +
    6 * (-Complex.I * (s : ℂ)) / (panelSlope b x : ℂ)^3 + 12 / (panelSlope b x : ℂ)^4)
end TuranConvex
open scoped ComplexOrder Matrix
namespace TuranConvex
/-- The integer lag of two indices, subtracting after casting. -/
def toeplitzLag {M : ℕ} (ij : Fin M × Fin M) : ℤ :=
  (ij.1.val : ℤ) - (ij.2.val : ℤ)
/-- The Toeplitz matrix with complex coefficients indexed by signed lags. -/
def signedToeplitz (c : ℤ → ℂ) (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of (fun i j ↦ c (toeplitzLag (i, j)))
/-- The positive-sign exponential character, evaluated at an integer lag. -/
noncomputable def toeplitzPhase (θ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
end TuranConvex
namespace TuranConvex
theorem eight_atLeastTwo : Nat.AtLeastTwo 8 := inferInstance
theorem fifteen_atLeastTwo : Nat.AtLeastTwo 15 := inferInstance
theorem eleven_atLeastTwo : Nat.AtLeastTwo 11 := inferInstance
theorem sixteen_atLeastTwo : Nat.AtLeastTwo 16 := inferInstance
attribute [local instance 2000] two_atLeastTwo three_atLeastTwo four_atLeastTwo eight_atLeastTwo fifteen_atLeastTwo eleven_atLeastTwo sixteen_atLeastTwo
/-- Height of the actual planar witness on its horizontal interval. -/
noncomputable def planarHeight (x : ℝ) : ℝ := 1 - x^2 - |x| - max 0 (|x| - 1/4)
/-- Angular profile after the vertical y-slice is integrated and multiplied by t². -/
noncomputable def planarVerticalProfile (s t : ℝ) : ℂ :=
  2*(t : ℂ)*(∫ x in (-1/2 : ℝ)..(1/2 : ℝ), panelPhase s x * (Real.sin (t * planarHeight x) : ℂ))
/-- The four specified real frequency terms for the actual planar witness. -/
noncomputable def planarCosineModel (s t : ℝ) : ℝ :=
  -4*Real.cos t + (8/15)*Real.cos (s/4+11*t/16) +
    (8/15)*Real.cos (-s/4+11*t/16) + (4/3)*Real.cos (s/2)
end TuranConvex
open scoped RealInnerProductSpace
open MeasureTheory
namespace TuranConvex
theorem planeModuleFinite : Module.Finite ℝ (Ambient 2) := ambient_moduleFinite 2
theorem planeBorelSpace : BorelSpace (Ambient 2) := ambient_borelSpace 2
theorem planeIndexNeZero : NeZero (1+1 : ℕ) := inferInstance
theorem planeIndexAtLeastTwo : Nat.AtLeastTwo (1+1) := inferInstance
attribute [local instance 2000] four_atLeastTwo two_atLeastTwo
attribute [local instance 3000] planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- Coordinates on the physical Euclidean plane. -/
noncomputable def planarPoint (x y : ℝ) : Ambient 2 :=
  WithLp.toLp 2 ![x, y]
/-- The actual star body given by the inequality in the main manuscript. -/
def planarStarBody : Set (Ambient 2) :=
  {p | |p 1| + (p 0)^2 + |p 0| + max 0 (|p 0| - 1/4) ≤ 1}
/-- Angular Fourier transform of the actual body indicator in Euclidean volume. -/
@[expose] noncomputable def planarStarFourier (s t : ℝ) : ℂ :=
  ∫ p : Ambient 2,
    planarStarBody.indicator
      (fun q => Complex.exp (-Complex.I * (inner ℝ q (planarPoint s t) : ℂ))) p ∂volume
end TuranConvex
open scoped ComplexOrder
namespace TuranConvex
/-- A rational path through ζ on the unit circle, with real parameter t. -/
noncomputable def cayleyCirclePath (ζ : ℂ) (t : ℝ) : ℂ :=
  ζ * ((1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I))
end TuranConvex
namespace TuranConvex
/-- Reciprocal conjugation (extended by zero at zero). -/
noncomputable def reciprocalConj (z : ℂ) : ℂ := (star z)⁻¹
end TuranConvex
open MeasureTheory
open scoped ComplexOrder FourierTransform RealInnerProductSpace
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- The paper's unnormalized physical Fourier transform with angular frequency. -/
@[expose] noncomputable def angularFourier {d : ℕ} (f : Ambient d → ℂ) (ξ : Ambient d) : ℂ :=
  ∫ x : Ambient d, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x
end TuranConvex
open MeasureTheory
open scoped Laplacian
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
theorem splineNinetySix_atLeastTwo : (95+1).AtLeastTwo := inferInstance
attribute [local instance 3000] six_atLeastTwo splineNinetySix_atLeastTwo
/-- The manuscript's mass-one box on the real line. -/
noncomputable def splineBox (h : ℝ) : ℝ → ℝ :=
  (Set.Icc (-h) h).indicator (fun _boxPoint ↦ (1 : ℝ) / (2 * h))
/-- Genuine real Lebesgue convolution with subtraction in the first factor. -/
noncomputable def splineConvolution (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, f (x - y) * g y
/-- Five signed translated positive-part powers. -/
noncomputable def splineDifference (k : ℕ) (h x : ℝ) : ℝ :=
  (max 0 (x + 4 * h)) ^ k - 4 * (max 0 (x + 2 * h)) ^ k +
    6 * (max 0 x) ^ k - 4 * (max 0 (x - 2 * h)) ^ k +
    (max 0 (x - 4 * h)) ^ k
/-- The normalized scalar cubic four-box spline. -/
noncomputable def splineWindowOne (h x : ℝ) : ℝ := splineDifference 3 h x / (96 * h ^ 4)
/-- The actual planar tensor window. -/
@[expose] noncomputable def splineWindowPlane (h : ℝ) (x : Ambient 2) : ℝ :=
  splineWindowOne h (x 0) * splineWindowOne h (x 1)
/-- The square supporting the planar tensor and its Laplacian. -/
def splineWindowSquare (h : ℝ) : Set (Ambient 2) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (-4 * h) (4 * h)}
end TuranConvex
open MeasureTheory
open scoped ComplexOrder Laplacian
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- One-dimensional Fourier transform in the paper's angular convention. -/
noncomputable def splineAngularFourierOne (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ)) * f x
end TuranConvex
open scoped Pointwise RealInnerProductSpace
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- The real phase of boundary point i in angular frequencies. -/
noncomputable def determinantPhase {d n : ℕ} (p : Fin n → Ambient d) (η : Fin n → ℝ)
    (i : Fin n) (ξ : Ambient d) : ℝ := inner ℝ (p i) ξ + η i
/-- Finite real cosine model from the indicator asymptotic. -/
noncomputable def determinantModel {d n : ℕ} (p : Fin n → Ambient d) (a η : Fin n → ℝ)
    (ξ : Ambient d) : ℝ := ∑ i, a i * Real.cos (determinantPhase p η i ξ)
/-- Off-diagonal ordered products count each unordered pair twice. -/
noncomputable def determinantMinorant {d n : ℕ} (p : Fin n → Ambient d) (a η : Fin n → ℝ)
    (i₀ i₁ : Fin n) (ξ : Ambient d) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i,
    (a i * Real.cos (determinantPhase p η i ξ)) * (a j * Real.cos (determinantPhase p η j ξ))) +
  min ((a i₀)^2) ((a i₁)^2) / 2 *
    (Real.sin (determinantPhase p η i₀ ξ - determinantPhase p η i₁ ξ))^2
end TuranConvex
open MeasureTheory
open scoped Laplacian RealInnerProductSpace
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- The finite angular expansion evaluated at the actual frequency ξ. -/
noncomputable def planarCorrectionMinorant (q : Ambient 2 →₀ ℂ) (ξ : Ambient 2) : ℂ :=
  q.sum (fun v b ↦ b * Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ)))
/-- The manuscript's actual planar physical correction, with ω = Λe. -/
noncomputable def planarShiftedCorrection (h δ : ℝ) (ω : Ambient 2)
    (q : Ambient 2 →₀ ℂ) (x : Ambient 2) : ℂ :=
  (δ : ℂ) * Complex.exp (Complex.I * (inner ℝ x ω : ℂ)) *
      ((splineWindowPlane h x - (Δ (splineWindowPlane h)) x : ℝ) : ℂ) -
    q.sum (fun v b ↦ b * Complex.exp (Complex.I * (inner ℝ (x - v) ω : ℂ)) *
      (splineWindowPlane h (x - v) : ℂ))
/-- The explicit shifted spectrum, with sinc⁴ in each coordinate and Q at ξ. -/
noncomputable def planarShiftedCorrectionSpectrum (h δ : ℝ) (ω : Ambient 2)
    (q : Ambient 2 →₀ ℂ) (ξ : Ambient 2) : ℂ :=
  let u := ξ - ω
  ((Real.sinc (h * u 0) ^ 4 * Real.sinc (h * u 1) ^ 4 : ℝ) : ℂ) *
    (((δ * (1 + ‖u‖ ^ 2) : ℝ) : ℂ) - planarCorrectionMinorant q ξ)
end TuranConvex
open Filter
open scoped Topology
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- Complex indicator of the actual physical body, zero on its complement. -/
noncomputable def bodyIndicator {d : ℕ} (K : Set (Ambient d)) : Ambient d → ℂ :=
  K.indicator (fun _point ↦ (1 : ℂ))
/-- Uniform cosine asymptotic after the large-frequency shift, on each fixed bounded window. -/
def BoundedWindowModel {d n : ℕ} (K : Set (Ambient d)) (p : Fin n → Ambient d)
    (a η : Fin n → ℝ) (e : Ambient d) (α : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ u : Ambient d, ‖u‖ ≤ R →
    ‖((L^α : ℝ) : ℂ) * angularFourier (bodyIndicator K) (L • e + u) -
      (determinantModel p a η (L • e + u) : ℂ)‖ < ε
end TuranConvex
open MeasureTheory
open scoped Laplacian RealInnerProductSpace
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- True planar cubes at 0 and the finite frequencies lie in U; every nonzero
frequency's cube avoids the origin. -/
def PlanarCorrectionClearance (U : Set (Ambient 2)) (q : Ambient 2 →₀ ℂ) (h : ℝ) : Prop :=
  (∀ v : Ambient 2, v = 0 ∨ v ∈ q.support →
    ∀ x ∈ splineWindowSquare h, v + x ∈ U) ∧
  (∀ v ∈ q.support, v ≠ 0 → -v ∉ splineWindowSquare h)
end TuranConvex
open MeasureTheory
open scoped Pointwise Convolution ComplexOrder RealInnerProductSpace
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
theorem complexTower : IsScalarTower ℂ ℂ ℂ := inferInstance
theorem complexScalarComm : SMulCommClass ℂ ℂ ℂ := inferInstance
attribute [local instance 4000] complexTower complexScalarComm
/-- Genuine complex autocorrelation using reflection and conjugation. -/
noncomputable def bodyAutocorrelation {d : ℕ} (K : Set (Ambient d)) : Ambient d → ℂ :=
  bodyIndicator K ⋆[@ContinuousLinearMap.mul ℂ _ ℂ _ _ complexTower complexScalarComm] (fun x ↦ star (bodyIndicator K (-x)))
end TuranConvex
open MeasureTheory
open scoped ComplexOrder RealInnerProductSpace
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo
/-- Here the real part in the physical variable is regarded as complex valued. -/
noncomputable def physicalRealPart {d : ℕ} (g : Ambient d → ℂ) (x : Ambient d) : ℂ :=
  ((g x).re : ℂ)
/-- The actual physical correction is added with the manuscript's real scaling τ. -/
noncomputable def correctedRealTest {d : ℕ} (A g : Ambient d → ℂ) (τ : ℝ)
    (x : Ambient d) : ℂ :=
  A x + (τ : ℂ) * physicalRealPart g x
end TuranConvex
open scoped Pointwise RealInnerProductSpace
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo three_atLeastTwo eight_atLeastTwo fifteen_atLeastTwo eleven_atLeastTwo sixteen_atLeastTwo
noncomputable def planarStarFrequencies : Fin 4 → Ambient 2 :=
  ![planarPoint 0 1, planarPoint (1/4) (11/16), planarPoint (-1/4) (11/16), planarPoint (1/2) 0]
noncomputable def planarStarAmplitudes : Fin 4 → ℝ := ![-4, 8/15, 8/15, 4/3]
end TuranConvex
namespace TuranConvex
attribute [local instance 3000] ambient_moduleFinite ambient_borelSpace four_atLeastTwo two_atLeastTwo planeModuleFinite planeBorelSpace planeIndexNeZero planeIndexAtLeastTwo three_atLeastTwo eight_atLeastTwo fifteen_atLeastTwo eleven_atLeastTwo sixteen_atLeastTwo
theorem ten_atLeastTwo : Nat.AtLeastTwo 10 := inferInstance
theorem four_neZero : NeZero (4 : ℕ) := inferInstance
attribute [local instance 4000] ten_atLeastTwo four_neZero
noncomputable def planarLowerH : ℝ := 1 / 2 ^ 10
noncomputable def planarLowerDelta : ℝ := 1 / 10 ^ 8
noncomputable def planarLowerR : ℝ := 10 ^ 5
noncomputable def planarLowerLambda : ℝ := 10 ^ 12
noncomputable def planarLowerRadiusSq (s t : ℝ) : ℝ :=
  s ^ 2 + (t - planarLowerLambda) ^ 2
noncomputable def planarLowerMinorant (s t : ℝ) : ℝ :=
  determinantMinorant planarStarFrequencies planarStarAmplitudes (fun _phaseIndex ↦ 0)
    0 1 (planarPoint s t)
noncomputable def planarLowerWindow (s t : ℝ) : ℝ :=
  Real.sinc (planarLowerH * s) ^ 4 *
    Real.sinc (planarLowerH * (t - planarLowerLambda)) ^ 4
noncomputable def planarLowerSpectrumCorrection (s t : ℝ) : ℝ :=
  planarLowerWindow s t *
    (planarLowerDelta * (1 + planarLowerRadiusSq s t) - planarLowerMinorant s t)
end TuranConvex
open scoped ENNReal Pointwise
namespace TuranConvex
/-- Named canonical scalar-tower witness for normalized Haar measures. -/
theorem ennrealMeasureScalarTower : IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ := inferInstance
attribute [local instance 2000] ambient_moduleFinite ambient_borelSpace
/-- The closed Euclidean unit ball used in the physical moment identities. -/
noncomputable def polarUnitBall (d : ℕ) : Set (Ambient d) :=
  Metric.closedBall 0 1

/-- The actual unit-sphere subtype for Euclidean angular integration. -/
abbrev polarUnitSphere (d : ℕ) :=
  ↥(Metric.sphere (0 : Ambient d) 1)

/-- The real Haar volume of the Euclidean unit ball. -/
noncomputable def polarUnitBallVolume (d : ℕ) : ℝ :=
  (volume : Measure (Ambient d)).real (polarUnitBall d)

/-- Haar measure restricted to the unit ball and divided by its total mass. -/
noncomputable def unitBallHaarProb (d : ℕ) : Measure (Ambient d) :=
  let μ : Measure (Ambient d) := volume
  @SMul.smul ℝ≥0∞ (Measure (Ambient d))
    (@MeasureTheory.Measure.instSMul (Ambient d) ℝ≥0∞ _ _ ennrealMeasureScalarTower)
    (μ (polarUnitBall d))⁻¹ (μ.restrict (polarUnitBall d))

/-- Haar-induced spherical measure divided by its total mass. -/
noncomputable def unitSphereHaarProb (d : ℕ) : Measure (polarUnitSphere d) :=
  let σ := (volume : Measure (Ambient d)).toSphere
  @SMul.smul ℝ≥0∞ (Measure (polarUnitSphere d))
    (@MeasureTheory.Measure.instSMul (polarUnitSphere d) ℝ≥0∞ _ _ ennrealMeasureScalarTower)
    (σ Set.univ)⁻¹ σ

/-- The positively oriented ray weight of the manuscript, dω = h⁻ᵈ dσ. -/
noncomputable def polarRayWeight {d : ℕ} (h : polarUnitSphere d → ℝ) :
    Measure (polarUnitSphere d) :=
  (unitSphereHaarProb d).withDensity (fun θ ↦ ENNReal.ofReal (((h θ)^d)⁻¹))

/-- The manuscript's line profile Fθ(t)=F(tθ/h(θ)), evaluated at t=‖ξ‖. -/
noncomputable def rescaledPolarProfile {d : ℕ} (h : polarUnitSphere d → ℝ)
    (F : Ambient d → ℝ) (θ : polarUnitSphere d) (ξ : Ambient d) : ℝ :=
  F ((‖ξ‖ / h θ) • (θ : Ambient d))

/-- The literal real line mass with the b/(2π)^d Fourier normalization. -/
noncomputable def rescaledPolarLineCost {d : ℕ} (h : polarUnitSphere d → ℝ)
    (F : Ambient d → ℝ) (θ : polarUnitSphere d) : ℝ :=
  (polarUnitBallVolume d / (2 * Real.pi)^d) *
    ∫ ξ : Ambient d, rescaledPolarProfile h F θ ξ

/-- The body's support function is the supremum of the actual linear
functional over the compact convex body. -/
noncomputable def convexBodySupport {d : ℕ} (K : SymmetricBody d) (y : Ambient d) : ℝ :=
  sSup ((fun x : Ambient d ↦ inner ℝ x y) '' (K.val : Set (Ambient d)))

/-- The manuscript's Euclidean polar body, with its actual support sublevel. -/
noncomputable def euclideanPolarBody {d : ℕ} (K : SymmetricBody d) : Set (Ambient d) :=
  {y | convexBodySupport K y ≤ 1}
end TuranConvex
namespace TuranConvex
attribute [local instance 2000] ambient_moduleFinite ambient_borelSpace two_atLeastTwo
/-- The real quadratic form in ambient Euclidean coordinates, with no positivity restriction. -/
noncomputable def polarQuadratic {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Ambient d) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- The literal normalized (h^{-d}d\sigma) average of the scalar line penalty. -/
noncomputable def polarDefectObjective {d : ℕ} (K : SymmetricBody d)
    (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let ω := polarRayWeight h
  (∫ θ : polarUnitSphere d,
      polarPenalty d (polarQuadratic A (θ : Ambient d) / (h θ)^2 - 1) ∂ω) /
    ω.real Set.univ

/-- The infimum over all real symmetric matrices; attainment is a separate result. -/
noncomputable def polarDelta {d : ℕ} (K : SymmetricBody d) : ℝ :=
  sInf (polarDefectObjective K '' {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm})

/-- An actual invertible linear image of the closed Euclidean unit ball, centered at zero. -/
def IsCenteredEllipsoid {d : ℕ} (K : SymmetricBody d) : Prop :=
  ∃ L : Ambient d ≃ₗ[ℝ] Ambient d,
    (K.val : Set (Ambient d)) = (fun x ↦ L x) '' polarUnitBall d

/-- A physical test whose actual angular spectrum is normalized at the
frequency origin, as in the manuscript's reciprocal formulation. -/
def DualNormalizedPhysicalTest {d : ℕ} (U : Set (Ambient d))
    (f : Ambient d → ℂ) : Prop :=
  Continuous f ∧ tsupport f ⊆ U ∧
    (∀ x, (f x).im = 0) ∧ Function.Even f ∧
    (∀ ξ, (0 : ℂ) ≤ angularFourier f ξ) ∧ angularFourier f 0 = 1

/-- The actual real Fourier objective after the opposite normalization. -/
noncomputable def DualNormalizedObjectiveValues {d : ℕ} (U : Set (Ambient d)) : Set ℝ :=
  {r | ∃ f : Ambient d → ℂ, DualNormalizedPhysicalTest U f ∧
    r = ((2 * Real.pi)^d)⁻¹ * (∫ ξ : Ambient d, (angularFourier f ξ).re)}
end TuranConvex
namespace TuranConvex
noncomputable def nearBallSphereHeight {d : ℕ} (K : SymmetricBody d) (θ : polarUnitSphere d) : ℝ := convexBodySupport K (θ : Ambient d)
noncomputable def nearBallDeviation {d : ℕ} (K : SymmetricBody d) (x : Ambient d) : ℝ := convexBodySupport K x / ‖x‖ - 1
theorem nearBallTangentAdd {d : ℕ} (θ : polarUnitSphere d) (v w : Ambient d) : (v + w) - inner ℝ (θ : Ambient d) (v + w) • (θ : Ambient d) = (v - inner ℝ (θ : Ambient d) v • (θ : Ambient d)) + (w - inner ℝ (θ : Ambient d) w • (θ : Ambient d)) := (ContinuousLinearMap.id ℝ (Ambient d) - (innerSL ℝ (θ : Ambient d)).smulRight (θ : Ambient d)).map_add v w
theorem nearBallTangentSMul {d : ℕ} (θ : polarUnitSphere d) (r : ℝ) (v : Ambient d) : r • v - inner ℝ (θ : Ambient d) (r • v) • (θ : Ambient d) = r • (v - inner ℝ (θ : Ambient d) v • (θ : Ambient d)) := (ContinuousLinearMap.id ℝ (Ambient d) - (innerSL ℝ (θ : Ambient d)).smulRight (θ : Ambient d)).map_smul r v
theorem nearBallTangentContinuous {d : ℕ} (θ : polarUnitSphere d) : Continuous (fun v : Ambient d ↦ v - inner ℝ (θ : Ambient d) v • (θ : Ambient d)) := (ContinuousLinearMap.id ℝ (Ambient d) - (innerSL ℝ (θ : Ambient d)).smulRight (θ : Ambient d)).continuous
attribute [local instance 2000] four_atLeastTwo
noncomputable def nearBallTangentProj {d : ℕ} (θ : polarUnitSphere d) : Ambient d →L[ℝ] Ambient d := ⟨⟨⟨(fun v ↦ v - inner ℝ (θ : Ambient d) v • (θ : Ambient d)), nearBallTangentAdd θ⟩, nearBallTangentSMul θ⟩, nearBallTangentContinuous θ⟩
noncomputable def nearBallChartHeight {d : ℕ} (K : SymmetricBody d) (θ : polarUnitSphere d) (v : Ambient d) : ℝ := nearBallDeviation K ((θ : Ambient d) + nearBallTangentProj θ v)
def NearBallSphereC2 {d : ℕ} (K : SymmetricBody d) : Prop := ∀ θ : polarUnitSphere d, ContDiffAt ℝ 2 (nearBallChartHeight K θ) (0 : Ambient d)
noncomputable def nearBallChartJet {d : ℕ} (K : SymmetricBody d) (θ : polarUnitSphere d) : ℝ := max |nearBallChartHeight K θ 0| (max ‖fderiv ℝ (nearBallChartHeight K θ) 0‖ ‖iteratedFDeriv ℝ 2 (nearBallChartHeight K θ) 0‖)
noncomputable def nearBallSphereC2Norm {d : ℕ} (K : SymmetricBody d) : ℝ := sSup (Set.range (nearBallChartJet K))
noncomputable def nearBallAmbientJet {d : ℕ} (K : SymmetricBody d) (θ : polarUnitSphere d) : ℝ := max |nearBallDeviation K (θ : Ambient d)| (max ‖fderiv ℝ (nearBallDeviation K) (θ : Ambient d)‖ ‖iteratedFDeriv ℝ 2 (nearBallDeviation K) (θ : Ambient d)‖)
noncomputable def nearBallHemisphereCoordinate {d : ℕ} (θ : polarUnitSphere d) (x : Ambient d) : Ambient d := (inner ℝ (θ : Ambient d) x)⁻¹ • x - (θ : Ambient d)
def nearBallRadialSet {d : ℕ} (k : polarUnitSphere d → ℝ) : Set (Ambient d) := {0} ∪ {x | ∃ (θ : polarUnitSphere d) (r : ℝ), 0 < r ∧ r ≤ k θ ∧ x = r • (θ : Ambient d)}
noncomputable def nearBallCK (d : ℕ) : ℝ := letI : Nat.AtLeastTwo 4 := four_atLeastTwo; (1 + 4*(d:ℝ)) * 2^d
noncomputable def nearBallCP (d : ℕ) : ℝ := 2^d * ((d:ℝ)^2 + (1+(d:ℝ))*2^d)
noncomputable def nearBallErrorC (d : ℕ) : ℝ := nearBallCK d + nearBallCP d + ((d : ℝ) + nearBallCK d) * ((d : ℝ) + nearBallCP d)
noncomputable def nearBallEpsilon (d : ℕ) : ℝ := min (1/4) (1 / (2 * nearBallErrorC d))
noncomputable def nearBallTuranGain {d : ℕ} (K : SymmetricBody d) : ℝ := letI : Module.Finite ℝ (Ambient d) := ambient_moduleFinite d; letI : BorelSpace (Ambient d) := ambient_borelSpace d; let S := (K.val : Set (Ambient d)); turanConstant ((2 : ℝ) • S) / ((volume : Measure (Ambient d)).real S) - 1
theorem nearBallImageConvex {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d) (K : SymmetricBody d) : Convex ℝ ((fun x : Ambient d ↦ L x) '' (K.val : Set (Ambient d))) := K.val.convex.linear_image L.toLinearMap
theorem nearBallImageCompact {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d) (K : SymmetricBody d) : IsCompact ((fun x : Ambient d ↦ L x) '' (K.val : Set (Ambient d))) := K.val.isCompact.image L.toContinuousLinearEquiv.continuous
theorem nearBallImageNonempty {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d) (K : SymmetricBody d) : ((fun x : Ambient d ↦ L x) '' (K.val : Set (Ambient d))).Nonempty := K.val.nonempty.image _
theorem nearBallImageCentered {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d) (K : SymmetricBody d) : (∀ x ∈ ((fun x : Ambient d ↦ L x) '' (K.val : Set (Ambient d))), -x ∈ ((fun x : Ambient d ↦ L x) '' (K.val : Set (Ambient d)))) ∧ (interior ((fun x : Ambient d ↦ L x) '' (K.val : Set (Ambient d)))).Nonempty := ⟨Set.forall_mem_image.mpr (fun y hy ↦ ⟨-y, K.property.1 y hy, map_neg L y⟩), let e := L.toContinuousLinearEquiv.toHomeomorph; Eq.mp (congrArg Set.Nonempty (e.image_interior (K.val : Set (Ambient d)))) (K.property.2.image e)⟩
noncomputable def nearBallLinearImage {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d) (K : SymmetricBody d) : SymmetricBody d := ⟨⟨((fun x : Ambient d ↦ L x) '' (K.val : Set (Ambient d))), nearBallImageConvex L K, nearBallImageCompact L K, nearBallImageNonempty L K⟩, nearBallImageCentered L K⟩
def nearBallLinearPullback {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d) (f : Ambient d → ℂ) : Ambient d → ℂ := fun x ↦ f (L.symm x)
end TuranConvex
namespace TuranConvex
@[expose] noncomputable def planarStarSlopeSupport (s : ℝ) : ℝ := if s ≤ 1 then 1 else if s ≤ 3/2 then 1+(s-1)^2/4 else if s ≤ 5/2 then 11/16+s/4 else if s ≤ 3 then 5/4+(s-2)^2/4 else s/2
noncomputable def planarUpperMoment (k m : ℕ) : ℝ := ∫ s in Set.Ioi (0 : ℝ), s^m / (planarStarSlopeSupport s)^k
noncomputable def planarUpperBinomialPartial (k : ℕ) (v : ℝ) : ℝ := ∑ j ∈ Finset.range 33, (((k+j-1).choose j : ℕ) : ℝ) * v^j
@[expose] noncomputable def planarUpperBinomialRemainder (k : ℕ) : ℝ := (((k+32).choose 33 : ℕ) : ℝ) * (1/3 : ℝ)^33 / (1-((k : ℝ)+33)/102)
def planarUpperMomentRows : Fin 6 → ℕ × ℕ × ℕ := ![(2,0,3788477955),(4,0,2315038473),(4,2,9370406363), (6,0,1952645999),(6,2,3743273726),(6,4,32178731081)]
noncomputable def planarUpperDet : ℝ := planarUpperMoment 6 0 * planarUpperMoment 6 4 - (planarUpperMoment 6 2)^2
noncomputable def planarUpperFit0 : ℝ := (planarUpperMoment 6 4 * planarUpperMoment 4 0 - planarUpperMoment 6 2 * planarUpperMoment 4 2)/planarUpperDet
noncomputable def planarUpperFit1 : ℝ := (planarUpperMoment 6 0 * planarUpperMoment 4 2 - planarUpperMoment 6 2 * planarUpperMoment 4 0)/planarUpperDet
end TuranConvex
