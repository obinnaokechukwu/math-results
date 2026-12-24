module

public import TuranConvex.ManuscriptActualFiniteCentralCoefficientEstimate
public import TuranConvex.ManuscriptSmoothExpJointGermJetRows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.NormNum

open Filter Set MeasureTheory
open scoped BigOperators ContDiff Topology
namespace TuranConvex

/-- Exact actual central latitude jet expansion and the genuine
uniform estimates for each fixed coefficient. The original ambient
germ is retained locally in the signed shape parameter. -/
public theorem manuscript_actual_finite_central_boundary_jet_rows_physical
    (d m n : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let U := ℝ × E × E
    let V := ℝ × E × E × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    ∀ (q a : U → ℝ), (∀ j : ℕ, ContDiff ℝ j a) →
      ∀ b : ℝ, 0<b →
      (∀ (s : ℝ), |s|<b → ∀ θ w : E, ‖θ‖=1 →
        q (s,θ,w)=inner ℝ θ (X s w)/h s θ) →
      ∃ Φ : V → ℝ, ∃ W : ℝ → ℝ, ∃ C : ℕ → ℕ → V → ℂ, ∃ δ>0,
        (∀ n : ℕ, ContDiff ℝ n Φ ∧ ContDiff ℝ n W) ∧
        (∀ j p n : ℕ, ContDiff ℝ n (C j p)) ∧
        tsupport W⊆Icc (-7/8:ℝ) (7/8) ∧
        (∀ y : ℝ, |y|≤9/10 → W y=(k y)^n/k y*manuscriptLatitudeCentralMask y) ∧
        (∀ j p N : ℕ, ∃ B≥0, ∀ s : ℝ, |s|<δ → ∀ θ η : E,
          ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
          ∀ ν : ℝ, ν≠0 →
          ‖∫ y : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*
              Complex.ofReal (Φ (s,θ,η,y))) *
              (Complex.ofReal (W y)*C j p (s,θ,η,y))‖ ≤ B*min 1 ((|ν|⁻¹)^N)) ∧
        ∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
          ∀ y : ℝ, |y|≤7/8 → ∀ (z : ℂ) (j : ℕ),
            let w := y • θ+k y • η
            iteratedDeriv j (fun v : ℝ => Complex.exp (z*Complex.ofReal (q (v,θ,w)))*
              Complex.ofReal (a (v,θ,w))) s =
              Complex.exp (z*Complex.ofReal (Φ (s,θ,η,y)))*
                (∑ p ∈ Finset.range (j+1), z^p*C j p (s,θ,η,y)) := by
  intro E U V p G h X k q a ha b hb hQ
  obtain ⟨Φ,A,W,c,hc,hSmooth,hSupp,hW,hPhase,hEst⟩ :=
    manuscript_actual_finite_central_coefficient_estimate d m n P he
  let amp : V → ℂ := fun u => Complex.ofReal (a (u.1,u.2.1,A u))
  have hAmp (j : ℕ) : ContDiff ℝ j amp :=
    Complex.ofRealCLM.contDiff.comp ((ha j).comp
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (hSmooth j).2.1)))
  obtain ⟨C,hCoeff,hJet⟩ := manuscript_smooth_exp_joint_germ_jet_rows Φ amp
    (fun n => (hSmooth n).1) hAmp
  refine ⟨Φ,W,C,min b c,lt_min hb hc,fun n => ⟨(hSmooth n).1,(hSmooth n).2.2⟩,
    hCoeff,hSupp,?_,?_,?_⟩
  · intro y hy
    exact (hW 0 (0:E) 0 y hy).2
  · intro j p N
    obtain ⟨B,hB,hAll⟩ := hEst (C j p) (hCoeff j p) N
    exact ⟨B,hB,fun s hs θ η hθ hη ho ν hν =>
      hAll s (hs.trans_le (min_le_right b c)) θ η hθ hη ho ν hν⟩
  · intro s hs θ η hθ hη ho y hy z j w
    let U₀ : E × E × ℝ := (θ,η,y)
    let b₀ := fun v : ℝ => Φ (v,U₀)
    let A₀ := fun v : ℝ => amp (v,U₀)
    have hY : |y|≤9/10 := hy.trans (by norm_num)
    have hcont : Tendsto (fun v : ℝ => |v|) (𝓝 s) (𝓝 |s|) :=
      (continuous_abs.continuousAt : ContinuousAt (fun v : ℝ => |v|) s).tendsto
    have hN : ∀ᶠ v in 𝓝 s, |v|<min b c :=
      hcont.eventually (gt_mem_nhds hs)
    have hLocal :
        (fun v : ℝ => Complex.exp (z*Complex.ofReal (q (v,θ,w)))*Complex.ofReal (a (v,θ,w))) =ᶠ[𝓝 s]
        (fun v : ℝ => Complex.exp (z*Complex.ofReal (b₀ v))*A₀ v) := by
      filter_upwards [hN] with v hv
      have hh := hPhase v (hv.trans_le (min_le_right b c)) θ η hθ hη ho y hY
      change Complex.exp (z*Complex.ofReal (q (v,θ,w)))*Complex.ofReal (a (v,θ,w))=
        Complex.exp (z*Complex.ofReal (Φ (v,θ,η,y)))*Complex.ofReal (a (v,θ,A (v,θ,η,y)))
      rw [hQ v (hv.trans_le (min_le_left b c)) θ w hθ,hh,(hW v θ η y hY).1]
    exact hJet s U₀ z j _ hLocal

end TuranConvex
