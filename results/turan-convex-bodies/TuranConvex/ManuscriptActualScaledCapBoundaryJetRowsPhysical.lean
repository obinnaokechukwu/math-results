module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptActualFiniteScaledCapCoefficientEstimate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
import TuranConvex.ManuscriptActualScaledCapChartSmooth
import TuranConvex.ManuscriptSmoothExpJointAffineGermJetRows
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.NormNum

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace TuranConvex

/-- Actual scaled cap boundary derivative rows. Each pointwise jet is
the genuine jet of the same ambient phase-amplitude germ, and its
fixed coefficient is bounded by the actual scalar annular IBP.
The cap chart's smooth extension is used only off physical support. -/
public theorem manuscript_actual_scaled_cap_boundary_jet_rows_physical
    (d m n : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j))
    (ε : ℝ) (hε : |ε|=1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let U := ℝ × E × E
    let V := ℝ × E × E × ℝ × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    ∀ (q a : U → ℝ), (∀ j : ℕ, ContDiff ℝ j a) →
      ∀ b : ℝ, 0<b →
      (∀ (s : ℝ), |s|<b → ∀ θ w : E, ‖θ‖=1 →
        q (s,θ,w)=inner ℝ θ (X s w)/h s θ) →
      ∃ Φ : V → ℝ, ∃ W : ℝ × ℝ → ℝ, ∃ C : ℕ → ℕ → V → ℂ, ∃ δ>0,
        (∀ n : ℕ, ContDiff ℝ n Φ ∧ ContDiff ℝ n W) ∧
        (∀ j p n : ℕ, ContDiff ℝ n (C j p)) ∧
        (∀ R : ℝ, tsupport (fun w : ℝ => W (R,w))⊆Icc (1/2:ℝ) (9/8)) ∧
        (∀ R w : ℝ, |R*w|≤3/4 →
          W (R,w)=w^n/k (R*w)*manuscriptLatitudeCapMask (k (R*w))*
            manuscriptCapDyadicAnnularCutoff w) ∧
        (∀ j p N : ℕ, ∃ B≥0, ∀ s : ℝ, |s|<δ → ∀ θ η : E,
          ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
          ∀ R : ℝ, 0<R → R≤2/3 → ∀ ν : ℝ, ν≠0 →
          ‖∫ w : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*
              Complex.ofReal (Φ (s,θ,η,R,w))) *
              (Complex.ofReal (W (R,w))*C j p (s,θ,η,R,w))‖ ≤ B*min 1 ((|ν|⁻¹)^N)) ∧
        ∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
          ∀ R : ℝ, 0<R → R≤2/3 → ∀ w : ℝ, |R*w|≤3/4 → ∀ (z : ℂ) (j : ℕ),
            let u := (ε*k (R*w)) • θ+(R*w) • η
            iteratedDeriv j (fun v : ℝ => Complex.exp (z*Complex.ofReal (q (v,θ,u)))*
              Complex.ofReal (a (v,θ,u))) s =
              Complex.exp (z*Complex.ofReal ε)*
                (Complex.exp ((z*Complex.ofReal (R^2))*Complex.ofReal (Φ (s,θ,η,R,w)))*
                  ∑ p ∈ Finset.range (j+1),
                    (z*Complex.ofReal (R^2))^p*C j p (s,θ,η,R,w)) := by
  intro E U V p G h X k q a ha b hb hQ
  obtain ⟨Φ,W,c,hc,hSmooth,hSupp,hW,hPhase,hEst⟩ :=
    manuscript_actual_finite_scaled_cap_coefficient_estimate d m n P he ε hε
  obtain ⟨A,hA,hChart⟩ := manuscript_actual_scaled_cap_chart_smooth (E := E) ε
  let amp : V → ℂ := fun u => Complex.ofReal (a (u.1,u.2.1,A u))
  have hAmp (j : ℕ) : ContDiff ℝ j amp :=
    Complex.ofRealCLM.contDiff.comp ((ha j).comp
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (hA j))))
  obtain ⟨C,hC,hGerm⟩ :=
    manuscript_smooth_exp_joint_affine_germ_jet_rows Φ amp (fun n => (hSmooth n).1) hAmp
  refine ⟨Φ,W,C,min b c,lt_min hb hc,hSmooth,hC,hSupp,hW,?_,?_⟩
  · intro j p N
    obtain ⟨B,hB,hAll⟩ := hEst (C j p) (hC j p) N
    exact ⟨B,hB,fun s hs θ η hθ hη ho R hR hR₂ ν hν =>
      hAll s (hs.trans_le (min_le_right b c)) θ η hθ hη ho R hR hR₂ ν hν⟩
  · intro s hs θ η hθ hη ho R hR hR₂ w hw z j u
    let U₀ : E × E × ℝ × ℝ := (θ,η,R,w)
    let q₀ := fun v : ℝ => q (v,θ,u)
    let a₀ := fun v : ℝ => Complex.ofReal (a (v,θ,u))
    let b₀ := fun v : ℝ => Φ (v,U₀)
    let A₀ := fun v : ℝ => amp (v,U₀)
    have hcont : Tendsto (fun v : ℝ => |v|) (𝓝 s) (𝓝 |s|) :=
      (continuous_abs.continuousAt : ContinuousAt (fun v : ℝ => |v|) s).tendsto
    have hN : ∀ᶠ v in 𝓝 s, |v|<min b c :=
      hcont.eventually (gt_mem_nhds hs)
    have hq₀ : q₀ =ᶠ[𝓝 s] fun v => ε+R^2*b₀ v := by
      filter_upwards [hN] with v hv
      change q (v,θ,u)=ε+R^2*Φ (v,U₀)
      rw [hQ v (hv.trans_le (min_le_left b c)) θ u hθ]
      exact hPhase v (hv.trans_le (min_le_right b c)) θ η hθ hη ho R hR hR₂ w
        (hw.trans (by norm_num))
    have ha₀ : a₀ =ᶠ[𝓝 s] A₀ := by
      apply Filter.Eventually.of_forall
      intro v
      change Complex.ofReal (a (v,θ,u))=Complex.ofReal (a (v,θ,A (v,θ,η,R,w)))
      rw [hChart v θ η R w hw]
    exact hGerm s U₀ ε (R^2) z j q₀ a₀ hq₀ ha₀

end TuranConvex
