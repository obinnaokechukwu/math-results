module
public import TuranConvex.ManuscriptAngularJetPolynomials
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter
open scoped BigOperators Topology ContDiff
namespace TuranConvex

/-- A scalar parameter function times one fixed (observer-dependent)
normal polynomial has polynomial jets, without any compact cutoff. -/
public theorem manuscript_separated_angular_jet_polynomials {Θ : Type*} {d : ℕ}
    (W : Set (Fin d → ℝ)) (U : Θ → ℝ → ℝ)
    (P : MvPolynomial (Fin d) (Θ → ℝ))
    (hU : ∀ (θ : Θ) (n : ℕ), ContDiffAt ℝ n (U θ) 0) :
    ManuscriptAngularJetPolynomials W (fun θ w s =>
      U θ s*MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : Θ => ℝ) θ) w P) := by
  constructor
  · intro θ w _ n
    exact (hU θ n).mul contDiffAt_const
  · intro n
    refine ⟨P*MvPolynomial.C (fun θ => iteratedDeriv n (U θ) 0),fun θ w _ => ?_⟩
    rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C]
    change MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : Θ => ℝ) θ) w P *
      iteratedDeriv n (U θ) 0 = _
    let c := MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : Θ => ℝ) θ) w P
    change c*iteratedDeriv n (U θ) 0=iteratedDeriv n (fun s => U θ s*c) 0
    rw [show (fun s => U θ s*c)=(fun s => c*U θ s) from funext (fun s => mul_comm _ _),
      iteratedDeriv_const_mul_field]

/-- The property of the jets depends only on the actual local path,
not on the extension/patch away from zero. -/
public theorem ManuscriptAngularJetPolynomials.congr_germ {Θ : Type*} {d : ℕ}
    {W : Set (Fin d → ℝ)} {f g : Θ → (Fin d → ℝ) → ℝ → ℝ}
    (hf : ManuscriptAngularJetPolynomials W f)
    (h : ∀ θ w, w∈W → g θ w =ᶠ[𝓝 0] f θ w) :
    ManuscriptAngularJetPolynomials W g := by
  constructor
  · exact fun θ w hw n => (hf.smooth θ w hw n).congr_of_eventuallyEq (h θ w hw)
  · intro n
    obtain ⟨P,hP⟩ := hf.jet n
    exact ⟨P,fun θ w hw => (hP θ w hw).trans (((h θ w hw).iteratedDeriv n).eq_of_nhds).symm⟩

public theorem manuscript_angular_jet_polynomials_finset_sum {Θ ι : Type*} {d : ℕ}
    (W : Set (Fin d → ℝ)) (s : Finset ι)
    (f : ι → Θ → (Fin d → ℝ) → ℝ → ℝ)
    (h : ∀ i∈s, ManuscriptAngularJetPolynomials W (f i)) :
    ManuscriptAngularJetPolynomials W (fun θ w t => ∑ i∈s,f i θ w t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz := manuscript_separated_angular_jet_polynomials W (fun (_ : Θ) (_ : ℝ) => 0) 0
      (fun _ _ => contDiffAt_const)
    simpa only [Finset.sum_empty,zero_mul] using hz
  | @insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1.add hs

/-- Specialize the observer carrier (e.g. the actual unit sphere) or
restrict the normal set; the angular polynomial proof is unchanged. -/
public theorem ManuscriptAngularJetPolynomials.restrict_observer_normal
    {Θ Ξ : Type*} {d : ℕ} {U W : Set (Fin d → ℝ)}
    {f : Θ → (Fin d → ℝ) → ℝ → ℝ}
    (hf : ManuscriptAngularJetPolynomials W f) (h : U ⊆ W) (g : Ξ → Θ) :
    ManuscriptAngularJetPolynomials U (fun ξ w => f (g ξ) w) := by
  let m : (Θ→ℝ) →+* (Ξ→ℝ) :=
    RingHom.pi (fun ξ : Ξ => Pi.evalRingHom (fun _ : Θ => ℝ) (g ξ))
  constructor
  · exact fun ξ w hw n => hf.smooth (g ξ) w (h hw) n
  · intro n
    obtain ⟨P,hP⟩ := hf.jet n
    refine ⟨MvPolynomial.map m P,fun ξ w hw => ?_⟩
    rw [MvPolynomial.eval₂_map]
    exact hP (g ξ) w (h hw)

end TuranConvex
