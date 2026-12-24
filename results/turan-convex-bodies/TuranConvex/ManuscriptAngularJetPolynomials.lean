module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Real normal-coordinate polynomial jets, with a single polynomial
over all observer directions at each order. The coefficient ring can
store the genuine observer-dependent scalar denominators. -/
public structure ManuscriptAngularJetPolynomials {Θ : Type*} {d : ℕ}
    (W : Set (Fin d → ℝ)) (f : Θ → (Fin d → ℝ) → ℝ → ℝ) : Prop where
  smooth (θ : Θ) (w : Fin d → ℝ) (hw : w ∈ W) (n : ℕ) : ContDiffAt ℝ n (f θ w) 0
  jet (n : ℕ) : ∃ P : MvPolynomial (Fin d) (Θ → ℝ), ∀ θ w, w ∈ W →
    MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : Θ => ℝ) θ) w P =
      iteratedDeriv n (f θ w) 0

public theorem ManuscriptAngularJetPolynomials.deriv {Θ : Type*} {d : ℕ}
    {W : Set (Fin d → ℝ)} {f : Θ → (Fin d → ℝ) → ℝ → ℝ}
    (hf : ManuscriptAngularJetPolynomials W f) :
    ManuscriptAngularJetPolynomials W (fun θ w => deriv (f θ w)) := by
  constructor
  · intro θ w hw n
    have hn : (n:ℕ∞ω)+1≤((n+1:ℕ):ℕ∞ω) :=
      le_of_eq (by rw [Nat.cast_add,Nat.cast_one])
    exact (hf.smooth θ w hw (n+1)).derivWithin hn
  · intro n
    obtain ⟨P,hP⟩ := hf.jet (n+1)
    exact ⟨P,fun θ w hw => by simpa only [iteratedDeriv_succ'] using hP θ w hw⟩

public theorem ManuscriptAngularJetPolynomials.add {Θ : Type*} {d : ℕ}
    {W : Set (Fin d → ℝ)} {f g : Θ → (Fin d → ℝ) → ℝ → ℝ}
    (hf : ManuscriptAngularJetPolynomials W f) (hg : ManuscriptAngularJetPolynomials W g) :
    ManuscriptAngularJetPolynomials W (fun θ w s => f θ w s+g θ w s) := by
  constructor
  · intro θ w hw n
    exact (hf.smooth θ w hw n).add (hg.smooth θ w hw n)
  · intro n
    obtain ⟨P,hP⟩ := hf.jet n
    obtain ⟨Q,hQ⟩ := hg.jet n
    refine ⟨P+Q,fun θ w hw => ?_⟩
    rw [MvPolynomial.eval₂_add,hP θ w hw,hQ θ w hw]
    exact (iteratedDeriv_fun_add (hf.smooth θ w hw n) (hg.smooth θ w hw n)).symm

public theorem ManuscriptAngularJetPolynomials.mul {Θ : Type*} {d : ℕ}
    {W : Set (Fin d → ℝ)} {f g : Θ → (Fin d → ℝ) → ℝ → ℝ}
    (hf : ManuscriptAngularJetPolynomials W f) (hg : ManuscriptAngularJetPolynomials W g) :
    ManuscriptAngularJetPolynomials W (fun θ w s => f θ w s*g θ w s) := by
  classical
  constructor
  · intro θ w hw n
    exact (hf.smooth θ w hw n).mul (hg.smooth θ w hw n)
  · intro n
    choose P hP using hf.jet
    choose Q hQ using hg.jet
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : MvPolynomial (Fin d) (Θ→ℝ)) *
      P i*Q (n-i),fun θ w hw => ?_⟩
    rw [iteratedDeriv_fun_mul (hf.smooth θ w hw n) (hg.smooth θ w hw n)]
    change (MvPolynomial.eval₂Hom (Pi.evalRingHom (fun _ : Θ => ℝ) θ) w)
      (∑ i ∈ Finset.range (n+1), (n.choose i : MvPolynomial (Fin d) (Θ→ℝ)) *
      P i*Q (n-i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,map_natCast,MvPolynomial.coe_eval₂Hom,hP _ θ w hw,hQ _ θ w hw]

public theorem ManuscriptAngularJetPolynomials.uniform_degree {Θ : Type*} {d : ℕ}
    {W : Set (Fin d → ℝ)} {f : Θ → (Fin d → ℝ) → ℝ → ℝ}
    (hf : ManuscriptAngularJetPolynomials W f) (n : ℕ) :
    ∃ N : ℕ, ∀ θ : Θ, ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ N ∧
      ∀ w ∈ W, MvPolynomial.eval w P=iteratedDeriv n (f θ w) 0 := by
  obtain ⟨P,hP⟩ := hf.jet n
  refine ⟨P.totalDegree,fun θ => ⟨MvPolynomial.map (Pi.evalRingHom (fun _ : Θ => ℝ) θ) P,?_,?_⟩⟩
  · classical
    rw [MvPolynomial.totalDegree,MvPolynomial.totalDegree]
    exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  · intro w hw
    rw [MvPolynomial.eval_map]
    exact hP θ w hw

end TuranConvex
