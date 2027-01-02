module
public import Erdos1189.ControlPrimeLabelsEventual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

noncomputable def ActualControlPrimeLabels.roster {P:PrimeBinParameters} {x a₀ a₁:ℝ} {L:List ℝ}
    (A:ActualControlPrimeLabels P x a₀ a₁ L) : Finset ℕ :=
  univ.image A.p

theorem ActualControlPrimeLabels.roster_prime {P:PrimeBinParameters} {x a₀ a₁:ℝ} {L:List ℝ}
    (A:ActualControlPrimeLabels P x a₀ a₁ L) : ∀ p∈A.roster,p.Prime := by
  intro p hp
  obtain ⟨i,_,rfl⟩:=mem_image.mp hp
  exact A.prime i

theorem ActualControlPrimeLabels.roster_contains {P:PrimeBinParameters} {x a₀ a₁:ℝ} {L:List ℝ}
    (A:ActualControlPrimeLabels P x a₀ a₁ L) (i:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P) P.h
      (retainedLargeIndex P).card) : A.p i∈A.roster := mem_image_of_mem _ (mem_univ _)

/-- True selected control/pattern primes are disjoint from all base
primes through the floor of y and all reserved optional labels. -/
theorem ActualControlPrimeLabels.roster_disjoint {P:PrimeBinParameters} {x a₀ a₁:ℝ} {L:List ℝ}
    (A:ActualControlPrimeLabels P x a₀ a₁ L) (Y:ℕ) (hY:(Y:ℝ)≤P.lo) :
    Disjoint (Nat.primesLE Y∪(reservedPrimeLabels x L).toFinset) A.roster := by
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨i,_,rfl⟩:=mem_image.mp hp'
  rcases mem_union.mp hp with h|h
  · have hh:(A.p i:ℝ)≤Y:=by exact_mod_cast (Nat.mem_primesLE.mp h).1
    exact (not_lt_of_ge (hh.trans hY)) (A.aboveBase i)
  · exact A.optionalAvoid i h

/-- Actual manuscript-selected prime labels with the stronger lower
power bounds, not merely the half-band lower endpoints. -/
structure ManuscriptControlLabels (P:PrimeBinParameters) (x δ η:ℝ) (L:List ℝ) where
  labels : ActualControlPrimeLabels P x (3*δ) (1/2-η/3) L
  rootLower : x^(2*δ)≤(labels.p .root:ℝ)
  codeLower : ∀ a v,x^(2*δ)≤(labels.p (.code a v):ℝ)
  switchLower : ∀ i,x^(1/2-η/2)≤(labels.p (.switch i):ℝ)
  disjointBaseOptional : Disjoint (Nat.primesLE ⌊x^δ⌋₊∪(reservedPrimeLabels x L).toFinset) labels.roster

theorem manuscript_control_labels_eventually (δ η β:ℝ) (h:ℕ) (L:List ℝ)
    (hδ:0<δ) (_hη:0<η) (hη1:η<1/20) (hδη:δ<η/10) (hβ:1<β)
    (hL₀:∀ d∈L,3*δ≠d) (hL₁:∀ d∈L,1/2-η/3≠d) :
    ∀ᶠ x:ℝ in atTop,∀ P:PrimeBinParameters,
      P.lo=x^δ→P.hi=x^(1/2-η)→P.β=β→P.h=h→P.reserve=actualBinReserve x (3*δ) (1/2-η/3) L→
      Nonempty (ManuscriptControlLabels P x δ η L) := by
  have hA:=actual_control_prime_labels_eventually δ (1/2-η) β (3*δ) (1/2-η/3) h L
    hδ (by linarith) hβ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hL₀ hL₁
  filter_upwards [hA,power_band_separation (show 2*δ<3*δ by linarith),
    power_band_separation (show 1/2-η/2<1/2-η/3 by linarith),eventually_gt_atTop (1:ℝ)] with x hA h0 h1 hx
  intro P hlo hhi hRatio hDim hR
  obtain ⟨A⟩:=hA P hlo hhi hRatio hDim hR
  have hY:(⌊x^δ⌋₊:ℝ)≤P.lo:=by rw [hlo];exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  exact ⟨⟨A,(h0.trans A.rootBounds.1).le,fun a v=>(h0.trans (A.codeBounds a v).1).le,
    fun i=>(h1.trans (A.switchBounds i).1).le,A.roster_disjoint _ hY⟩⟩

end Erdos1189
