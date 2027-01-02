module
public import Erdos1189.ControlPrimeLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

/-- Every selected physical coordinate is a genuine prime, with its
literal interval bounds, and misses all optional auxiliary primes. -/
theorem actual_control_prime_labels_properties (P:PrimeBinParameters) (x a₀ a₁:ℝ) (L:List ℝ)
    (hx:1<x) (hR:P.reserve=actualBinReserve x a₀ a₁ L)
    (h1:1+Fintype.card (RetainedPrimeBin P)*P.h≤(optionalBand (x^a₀)).card)
    (h2:(retainedLargeIndex P).card≤(optionalBand (x^a₁)).card)
    (hd:Disjoint (optionalBand (x^a₀)) (optionalBand (x^a₁)))
    (hA:Disjoint (optionalBand (x^a₀)) (reservedPrimeLabels x L).toFinset)
    (hB:Disjoint (optionalBand (x^a₁)) (reservedPrimeLabels x L).toFinset) :
    ∃ p:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P) P.h (retainedLargeIndex P).card→ℕ,
      Function.Injective p ∧ (∀ i,(p i).Prime ∧ p i∉(reservedPrimeLabels x L).toFinset) ∧
      x^a₀/2<(p .root:ℝ) ∧ (p .root:ℝ)≤x^a₀ ∧
      (∀ a v,x^a₀/2<(p (.code a v):ℝ) ∧ (p (.code a v):ℝ)≤x^a₀) ∧
      (∀ i,x^a₁/2<(p (.switch i):ℝ) ∧ (p (.switch i):ℝ)≤x^a₁) ∧
      (∀ a q,p (.prime a q)=retainedPrimeLabel P a q) := by
  obtain ⟨p,hp,hroot,hcode,hswitch,hprime⟩:=actual_control_prime_labels P x a₀ a₁ L hR h1 h2 hd
  have h0:0≤x^a₀:=Real.rpow_nonneg (by linarith) _
  have h1':0≤x^a₁:=Real.rpow_nonneg (by linarith) _
  have hm0 (r:ℕ) (hr:r∈optionalBand (x^a₀)):=
    (primeListInterval_mem (by positivity :0≤x^a₀/2) h0).mp hr
  have hm1 (r:ℕ) (hr:r∈optionalBand (x^a₁)):=
    (primeListInterval_mem (by positivity :0≤x^a₁/2) h1').mp hr
  refine ⟨p,hp,?_,(hm0 _ hroot).2.1,(hm0 _ hroot).2.2,fun a v=>(hm0 _ (hcode a v)).2,
    fun i=>(hm1 _ (hswitch i)).2,hprime⟩
  intro i
  cases i with
  | root=>exact ⟨(hm0 _ hroot).1,fun h=>disjoint_left.mp hA hroot h⟩
  | code a v=>exact ⟨(hm0 _ (hcode a v)).1,fun h=>disjoint_left.mp hA (hcode a v) h⟩
  | switch i=>exact ⟨(hm1 _ (hswitch i)).1,fun h=>disjoint_left.mp hB (hswitch i) h⟩
  | prime a q=>
    rw [hprime]
    have hu:=rawPrimeBin_prime_range P a.val (roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q))
    exact ⟨hu.1,fun h=>hu.2.1 (by rw [hR,actualBinReserve];exact mem_union_right _ h)⟩

end Erdos1189
