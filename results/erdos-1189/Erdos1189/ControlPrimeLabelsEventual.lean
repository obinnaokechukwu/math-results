module
public import Erdos1189.ControlPrimeLabelsProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

/-- All physical labels selected from the same original finite bins
and genuine reserved sets. The auxiliary-disjoint lower cutoff is
included for the later multiplier construction. -/
structure ActualControlPrimeLabels (P:PrimeBinParameters) (x a₀ a₁:ℝ) (L:List ℝ) where
  p : ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P) P.h (retainedLargeIndex P).card→ℕ
  injective : Function.Injective p
  prime : ∀ i,(p i).Prime
  optionalAvoid : ∀ i,p i∉(reservedPrimeLabels x L).toFinset
  aboveBase : ∀ i,P.lo<(p i:ℝ)
  rootBounds : x^a₀/2<(p .root:ℝ) ∧ (p .root:ℝ)≤x^a₀
  codeBounds : ∀ a v,x^a₀/2<(p (.code a v):ℝ) ∧ (p (.code a v):ℝ)≤x^a₀
  switchBounds : ∀ i,x^a₁/2<(p (.switch i):ℝ) ∧ (p (.switch i):ℝ)≤x^a₁
  pattern : ∀ a q,p (.prime a q)=retainedPrimeLabel P a q

theorem actual_control_prime_labels_eventually (δ b β a₀ a₁:ℝ) (h:ℕ) (L:List ℝ)
    (hδ:0<δ) (hδb:δ≤b) (hβ:1<β) (hδa₀:δ<a₀) (hδa₁:δ<a₁)
    (ha₀:a₀<1/2) (ha₁:a₁<1/2) (hne:a₀≠a₁)
    (hL₀:∀ d∈L,a₀≠d) (hL₁:∀ d∈L,a₁≠d) :
    ∀ᶠ x:ℝ in atTop,∀ P:PrimeBinParameters,
      P.lo=x^δ→P.hi=x^b→P.β=β→P.h=h→P.reserve=actualBinReserve x a₀ a₁ L→
      Nonempty (ActualControlPrimeLabels P x a₀ a₁ L) := by
  filter_upwards [controlPrime_capacity_eventually δ b β a₀ a₁ h hδ hδb hβ (hδ.trans hδa₀) (hδ.trans hδa₁),
    controlBand_disjoint_eventually a₀ a₁ hne,controlBand_optional_disjoint_eventually a₀ L ha₀ hL₀,
    controlBand_optional_disjoint_eventually a₁ L ha₁ hL₁,
    power_band_separation hδa₀,power_band_separation hδa₁,eventually_gt_atTop (1:ℝ)] with x hCap hd hA hB hSep₀ hSep₁ hx
  intro P hlo hhi hRatio hDim hR
  obtain ⟨h1,h2⟩:=hCap P hlo hhi hRatio hDim
  obtain ⟨p,hp,hPrime,hrootLo,hrootHi,hcode,hswitch,hprime⟩:=
    actual_control_prime_labels_properties P x a₀ a₁ L hx hR h1 h2 hd hA hB
  refine ⟨⟨p,hp,fun i=>(hPrime i).1,fun i=>(hPrime i).2,?_,⟨hrootLo,hrootHi⟩,hcode,hswitch,hprime⟩⟩
  intro i
  rw [hlo]
  cases i with
  | root=>exact hSep₀.trans hrootLo
  | code a v=>exact hSep₀.trans (hcode a v).1
  | switch i=>exact hSep₁.trans (hswitch i).1
  | prime a q=>
    rw [hprime,←hlo]
    exact (rawPrimeBin_prime_range P a.val (roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q))).2.2.1

end Erdos1189
