module
public import Erdos1189.TableMultiplierNumerics
public import Erdos1189.ConstructionRoster
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

/-- The literal control-coordinate prime labels and balanced
row multiplicities provide all physical divisor capacities
simultaneously, as well as every actual product cutoff. -/
theorem actual_control_capacity_eventually (δ η μ K:ℝ)
    (hδ:0<δ) (hη:0<η) (hμ:0<μ) (hK:0 ≤ K)
    (hδsmall:3 * δ<η/3) (hμsmall:2 * μ<4 * η/3) (hηsmall:η<1/20) :
    ∀ᶠ z:ℝ in atTop,
      ∀ (I:Type*) (Q:I → Type*) (b h:ℕ) (large:Fin b↪I)
        (p:ConstructionCoordinate I Q h b → ℕ) (l:I → ℕ)
        (c:∀a,Q a → Fin h → ℕ),
      (b:ℝ) ≤ K * Real.log z →
      z^(2 * δ) ≤ (p .root:ℝ) → (p .root:ℝ) ≤ z^(3 * δ) →
      (∀ a v,(p (.code a v):ℝ) ≤ z^(3 * δ)) →
      (∀ i,(p (.switch i):ℝ) ≤ z^(1/2-η/3)) →
      (∀ a q,(p (.prime a q):ℝ) ≤ z^(1/2-η)) →
      (∀ a q v,c a q v ≤ p (.prime a q)) →
      let Y:=⌊z^δ⌋₊
      let X:=⌊z^(1/2:ℝ)⌋₊
      let V:=⌊z^(2 * μ)⌋₊
      let D:=⌊z^μ⌋₊
      let x:=⌊z⌋₊
      (Y+1 ≤ p .root-b ∧ p .root-b ≤ (boundedBaseDivisors Y X).card) ∧
      (∀ a v,p (.code a v)-l a ≤ (boundedBaseDivisors Y X).card) ∧
      (∀ i,p (.switch i)-1 ≤ (boundedBaseDivisors Y X).card) ∧
      (∀ a q v,c a q v ≤ (boundedBaseDivisors Y X).card) ∧
      D ≤ (boundedBaseDivisors Y V).card ∧
      p .root ≤ X ∧ (∀ a v,p (.code a v) ≤ X) ∧
      (∀ i,p .root * p (.switch i) ≤ X) ∧
      (∀ a q v,p (.code a v) * p (.prime a q) ≤ X) ∧
      (∀ i j:Fin b,∀ q:Q (large j),p (.switch i) * p (.prime (large j) q) * V ≤ x) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    table_control_numerics_eventually δ η μ K hδ hη hμ hK hδsmall hμsmall hηsmall] with z hz hR
  dsimp only at hR
  obtain ⟨hRoot,hCode,hSwitch,hPrime,hDiv,hRootProd,hCodeProd,hSwitchProd⟩:=hR
  intro I Q b h large p l c hb hr hr' hs ht hp hc
  dsimp only
  refine ⟨hRoot _ _ hr hr' hb,?_,?_,?_,?_,(hCode _ hr').2,?_,?_,?_,?_⟩
  · intro a v
    exact (Nat.sub_le _ _).trans (hCode _ (hs a v)).1
  · intro i
    exact (Nat.sub_le _ _).trans (hSwitch _ (ht i))
  · intro a q v
    exact (hc a q v).trans (hPrime _ (hp a q))
  · exact hDiv _ (Nat.floor_le (Real.rpow_nonneg (by linarith:0 ≤ z) _))
  · intro a v
    exact (hCode _ (hs a v)).2
  · intro i
    exact hRootProd _ _ hr' (ht i)
  · intro a q v
    exact hCodeProd _ _ (hs a v) (hp a q)
  · intro i j q
    exact hSwitchProd _ _ (ht i) (hp (large j) q)

end Erdos1189
