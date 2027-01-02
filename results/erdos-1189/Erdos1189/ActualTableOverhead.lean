module
public import Erdos1189.PhysicalControlOverhead
public import Erdos1189.ActualPrimeBinRoster
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

/-- Exact physical table count, derived from genuine prime labels,
their global injectivity, and the true five-block row roster. -/
theorem actual_table_overhead_eventually (δ η μ K ε:ℝ) (h:ℕ)
    (hδ:0<δ) (hη:0<η) (hηsmall:η<1/20)
    (hδsmall:3*δ<η/3) (hμsmall:μ<η/2)
    (hK:0≤K) (hε:0<ε) :
    ∀ᶠ z:ℝ in atTop,
      ∀ (P:PrimeBinParameters) (b:ℕ),
        P.h=h→(Fintype.card (RetainedPrimeBin P):ℝ)≤K*Real.log z→
        ∀ (large:Fin b↪RetainedPrimeBin P)
          (root:ℕ) (s:RetainedPrimeBin P→Fin P.h→ℕ) (t:Fin b→ℕ)
          (l:RetainedPrimeBin P→ℕ) (c:∀a,RetainedPrimeCode P a→Fin P.h→ℕ)
          (W:Fin b→ℕ),
        (root:ℝ)≤z^(3*δ)→
        (∀ a v,(s a v:ℝ)≤z^(3*δ))→
        (∀ i,(t i:ℝ)≤z^(1/2-η/3))→
        (∀ a q,(∑ v,c a q v)≤retainedPrimeLabel P a q)→
        P.hi=z^(1/2-η)→
        (Fintype.card (ConstructionControl large root s t l ⌊z^μ⌋₊ c W):ℝ)+
          primePowerCost (basePeriod ⌊z^δ⌋₊)<ε*z := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    physical_control_overhead_eventually δ η μ K ε h hδ hη hηsmall hδsmall hμsmall hK hε] with z hz hR
  intro P b hh hn large root s t l c W hr hs ht hc hhi
  let I:=RetainedPrimeBin P
  let Q:=RetainedPrimeCode P
  let Y:=⌊z^δ⌋₊
  let D:=⌊z^μ⌋₊
  let Smax:=⌊z^(3*δ)⌋₊
  let Tmax:=⌊z^(1/2-η/3)⌋₊
  let Pmax:=⌊z^(1/2-η)⌋₊
  have hp (a:I) (q:Q a):0<retainedPrimeLabel P a q ∧ retainedPrimeLabel P a q≤Pmax:=by
    have hMem:retainedPrimeLabel P a q∈rawPrimeBin P a.val:=
      roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q)
    have hLabel:=rawPrimeBin_prime_range P a.val hMem
    exact ⟨hLabel.1.pos,Nat.le_floor (hhi ▸ hLabel.2.2.2)⟩
  have hN:=total_bin_primes_le (retainedPrimeLabel P) Pmax (retainedPrimeLabel_inj P) hp
  have hCard:=constructionControl_card_bound (Q:=Q) (large:=large) root s t l D c W
    Smax Tmax Pmax (fun a v=>Nat.le_floor (hs a v)) (fun i=>Nat.le_floor (ht i))
    (fun a q=>(hc a q).trans (hp a q).2) hN
  have hB:Fintype.card (Fin b)≤Fintype.card I:=Fintype.card_le_of_embedding large
  have hb:b≤Fintype.card I:=by simpa only [Fintype.card_fin] using hB
  have hBase:=base_primePowerCost_bound Y
  have hCard' : Fintype.card (ConstructionControl large root s t l D c W)≤
      root+Fintype.card I*h*Smax+b*Tmax+Pmax*Pmax+b*D*Pmax:=
    hCard.trans_eq (by rw [hh])
  have hm:=Nat.add_le_add hCard' hBase
  have hz0:0≤z:=by linarith
  have hTotal:=hR (Fintype.card I) b root Y Smax Tmax Pmax D _
    hn hb hr (Nat.floor_le (Real.rpow_nonneg hz0 _))
    (Nat.floor_le (Real.rpow_nonneg hz0 _)) (Nat.floor_le (Real.rpow_nonneg hz0 _))
    (Nat.floor_le (Real.rpow_nonneg hz0 _)) (Nat.floor_le (Real.rpow_nonneg hz0 _)) hm
  push_cast at hTotal
  exact hTotal

end Erdos1189
