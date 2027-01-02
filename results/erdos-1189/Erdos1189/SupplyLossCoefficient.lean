module
public import Erdos1189.SupplyActualBins
public import Erdos1189.SupplyUpperPrimeBand
public import Erdos1189.PrimeBinSquareMass
public import Erdos1189.PrimeBinEventual
public import Erdos1189.PrimeBinReserve
public import Erdos1189.ScalarSupplyLosses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

theorem supply_actualDiscard_mass (X:ℕ) (P:PrimeBinParameters) :
    primeBinReciprocal (supplyActualDiscard X P)≤
      primeBinReciprocal P.reserve+primeBinReciprocal (droppedBinPrimes P)+
      primeBinReciprocal (primeListInterval P.hi (Real.sqrt (X:ℝ))) := by
  unfold supplyActualDiscard
  exact (primeBinReciprocal_union_le _ _).trans
    (add_le_add_left (primeBinReciprocal_union_le _ _) _)

theorem supply_primeCount_floor_ratio (δ:ℝ) (hδ:0<δ) :
    Tendsto (fun x:ℕ=>((Nat.primesLE ⌊(x:ℝ)^δ⌋₊).card:ℝ)/(⌊(x:ℝ)^δ⌋₊:ℝ)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hB⟩:=primeCountStep_global_upper
  have hx:Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have ht:Tendsto (fun x:ℕ=>K/((δ/2)*Real.log (x:ℝ))) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((Real.tendsto_log_atTop.comp hx).const_mul_atTop (by positivity))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun x=>by positivity)
  · filter_upwards [floor_power_log_lower δ hδ,
      ((tendsto_rpow_atTop hδ).comp hx).eventually_ge_atTop 6,
      eventually_ge_atTop (2:ℕ)] with x hlog hy hx2
    change (6:ℝ)≤(x:ℝ)^δ at hy
    let Y:=⌊(x:ℝ)^δ⌋₊
    have hY5:5≤Y:=by
      apply (Nat.le_floor_iff (by positivity)).mpr
      exact (show ((5:ℕ):ℝ)≤6 by norm_num).trans hy
    have hY0:0<(Y:ℝ):=by exact_mod_cast (show 0<Y by omega)
    have hL:0<Real.log (Y:ℝ):=Real.log_pos (by exact_mod_cast (show 1<Y by omega))
    have hB':((Nat.primesLE Y).card:ℝ)≤K*((Y:ℝ)/Real.log (Y:ℝ)):=by
      have h:=hB (Y:ℝ) (by exact_mod_cast hY5)
      rw [primeCountStep,Nat.floor_natCast,←Nat.primesLE_card_eq_primeCounting] at h
      exact h
    have hL':0<(δ/2)*Real.log (x:ℝ):=mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (show 1<x by omega)))
    change ((Nat.primesLE Y).card:ℝ)/(Y:ℝ)≤_
    calc
      _ ≤ (K*((Y:ℝ)/Real.log (Y:ℝ)))/(Y:ℝ):=div_le_div_of_nonneg_right hB' hY0.le
      _ = K/Real.log (Y:ℝ):=by field_simp
      _ ≤ _:=div_le_div_of_nonneg_left hK hL' hlog.2

/-- Actual seven-class loss coefficient, not an opaque supply assumption.
The reserve is exactly the paper's two control bands and optional
band chain, and all dropped/rounded bins come from the actual roster. -/
theorem supply_actual_coefficient_eventually (ε C:ℝ) (he:0<ε) (K:ConstructionParameters ε C)
    (a₀ a₁:ℝ) (L:List ℝ) (ha₀:0<a₀) (ha₁:0<a₁) (hL:∀ d∈L,0<d) :
    ∀ᶠ x:ℕ in atTop,∀ P:PrimeBinParameters,
      P.lo=(x:ℝ)^K.delta→P.mid=(x:ℝ)^K.alpha→P.hi=(x:ℝ)^(1/2-K.eta)→
      P.β=1+K.theta→P.threshold=⌈(x:ℝ)^(K.delta/2)⌉₊→P.h=K.h→
      P.reserve=actualBinReserve (x:ℝ) a₀ a₁ L→
      ∀ p:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P)
        P.h (retainedLargeIndex P).card→ℕ,
      (∀ a q,p (.prime a q)=retainedPrimeLabel P a q)→
      0≤supplyLossCoefficient x ⌊(x:ℝ)^K.delta⌋₊ (supplyActualDiscard x P) p ∧
      supplyLossCoefficient x ⌊(x:ℝ)^K.delta⌋₊ (supplyActualDiscard x P) p≤
        -Real.log (1-2*K.eta)+ε/64 := by
  have hδα:K.delta≤K.alpha:=by linarith [K.delta_gap,K.lam_gap,K.mu_gap,K.alpha_pos]
  have hαb:K.alpha≤1/2-K.eta:=by linarith [K.alpha_gap,K.eta_small]
  have hh:0<K.h:=K.eta_control.2.2.2.2.2.2.2
  have hNat:Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hR:=((tendsto_order.mp (actualBinReserve_reciprocal_tendsto a₀ a₁ L ha₀ ha₁ hL)).2 (ε/384) (by positivity))
  have hD:=actualPrimeBin_loss_eventually K.delta K.alpha (1/2-K.eta) K.theta K.h
    K.delta_pos hδα hαb K.theta_pos hh (ε/384) (by positivity)
  have hS:=retainedPrimeSquareMass_eventually K.delta (1/2-K.eta) (1+K.theta)
    K.delta_pos (hδα.trans hαb) (by linarith [K.theta_pos]) (ε/384) (by positivity)
  have hU:= (tendsto_order.mp (supply_upper_prime_band K.eta K.eta_pos (by linarith [K.eta_small]))).2
    (-Real.log (1-2*K.eta)+ε/384) (by linarith)
  have hPi:∀ᶠ x:ℕ in atTop,((Nat.primesLE ⌊(x:ℝ)^K.delta⌋₊).card:ℝ)/(⌊(x:ℝ)^K.delta⌋₊:ℝ)<ε/384:=
    (tendsto_order.mp (supply_primeCount_floor_ratio K.delta K.delta_pos)).2 _ (by positivity)
  have hY:= ((tendsto_rpow_atTop K.delta_pos).comp hNat).eventually_ge_atTop (384/ε+2)
  filter_upwards [hNat hR,hNat hD,hNat hS,hNat hU,hPi,hY] with x hR hD hS hU hPi hY
  intro P hlo hmid hhi hβ hth hh' hRes p hp
  change primeBinReciprocal (actualBinReserve (x:ℝ) a₀ a₁ L)<ε/384 at hR
  change (∑ q∈primeListInterval ((x:ℝ)^(1/2-K.eta)) (Real.sqrt (x:ℝ)),(q:ℝ)⁻¹)<
    -Real.log (1-2*K.eta)+ε/384 at hU
  change 384/ε+2≤(x:ℝ)^K.delta at hY
  let Y:=⌊(x:ℝ)^K.delta⌋₊
  have hYpos:0<Y:=by
    have hfloor:=Nat.lt_floor_add_one ((x:ℝ)^K.delta)
    have hPos:0<384/ε:=by positivity
    have hYreal:0<(Y:ℝ):=by change (x:ℝ)^K.delta<(Y:ℝ)+1 at hfloor;linarith
    exact_mod_cast hYreal
  have hSq:=supply_prime_square_tail x Y hYpos
  have hSq':1/(Y:ℝ)<ε/384:=by
    apply (div_lt_iff₀ (show 0<(Y:ℝ) by exact_mod_cast hYpos)).mpr
    have hfloor:=Nat.lt_floor_add_one ((x:ℝ)^K.delta)
    change (x:ℝ)^K.delta<(Y:ℝ)+1 at hfloor
    have hB:384/ε<(Y:ℝ):=by linarith
    have h:= (div_lt_iff₀ he).mp hB
    linarith
  have hDrop:=hD P hlo hmid hhi hβ hth hh'
  have hSquare:=hS P hlo hhi hβ
  have hDmass:=supply_actualDiscard_mass x P
  rw [hRes,hhi] at hDmass
  unfold primeBinReciprocal at hDmass hR hDrop
  simp only [one_div] at hDmass hR hDrop
  simp only [one_div] at hU
  unfold supplyLossCoefficient
  simp_rw [hp]
  change 0≤(∑ q∈supplyActualDiscard x P,1/(q:ℝ))+
    (∑ q∈supplyPrimeSquares x Y,1/(q:ℝ)^2)+
    (∑ a:RetainedPrimeBin P,(retainedPrimeMass P a)^2)+((Nat.primesLE Y).card:ℝ)/(Y:ℝ) ∧
    _≤_
  constructor
  · positivity
  · unfold retainedPrimeMass at hSquare
    dsimp only [Y] at hSq hSq'
    simp only [one_div] at hSq hSq' hSquare ⊢
    linarith only [hDmass,hR,hDrop,hU,hSq,hSq',hSquare,hPi]

end Erdos1189
