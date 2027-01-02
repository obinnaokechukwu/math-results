module
public import Erdos1189.SupplyActualSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

/-- Actual Lemma 5.2 together with mandatory retention. The only varying
labels accepted here are the genuine control-prime injection extending
the actual retained bin codes. In particular neither count nor mass
nor richness of these literal integer rows is assumed. -/
theorem rich_actual_supply_eventually (ε C J:ℝ) (he:0<ε) (hC:0<C) (hJ:0≤J)
    (K:ConstructionParameters ε C)
    (hSmooth:∀ X:ℕ,4≤X→∀ z:ℝ,2≤z→∀ T:Finset ℕ,
      (∀ n∈T,0<n∧n≤X∧n.primeFactors⊆Nat.primesLE ⌊z⌋₊)→
      (T.card:ℝ)≤Real.sqrt (X:ℝ)+4*(X:ℝ)/Real.log (X:ℝ)*(Real.log z+J) ∧
      reciprocalMass T≤C*Real.log z)
    (a₀ a₁:ℝ) (L:List ℝ) (ha₀:0<a₀) (ha₁:0<a₁) (hL:∀ d∈L,0<d) :
    ∀ᶠ x:ℕ in atTop,∀ P:PrimeBinParameters,
      P.lo=(x:ℝ)^K.delta→P.mid=(x:ℝ)^K.alpha→P.hi=(x:ℝ)^(1/2-K.eta)→
      P.β=1+K.theta→P.threshold=⌈(x:ℝ)^(K.delta/2)⌉₊→P.h=K.h→
      P.reserve=actualBinReserve (x:ℝ) a₀ a₁ L→
      ∀ p:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P)
        P.h (retainedLargeIndex P).card→ℕ,
      Function.Injective p→(∀ i,(p i).Prime)→
      (∀ a q,p (.prime a q)=retainedPrimeLabel P a q)→
      let Y:=⌊(x:ℝ)^K.delta⌋₊
      let H:=⌊(x:ℝ)^K.lam⌋₊
      let u:RetainedPrimeBin P→ℕ:=fun a=>rawPrimeBinEnd P a.val
      let large:=retainedLargeEmbedding P
      ((1-Real.log 2-ε/2)*(x:ℝ)≤
        (supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card) ∧
      ((3/2-Real.log 2-ε/2)*Real.log (x:ℝ)≤
        reciprocalMass (supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p)) ∧
      (((supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)≤ε*(x:ℝ)/2) ∧
      ((3/2-Real.log 2-ε)*Real.log (x:ℝ)≤
        reciprocalMass (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p)) := by
  have hNat:Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hLog:=Real.tendsto_log_atTop.comp hNat
  have hFloor:Tendsto (fun x:ℕ=>(⌊(x:ℝ)^K.delta⌋₊:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop K.delta_pos).comp hNat))
  have hRough:=supply_rough_o_count (fun x:ℕ=>(⌊(x:ℝ)^K.delta⌋₊:ℝ)) hFloor (ε/4) (by positivity)
  let M:ℝ:=(1+K.theta)^K.h
  have hM:0<M:=pow_pos (by linarith [K.theta_pos]) _
  have hM1:1≤M:=one_le_pow₀ (by linarith [K.theta_pos])
  have hRate:Tendsto (fun x:ℕ=>Real.log (x:ℝ)/(x:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hNat
  have hLogLog:Tendsto (fun x:ℕ=>Real.log (Real.log (x:ℝ))/Real.log (x:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLog
  have hMarginLog:Tendsto (fun x:ℕ=>(1+Real.log M)/Real.log (x:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hLog
  filter_upwards [supply_actual_coefficient_eventually ε C he K a₀ a₁ L ha₀ ha₁ hL,
    scalar_supply_losses_eventually ε C J he hC.le hJ K,
    scalar_available_lower_eventually ε he,hRough,
    hLog.eventually_ge_atTop (4/ε),hLog.eventually_ge_atTop 1,
    (tendsto_order.mp hRate).2 (1/M) (by positivity),
    (tendsto_order.mp hLogLog).2 (ε/4) (by positivity),
    (tendsto_order.mp hMarginLog).2 (ε/4) (by positivity),
    eventually_ge_atTop (4:ℕ)] with x hB hScalar hAvail hRough hCardTail hL1 hThreshold hLogLog hMarginLog hx
  change 4/ε≤Real.log (x:ℝ) at hCardTail
  change 1≤Real.log (x:ℝ) at hL1
  intro P hlo hmid hhi hβ hTh hh hRes p hp hPrime hLabels
  let Y:=⌊(x:ℝ)^K.delta⌋₊
  let H:=⌊(x:ℝ)^K.lam⌋₊
  let u:RetainedPrimeBin P→ℕ:=fun a=>rawPrimeBinEnd P a.val
  let large:=retainedLargeEmbedding P
  let Z:ℝ:=(x:ℝ)^K.alpha
  let D:=supplyActualDiscard x P
  have hx1:1<x:=by omega
  have hxR:1<(x:ℝ):=by exact_mod_cast hx1
  have hx0:0<(x:ℝ):=by linarith
  have hl:0<Real.log (x:ℝ):=Real.log_pos hxR
  obtain ⟨hY,hH,hZ,hMargin,hScalar⟩:=hScalar
  have hYZ:(Y:ℝ)≤Z:=(Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hxR.le (by linarith [K.delta_gap,K.lam_gap,K.mu_gap,K.alpha_pos]))
  have hY0:0<Y:=by omega
  have hD:∀ q∈D,0<q:=supply_actualDiscard_positive P x (by
    rw [hRes]
    exact fun q hq=>supply_actualReserve_prime hq)
  have hLength:∀ n∈availableModuli x,(supplyLargeFactors Y n).card≤P.h:=by
    intro n hn
    have hn':=mem_Icc.mp (mem_filter.mp hn).1
    rw [hh]
    exact supply_large_factor_length x n K.h K.delta K.delta_pos hx1 (by omega) hn'.2 K.h_large
  have hTypeLen:∀ A:ConstructionType large u x,A.val.card≤P.h:=
    supply_actual_type_length x P K.delta K.delta_pos hx1 hlo (by rw [hh];exact K.h_large)
  have hEnds:=supply_actual_endpoint_ratio P p hLabels
  have hu:∀ a q,p (.prime a q)≤u a:=fun a q=>(hEnds a q).1
  have hRatio:∀ a q,(u a:ℝ)≤(1+K.theta)*(p (.prime a q):ℝ):=fun a q=>by
    rw [←hβ]
    exact (hEnds a q).2
  have hRet:∀ q:ℕ,q.Prime→Y<q→q*q≤x→q∉D→∃ a:RetainedPrimeBin P,∃ t:RetainedPrimeCode P a,p (.prime a t)=q:=by
    have h:=supply_actual_retained x P p hLabels
    rw [hlo] at h
    exact h
  have hSmall:∀ a t,(¬∃ j:Fin (retainedLargeIndex P).card,large j=a)→(p (.prime a t):ℝ)≤Z:=by
    intro a t ha
    have h:=supply_actual_small_bin P p hLabels a t ha
    exact h.trans_eq hmid
  have hMargin':1≤(x:ℝ)/(1+K.theta)^P.h:=by rw [hh];exact hMargin
  have hFinite:=supply_finite_loss_bound (large:=large) (u:=u) (X:=x)
    Y H Z D K.theta K.theta_pos.le p hp hPrime hu hRatio hY0 hYZ hH hx hZ hD hRet hSmall hLength hMargin'
    C J (hSmooth x hx Z hZ)
  dsimp only at hFinite
  have hPow:(1+K.theta)^P.h=(1+K.theta)^K.h:=congrArg (fun n:ℕ=>(1+K.theta)^n) hh
  rw [hPow] at hFinite
  obtain ⟨hB0,hB1⟩:=hB P hlo hmid hhi hβ hTh hh hRes p hLabels
  obtain ⟨hCLoss,hMLoss⟩:=hScalar _ hB0 hB1
  change (x:ℝ)*(supplyLossCoefficient x Y D p+(∑ q∈Nat.primesLE Y,Real.log (q:ℝ)/((q:ℝ)-1))/Real.log (H:ℝ))+
    Real.sqrt (x:ℝ)+4*(x:ℝ)/Real.log (x:ℝ)*(Real.log Z+J)+(x:ℝ)-(x:ℝ)/(1+K.theta)^K.h+1≤ε*(x:ℝ)/4 at hCLoss
  change cutoffHarmonic x*(supplyLossCoefficient x Y D p+(∑ q∈Nat.primesLE Y,Real.log (q:ℝ)/((q:ℝ)-1))/Real.log (H:ℝ))+
    C*Real.log Z+1+Real.log ((1+K.theta)^K.h)≤ε*Real.log (x:ℝ)/4 at hMLoss
  have hFullC:(1-Real.log 2-ε/2)*(x:ℝ)≤
      ((supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ):=by
    linarith only [hFinite.1,hAvail.1,hCLoss]
  have hFullM:(3/2-Real.log 2-ε/2)*Real.log (x:ℝ)≤
      reciprocalMass (supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p):=by
    linarith only [hFinite.2,hAvail.2,hMLoss]
  have hy:∀ a q,Y<p (.prime a q):=by
    intro a q
    rw [hLabels]
    apply (Nat.floor_lt (by positivity)).mpr
    rw [←hlo]
    exact (rawPrimeBin_prime_range P a.val
      (roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q))).2.2.1
  have hTuple:=hRough (supplyTupleRoster (large:=large) (u:=u) (x:=x) p) (by
    intro n hn
    obtain ⟨h1,h2,h3⟩:=supplyTupleRoster_rough p hPrime hu Y hy n hn
    exact ⟨h1,h2,fun q hq=>by exact_mod_cast h3 q hq⟩)
  have hTail:(x:ℝ)/Real.log (x:ℝ)≤ε*(x:ℝ)/4:=by
    have h:= (div_le_iff₀ he).mp hCardTail
    have hh:1/Real.log (x:ℝ)≤ε/4:=(div_le_iff₀ hl).mpr (by linarith only [h])
    calc
      _ = (x:ℝ)*(1/Real.log (x:ℝ)):=by ring
      _ ≤ (x:ℝ)*(ε/4):=mul_le_mul_of_nonneg_left hh hx0.le
      _ = _:=by ring
  have hMandatoryC:((supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)≤ε*(x:ℝ)/2:=by
    linarith only [supplyMandatory_card (large:=large) (u:=u) (x:=x) Y H p hPrime hu (by omega),hTuple,hTail]
  have hDen:0<M*Real.log (x:ℝ):=mul_pos hM hl
  have hThreshold':1≤(x:ℝ)/(M*Real.log (x:ℝ)):=by
    apply (le_div_iff₀ hDen).mpr
    have h:= (div_lt_iff₀ hx0).mp hThreshold
    have h':Real.log (x:ℝ)*M<(x:ℝ):=by
      have hEq:(1/M)*(x:ℝ)=(x:ℝ)/M:=by ring
      rw [hEq] at h
      exact (lt_div_iff₀ hM).mp h
    linarith
  have hThresholdUpper:(x:ℝ)/(M*Real.log (x:ℝ))≤x:=by
    apply (div_le_iff₀ hDen).mpr
    have hOne:1≤M*Real.log (x:ℝ):=hM1.trans (by simpa using mul_le_mul_of_nonneg_left hL1 hM.le)
    simpa using mul_le_mul_of_nonneg_left hOne hx0.le
  have hMassTail:=supplyMandatory_mass_loss Y H p hPrime hu (by omega)
    K.theta K.theta_pos.le hRatio hTypeLen (by rw [hh];exact hThreshold') (by rw [hh];exact hThresholdUpper)
  rw [hPow] at hMassTail
  change _≤1+Real.log M+Real.log (Real.log (x:ℝ)) at hMassTail
  have hML1:= (div_lt_iff₀ hl).mp hLogLog
  have hML2:= (div_lt_iff₀ hl).mp hMarginLog
  have hMandatoryM:(3/2-Real.log 2-ε)*Real.log (x:ℝ)≤
      reciprocalMass (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p):=by linarith
  exact ⟨hFullC,hFullM,hMandatoryC,hMandatoryM⟩

end Erdos1189
