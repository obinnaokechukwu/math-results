module
public import Erdos1189.SupplyDiscardCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

theorem supply_margin_loss (X h:ℕ) (θ:ℝ) (hθ:0≤θ)
    (ha:1≤(X:ℝ)/(1+θ)^h) :
    ((supplyMarginDiscard X h θ).card:ℝ)≤(X:ℝ)-(X:ℝ)/(1+θ)^h+1 ∧
    reciprocalMass (supplyMarginDiscard X h θ)≤1+Real.log ((1+θ)^h) := by
  let a:ℝ:=(X:ℝ)/(1+θ)^h
  have hC:0<(1+θ)^h:=by positivity
  have hC1:1≤(1+θ)^h:=one_le_pow₀ (by linarith)
  have haX:a≤X:=by unfold a;apply (div_le_iff₀ hC).mpr;nlinarith [Nat.cast_nonneg (α:=ℝ) X]
  have hX0:0<(X:ℝ):=by linarith
  have hT:∀ n∈supplyMarginDiscard X h θ,a<(n:ℝ)∧n≤X:=by
    intro n hn
    have hh:=mem_filter.mp hn
    exact ⟨(div_lt_iff₀ hC).mpr (by simpa only [mul_comm] using hh.2),(mem_Icc.mp (mem_filter.mp hh.1).1).2⟩
  constructor
  · have hsub:supplyMarginDiscard X h θ⊆Icc (⌊a⌋₊+1) X:=by
      intro n hn
      refine mem_Icc.mpr ⟨?_,(hT n hn).2⟩
      have hlt:((⌊a⌋₊:ℕ):ℝ)<n:=(Nat.floor_le (by linarith)).trans_lt (hT n hn).1
      exact_mod_cast hlt
    have hc:=card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hF:⌊a⌋₊≤X:=by simpa using Nat.floor_le_floor haX
    have hR:(supplyMarginDiscard X h θ).card≤X-⌊a⌋₊:=by omega
    have hR':((supplyMarginDiscard X h θ).card:ℝ)≤(X:ℝ)-(⌊a⌋₊:ℕ):=by
      have hh:((supplyMarginDiscard X h θ).card:ℝ)≤((X-⌊a⌋₊:ℕ):ℝ):=by exact_mod_cast hR
      rwa [Nat.cast_sub hF] at hh
    have hfloor:=Nat.lt_floor_add_one a
    change _≤(X:ℝ)-a+1
    linarith
  · have hh:=supply_upper_tail_mass X a ha haX (supplyMarginDiscard X h θ) hT
    unfold a at hh
    rw [Real.log_div hX0.ne' hC.ne'] at hh
    linarith

/-- The actual square loss coefficient is just the tail sum over the
squares of large primes. -/
theorem supply_square_loss_bound (X Y:ℕ) :
    ((supplySquareLoss X Y).card:ℝ)≤(X:ℝ)*
      (∑ p∈supplyPrimeSquares X Y,1/(p:ℝ)^2)∧
    reciprocalMass (supplySquareLoss X Y)≤cutoffHarmonic X*
      (∑ p∈supplyPrimeSquares X Y,1/(p:ℝ)^2) := by
  have h:=supply_indexed_divisibility_loss X (supplyPrimeSquares X Y) (fun p=>p^2)
    (fun p hp=>Nat.pow_pos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos)
    (supplySquareLoss X Y) Subset.rfl
  simpa only [Nat.cast_pow] using h

theorem supply_volume_union {A B:Finset ℕ} :
    ((A∪B).card:ℝ)≤(A.card:ℝ)+(B.card:ℝ) := by exact_mod_cast card_union_le A B

theorem supply_count_mass_cover {A B C:Finset ℕ} (h:A\B⊆C) :
    (A.card:ℝ)≤(B.card:ℝ)+(C.card:ℝ) ∧
    reciprocalMass A≤reciprocalMass B+reciprocalMass C := by
  have hSub:A⊆B∪C:=by
    intro n hn
    by_cases hh:n∈B
    · exact mem_union_left _ hh
    · exact mem_union_right _ (h (mem_sdiff.mpr ⟨hn,hh⟩))
  exact ⟨(show (A.card:ℝ)≤((B∪C).card:ℝ) by exact_mod_cast card_le_card hSub).trans supply_volume_union,
    (reciprocalMass_mono hSub).trans (reciprocalMass_union_le _ _)⟩

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {h b:ℕ}
  {large:Fin b↪I} {u:I→ℕ} {X:ℕ}

noncomputable def supplyLossCoefficient (X Y:ℕ) (D:Finset ℕ)
    (p:ConstructionCoordinate I Q h b→ℕ) : ℝ :=
  (∑ q∈D,1/(q:ℝ))+(∑ q∈supplyPrimeSquares X Y,1/(q:ℝ)^2)+
    (∑ a:I,(∑ q:Q a,1/(p (.prime a q):ℝ))^2)+((Nat.primesLE Y).card:ℝ)/(Y:ℝ)

/-- Quantitative combined finite supply bound, including every genuine
discard class exactly once in the upper loss. The only inputs here
are geometry of retained prime bins and the explicit analytic bound
on the small/large separator, not any supply conclusion. -/
theorem supply_finite_loss_bound
    (Y H:ℕ) (Z:ℝ) (D:Finset ℕ) (θ:ℝ) (hθ:0≤θ)
    (p:ConstructionCoordinate I Q h b→ℕ) (hp:Function.Injective p)
    (hPrime:∀ i,(p i).Prime) (hUpper:∀ a q,p (.prime a q)≤u a)
    (hRatio:∀ a q,(u a:ℝ)≤(1+θ)*(p (.prime a q):ℝ))
    (hY:0<Y) (hYZ:(Y:ℝ)≤Z) (hH:2≤H) (_hX:4≤X) (_hZ:2≤Z)
    (hD:∀ d∈D,0<d)
    (hRetained:∀ q:ℕ,q.Prime→Y<q→q*q≤X→q∉D→∃ a:I,∃ t:Q a,p (.prime a t)=q)
    (hSmallBin:∀ a t,(¬∃ j:Fin b,large j=a)→(p (.prime a t):ℝ)≤Z)
    (hLength:∀ n∈availableModuli X,(supplyLargeFactors Y n).card≤h)
    (hMargin:1≤(X:ℝ)/(1+θ)^h)
    (C K:ℝ) (hSmooth:∀ T:Finset ℕ,
      (∀ n∈T,0<n∧n≤X∧n.primeFactors⊆Nat.primesLE ⌊Z⌋₊)→
      (T.card:ℝ)≤Real.sqrt (X:ℝ)+4*(X:ℝ)/Real.log (X:ℝ)*(Real.log Z+K)∧
      reciprocalMass T≤C*Real.log Z) :
    let B:=supplyLossCoefficient X Y D p
    let A:=∑ q∈Nat.primesLE Y,Real.log (q:ℝ)/((q:ℝ)-1)
    (availableModuli X).card≤
      ((supplyFullModuli (large:=large) (u:=u) (x:=X) Y H p).card:ℝ)+
      (X:ℝ)*(B+A/Real.log (H:ℝ))+Real.sqrt (X:ℝ)+
      4*(X:ℝ)/Real.log (X:ℝ)*(Real.log Z+K)+(X:ℝ)-(X:ℝ)/(1+θ)^h+1 ∧
    reciprocalMass (availableModuli X)≤reciprocalMass (supplyFullModuli (large:=large) (u:=u) (x:=X) Y H p)+
      cutoffHarmonic X*(B+A/Real.log (H:ℝ))+C*Real.log Z+1+Real.log ((1+θ)^h) := by
  classical
  have hCov:=supply_discard_coverage Y H Z D θ hθ p hp hPrime hUpper hRatio hYZ hRetained hSmallBin hLength
  have hLost:=supply_count_mass_cover hCov
  have hPrimeLoss:=supply_divisibility_loss X D hD (supplyPrimeLoss X D) Subset.rfl
  have hSquareLoss:=supply_square_loss_bound X Y
  have hPairLoss:=supply_bin_pair_loss X p hPrime
  have hSm:=hSmooth (supplySmoothDiscard X Z) (by
    intro n hn
    have hh:=mem_filter.mp hn
    have hn' := (mem_Icc.mp (mem_filter.mp hh.1).1)
    exact ⟨by omega,hn'.2,hh.2⟩)
  have hMiss:=supply_missing_smallPart_loss X Y hY (supplyMissingDiscard X Y) (by
    intro n hn
    have hh:=mem_filter.mp hn
    have hn' := (mem_Icc.mp (mem_filter.mp hh.1).1)
    exact ⟨by omega,hn'.2,hh.2⟩)
  have hHL:0<Real.log (H:ℝ):=Real.log_pos (by exact_mod_cast (show 1<H by omega))
  have hBig:=supply_smallPart_excess X Y (Real.log (H:ℝ)) hHL (supplyBigSmallDiscard X Y H) (by
    intro n hn
    have hh:=mem_filter.mp hn
    have hn' := (mem_Icc.mp (mem_filter.mp hh.1).1)
    refine ⟨by omega,hn'.2,Real.log_le_log (by exact_mod_cast (show 0<H by omega)) ?_⟩
    exact_mod_cast hh.2.le)
  have hMar:=supply_margin_loss X h θ hθ hMargin
  have hc:=hLost.1
  have hm:=hLost.2
  -- Expand the actual nested union by applying cardinal and reciprocal
  -- subadditivity at each internal union.
  let T1:=supplyPrimeLoss X D
  let T2:=supplySquareLoss X Y
  let T3:=supplyBinPairRoster X p
  let T4:=supplySmoothDiscard X Z
  let T5:=supplyMissingDiscard X Y
  let T6:=supplyBigSmallDiscard X Y H
  let T7:=supplyMarginDiscard X h θ
  have hUC:((T1∪T2∪T3∪T4∪T5∪T6∪T7).card:ℝ)≤
      (T1.card:ℝ)+T2.card+T3.card+T4.card+T5.card+T6.card+T7.card := by
    linarith [supply_volume_union (A:=T1) (B:=T2),supply_volume_union (A:=T1∪T2) (B:=T3),
      supply_volume_union (A:=T1∪T2∪T3) (B:=T4),
      supply_volume_union (A:=T1∪T2∪T3∪T4) (B:=T5),
      supply_volume_union (A:=T1∪T2∪T3∪T4∪T5) (B:=T6),
      supply_volume_union (A:=T1∪T2∪T3∪T4∪T5∪T6) (B:=T7)]
  have hUM:reciprocalMass (T1∪T2∪T3∪T4∪T5∪T6∪T7)≤
      reciprocalMass T1+reciprocalMass T2+reciprocalMass T3+reciprocalMass T4+
        reciprocalMass T5+reciprocalMass T6+reciprocalMass T7:=by
    linarith [reciprocalMass_union_le T1 T2,reciprocalMass_union_le (T1∪T2) T3,
      reciprocalMass_union_le (T1∪T2∪T3) T4,
      reciprocalMass_union_le (T1∪T2∪T3∪T4) T5,
      reciprocalMass_union_le (T1∪T2∪T3∪T4∪T5) T6,
      reciprocalMass_union_le (T1∪T2∪T3∪T4∪T5∪T6) T7]
  dsimp only
  unfold supplyLossCoefficient
  dsimp only [T1,T2,T3,T4,T5,T6,T7] at hUC hUM
  change ((supplyPrimeLoss X D).card:ℝ)≤(X:ℝ)*(∑ d∈D,1/(d:ℝ)) ∧
    reciprocalMass (supplyPrimeLoss X D)≤cutoffHarmonic X*(∑ d∈D,1/(d:ℝ)) at hPrimeLoss
  simp only [div_eq_mul_inv] at hPrimeLoss hSquareLoss hPairLoss hSm hMiss hBig hMar ⊢
  constructor
  · nlinarith only [hc,hUC,hPrimeLoss.1,hSquareLoss.1,hPairLoss.1,hSm.1,hMiss.1,hBig.1,hMar.1]
  · nlinarith only [hm,hUM,hPrimeLoss.2,hSquareLoss.2,hPairLoss.2,hSm.2,hMiss.2,hBig.2,hMar.2]

end Erdos1189
