module
public import Erdos1189.SupplyElementaryLoss
public import Erdos1189.PrimeBinSupplyBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

noncomputable def supplyActualDiscard (X:ℕ) (P:PrimeBinParameters) : Finset ℕ :=
  P.reserve ∪ droppedBinPrimes P ∪ primeListInterval P.hi (Real.sqrt (X:ℝ))

theorem supply_actual_retained (X:ℕ) (P:PrimeBinParameters)
    (p:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P)
      P.h (retainedLargeIndex P).card→ℕ)
    (hp:∀ a q,p (.prime a q)=retainedPrimeLabel P a q)
    :
    ∀ q:ℕ,q.Prime→⌊P.lo⌋₊<q→q*q≤X→q∉supplyActualDiscard X P→
      ∃ a:RetainedPrimeBin P,∃ t:RetainedPrimeCode P a,p (.prime a t)=q := by
  intro q hq hqY hqX hd
  have hlt:P.lo<(q:ℝ):=by
    exact (Nat.floor_lt P.lo_pos.le).mp hqY
  have hs:(q:ℝ)≤Real.sqrt (X:ℝ):=by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [pow_two]
    exact_mod_cast hqX
  have hhi:(q:ℝ)≤P.hi:=by
    by_contra! hh
    exact hd (mem_union_right _ ((primeListInterval_mem
      (P.lo_pos.le.trans (P.lo_mid.trans P.mid_hi)) (Real.sqrt_nonneg _)).mpr ⟨hq,hh,hs⟩))
  rcases actualBinPrime_coverage P hq hlt hhi with hR|hD|⟨a,t,ht⟩
  · exact False.elim (hd (mem_union_left _ (mem_union_left _ hR)))
  · exact False.elim (hd (mem_union_left _ (mem_union_right _ hD)))
  · exact ⟨a,t,(hp a t).trans ht⟩

theorem supply_actual_endpoint_ratio (P:PrimeBinParameters)
    (p:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P)
      P.h (retainedLargeIndex P).card→ℕ)
    (hp:∀ a q,p (.prime a q)=retainedPrimeLabel P a q) :
    ∀ a q,p (.prime a q)≤rawPrimeBinEnd P a.val∧
      (rawPrimeBinEnd P a.val:ℝ)≤P.β*(p (.prime a q):ℝ) := by
  intro a q
  rw [hp]
  exact rawPrimeBin_end P a.val
    (roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q))

theorem supply_actual_small_bin (P:PrimeBinParameters)
    (p:ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P)
      P.h (retainedLargeIndex P).card→ℕ)
    (hp:∀ a q,p (.prime a q)=retainedPrimeLabel P a q) :
    ∀ a q,(¬∃ j:Fin (retainedLargeIndex P).card,retainedLargeEmbedding P j=a)→
      (p (.prime a q):ℝ)≤P.mid := by
  intro a q ha
  rw [hp]
  have hmem:=roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q)
  rcases a with ⟨i,hi⟩
  rcases i with i|i
  · exact ((geometricBinPrimes_spec P.lo P.mid P.β P.reserve i.val
      (retainedPrimeLabel P ⟨.inl i,hi⟩ q) P.lo_pos P.lo_mid P.ratio_gt).mp hmem).2.2.2.1
  · have hi':i∈retainedLargeIndex P:=mem_filter.mpr ⟨mem_univ _,hi⟩
    let j:Fin (retainedLargeIndex P).card:=
      ((retainedLargeIndex P).orderIsoOfFin rfl).symm ⟨i,hi'⟩
    have hj:retainedLargeEmbedding P j=⟨.inr i,hi⟩:=by
      apply Subtype.ext
      change (Sum.inr (((retainedLargeIndex P).orderIsoOfFin rfl) j).val:RawPrimeBin P)=Sum.inr i
      exact congrArg (fun q=>(Sum.inr q:RawPrimeBin P))
        (congrArg Subtype.val (((retainedLargeIndex P).orderIsoOfFin rfl).apply_symm_apply ⟨i,hi'⟩))
    exact False.elim (ha ⟨j,hj⟩)

end Erdos1189
