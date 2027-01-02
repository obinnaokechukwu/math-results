module
public import Erdos1189.SupplyPairLoss
public import Erdos1189.SupplySmoothLoss
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset

def supplyPrimeSquares (X Y:ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter (fun p=>Y<p)

def supplyPrimeLoss (X:ℕ) (D:Finset ℕ) : Finset ℕ :=
  D.biUnion (largeMultiples X)

def supplySquareLoss (X Y:ℕ) : Finset ℕ :=
  (supplyPrimeSquares X Y).biUnion (fun p=>largeMultiples X (p^2))

noncomputable def supplySmoothDiscard (X:ℕ) (Z:ℝ) : Finset ℕ :=
  (availableModuli X).filter (fun n=>n.primeFactors⊆Nat.primesLE ⌊Z⌋₊)

def supplyMissingDiscard (X Y:ℕ) : Finset ℕ :=
  (availableModuli X).filter (fun n=>¬supplySmallPart Y n∣basePeriod Y)

def supplyBigSmallDiscard (X Y H:ℕ) : Finset ℕ :=
  (availableModuli X).filter (fun n=>H<supplySmallPart Y n)

noncomputable def supplyMarginDiscard (X h:ℕ) (θ:ℝ) : Finset ℕ :=
  (availableModuli X).filter (fun n=>(X:ℝ)<(n:ℝ)*(1+θ)^h)

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {h b:ℕ}
  {large:Fin b↪I} {u:I→ℕ} {X:ℕ}

/-- The seven genuine discarded integer classes in the paper.
Every available integer outside their union is literally represented
by the retained bin types, tuples, and permitted divisors. -/
theorem supply_discard_coverage (Y H:ℕ) (Z:ℝ) (D:Finset ℕ) (θ:ℝ) (hθ:0≤θ)
    (p:ConstructionCoordinate I Q h b→ℕ) (hp:Function.Injective p)
    (hPrime:∀ i,(p i).Prime) (hUpper:∀ a q,p (.prime a q)≤u a)
    (hRatio:∀ a q,(u a:ℝ)≤(1+θ)*(p (.prime a q):ℝ))
    (hY: (Y:ℝ)≤Z)
    (hRetained:∀ q:ℕ,q.Prime→Y<q→q*q≤X→q∉D→∃ a:I,∃ t:Q a,p (.prime a t)=q)
    (hSmallBin:∀ a t,(¬∃ j:Fin b,large j=a)→(p (.prime a t):ℝ)≤Z)
    (hLength:∀ n∈availableModuli X,(supplyLargeFactors Y n).card≤h) :
    availableModuli X\supplyFullModuli (large:=large) (u:=u) (x:=X) Y H p ⊆
      supplyPrimeLoss X D∪supplySquareLoss X Y∪supplyBinPairRoster X p∪
        supplySmoothDiscard X Z∪supplyMissingDiscard X Y∪
        supplyBigSmallDiscard X Y H∪supplyMarginDiscard X h θ := by
  classical
  intro n hn
  obtain ⟨hnA,hnFull⟩:=mem_sdiff.mp hn
  have hn' :=mem_filter.mp hnA
  have hn2:2≤n:=(mem_Icc.mp hn'.1).1
  have hn0:0<n:=by omega
  have hnX:n≤X:=(mem_Icc.mp hn'.1).2
  by_contra hbad
  simp only [mem_union,not_or] at hbad
  obtain ⟨⟨⟨⟨⟨⟨hPrimeLoss,hSquareLoss⟩,hPairLoss⟩,hSmoothLoss⟩,hMissingLoss⟩,hBigLoss⟩,hMarginLoss⟩:=hbad
  have hSq:∀ q∈supplyLargeFactors Y n,n.factorization q=1 := by
    intro q hq
    have hh:=mem_filter.mp hq
    have hqp:=Nat.prime_of_mem_primeFactors hh.1
    have hF:0<n.factorization q:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hh.1)
    by_contra hne
    have h2:2≤n.factorization q:=by omega
    have hd:q^2∣n:=(hqp.pow_dvd_iff_le_factorization hn0.ne').mpr h2
    have hqX:q≤X:=(Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hh.1)).trans hnX
    exact hSquareLoss (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqX,hqp⟩,hh.2⟩,
      (mem_largeMultiples (Nat.pow_pos hqp.pos)).mpr ⟨hn0,hnX,hd⟩⟩)
  have hR:∀ q∈supplyLargeFactors Y n,∃ a:I,∃ t:Q a,p (.prime a t)=q := by
    intro q hq
    have hh:=mem_filter.mp hq
    have hqp:=Nat.prime_of_mem_primeFactors hh.1
    exact hRetained q hqp hh.2 (hn'.2 q hh.1) (fun hD=>hPrimeLoss (mem_biUnion.mpr
      ⟨q,hD,(mem_largeMultiples hqp.pos).mpr ⟨hn0,hnX,Nat.dvd_of_mem_primeFactors hh.1⟩⟩))
  have hPair : ∀ a (s t:Q a),
      p (.prime a s)∈supplyLargeFactors Y n→p (.prime a t)∈supplyLargeFactors Y n→s=t := by
    intro a s t hs ht
    by_contra hne
    have hS:p (.prime a s)∣n:=Nat.dvd_of_mem_primeFactors (mem_filter.mp hs).1
    have hT:p (.prime a t)∣n:=Nat.dvd_of_mem_primeFactors (mem_filter.mp ht).1
    have hDiff:p (.prime a s)≠p (.prime a t):=fun he=>hne (by have hh:=hp he;injection hh)
    have hC:(p (.prime a s)).Coprime (p (.prime a t)):=
      (hPrime _).coprime_iff_not_dvd.mpr (fun hd=>hDiff
        ((Nat.dvd_prime (hPrime _)).mp hd |>.resolve_left (hPrime _).ne_one))
    have hD: p (.prime a s)*p (.prime a t)∣n:=hC.mul_dvd_of_dvd_of_dvd hS hT
    exact hPairLoss (mem_biUnion.mpr ⟨⟨a,s,t⟩,mem_univ _,
      (mem_largeMultiples (Nat.mul_pos (hPrime _).pos (hPrime _).pos)).mpr ⟨hn0,hnX,hD⟩⟩)
  have hLa:∃ j:Fin b,∃ t:Q (large j),p (.prime (large j) t)∈supplyLargeFactors Y n:=by
    by_contra hh
    apply hSmoothLoss
    refine mem_filter.mpr ⟨hnA,?_⟩
    intro q hq
    apply Nat.mem_primesLE.mpr
    have hqp:=Nat.prime_of_mem_primeFactors hq
    refine ⟨(Nat.le_floor_iff ((Nat.cast_nonneg Y).trans hY)).mpr ?_,hqp⟩
    by_cases h:q≤Y
    · exact (show (q:ℝ)≤Y by exact_mod_cast h).trans hY
    · have hqL:q∈supplyLargeFactors Y n:=mem_filter.mpr ⟨hq,lt_of_not_ge h⟩
      obtain ⟨a,t,he⟩:=hR q hqL
      rw [←he]
      apply hSmallBin a t
      rintro ⟨j,rfl⟩
      exact hh ⟨j,t,he.symm ▸ hqL⟩
  have hMissing:supplySmallPart Y n∣basePeriod Y:=by
    by_contra h
    exact hMissingLoss (mem_filter.mpr ⟨hnA,h⟩)
  have hBig:supplySmallPart Y n≤H:=by
    by_contra h
    exact hBigLoss (mem_filter.mpr ⟨hnA,lt_of_not_ge h⟩)
  have hMargin:(n:ℝ)*(1+θ)^h≤X:=by
    by_contra h
    exact hMarginLoss (mem_filter.mpr ⟨hnA,lt_of_not_ge h⟩)
  exact hnFull (supply_retained_coverage Y H p hUpper hp hPrime θ hθ hRatio hn0 hSq hR hPair hLa (hLength n hnA) hMissing hBig hMargin)

end Erdos1189
