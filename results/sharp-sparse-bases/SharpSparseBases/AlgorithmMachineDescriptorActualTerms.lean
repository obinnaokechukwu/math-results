module
public import SharpSparseBases.AlgorithmMachineDescriptorCanonicalRanks
public import SharpSparseBases.AlgorithmMachineWeightedScaleSource
public import SharpSparseBases.AlgorithmMachineDescriptorOrder
import Mathlib.Tactic

/-! The literal ordered list emitted by descending physical descriptor
streams, with actual source integer multipliers. Its permutation to
the original source terms preserves all coefficients and every zero
penalty, so actual stable first-max decisions remain unchanged. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorActualTerms
open DescriptorCanonicalRanks
def common {N C R:ℕ} (b g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):ℕ:=
  2*((WeightedIntegerScore.Knum b k I marks).natAbs*(g*k))
def hit {R N b:ℕ} (I:Fin R→Finset (Fin N)) (k common:ℕ) (x:Fin R):CoefficientTerm (ColumnToken b N):=
  hitScoreTerm (I x) k (common:ℚ)
def penalty {R C N b:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (k common:ℕ)
    (p:PenaltyTuple R b N):CoefficientTerm (ColumnToken b N):=
  pairScoreTerm (I p.1) k (if p.2.1<p.2.2.1 ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2) then -(common:ℚ) else 0)
    p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
def paired {R C N b:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (k:ℕ) (J:ℤ)
    (p:DescriptorPairedLoop.Triple R C):CoefficientTerm (ColumnToken b N):=
  pairedScoreTerm (I p.2.1) (WeightedGreedy.markColumns (I p.2.1) (marks p.2.1) p.1)
    (I p.2.2) (WeightedGreedy.markColumns (I p.2.2) (marks p.2.2) p.1) k (-(J:ℚ))
theorem common_value {N C R:ℕ} (b g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (hN:0<N):
    (common b g k I marks:ℚ)=(2*WeightedIntegerScore.Knum b k I marks:ℤ)*(g:ℚ)*k:=by
  have h:=WeightedScale.Knum_nonneg (b:=b) hN k I marks
  unfold common
  have he:((WeightedIntegerScore.Knum b k I marks).natAbs:ℤ)=WeightedIntegerScore.Knum b k I marks:=Int.natAbs_of_nonneg h
  push_cast
  have heQ:((WeightedIntegerScore.Knum b k I marks).natAbs:ℚ)=(WeightedIntegerScore.Knum b k I marks:ℚ):=by
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℚ)) he
  rw [heQ]
  ring
theorem canonical_hits {N C R b:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (canonicalHits R).map (hit (b:=b) I k (common b g k I marks))=
      scaleTerms ((2*WeightedIntegerScore.Knum b k I marks:ℤ):ℚ) (DescriptorOrder.jhits g k I marks):=by
  unfold canonicalHits hit DescriptorOrder.jhits scaleTerms
  rw [List.map_ofFn,List.map_ofFn]
  congr 1
  funext x
  have h:=common_value b g k I marks hN
  have he:(common b g k I marks:ℚ)=((2*WeightedIntegerScore.Knum b k I marks:ℤ):ℚ)*((g:ℚ)*k):=by rw [h];ring
  simp [scaleTerm,hitScoreTerm,he]
theorem canonical_paired {N C R b:ℕ} (k g:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (canonicalPairs R C).map (paired (b:=b) I marks k (WeightedIntegerScore.Jnum b g k I marks))=
      scaleTerms ((-WeightedIntegerScore.Jnum b g k I marks:ℤ):ℚ) (Kterms k I marks):=by
  simp [canonicalPairs,paired,Kterms,scaleTerms,List.map_flatten,List.map_ofFn,Function.comp_def,
    scaleTerm,pairedScoreTerm]
theorem canonical_penalties {N C R b:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (canonicalPenalties R b N).map (penalty I marks k (common b g k I marks))=
      scaleTerms ((2*WeightedIntegerScore.Knum b k I marks:ℤ):ℚ) (DescriptorOrder.jpenalty g k I marks):=by
  have he:(common b g k I marks:ℚ)=((2*WeightedIntegerScore.Knum b k I marks:ℤ):ℚ)*((g:ℚ)*k):=by rw [common_value b g k I marks hN];ring
  simp only [canonicalPenalties,penalty,DescriptorOrder.jpenalty,penaltyTerms,scaleTerms,List.map_flatten,List.map_ofFn,Function.comp_def,pairTerm,scaleTerm,pairScoreTerm]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext d
  by_cases h:i<j ∧ ¬Disjoint (marks x a) (marks x d) <;> simp [h,he]

def terms {N C R b:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R b N q) (hK:∀q,0<DescriptorRanks.pairedRad R C q):
    List (CoefficientTerm (ColumnToken b N)):=
  ((hits R hR).reverse.map (hit I k (common b g k I marks)))++
  ((penalties R b N hP).reverse.map (penalty I marks k (common b g k I marks)))++
  ((pairs R C hK).reverse.map (paired I marks k (WeightedIntegerScore.Jnum b g k I marks)))
theorem terms_perm {N C R b:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R b N q) (hK:∀q,0<DescriptorRanks.pairedRad R C q):
    (terms g k I marks hR hP hK).Perm (WeightedIntegerScore.terms b g k I marks):=by
  unfold terms
  have hh:((hits R hR).reverse.map (hit (b:=b) I k (common b g k I marks))).Perm _:=(hit_perm R hR).map _
  have hp:= (penalty_perm R b N hP).map (penalty I marks k (common b g k I marks))
  have hk:= (paired_perm R C hK).map (paired (b:=b) I marks k (WeightedIntegerScore.Jnum b g k I marks))
  have h:=(hh.append hp).append hk
  rw [canonical_hits hN,canonical_penalties hN,canonical_paired] at h
  exact h.trans (by
    simpa [DescriptorOrder.terms,DescriptorOrder.jterms,scaleTerms,List.map_append] using (DescriptorOrder.terms_perm b g k I marks).symm)
end SharpSparseBases.Algorithm.Binary.DescriptorActualTerms
