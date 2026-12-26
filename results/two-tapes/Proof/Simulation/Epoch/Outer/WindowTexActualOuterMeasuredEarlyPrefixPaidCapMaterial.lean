module
public import WindowTexActualOuterEpochInvoiceListRangeMaterial
public import UpperPhysicalConcreteEarlyEpochRootCap
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- A uniform bound for the genuinely attained first zero to three
epoch prefix. This reads only the actual chronological elected tree
certificates and the actual invoice; no later root execution is
assumed. The finite initial horizons can use the same fixed price. -/
theorem texActualOuterMeasuredEarlyPrefixPaidCapMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s paid : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (small : s≤3)
    (measured : TexActualOuterMeasuredPrefixMaterial P source coins price arena s paid origin start finish rows initial current reports trees) :
    paid≤3*(16+13+price+texConcreteEarlyEpochRootCap price 2+price*4) :=by
  let f:=texActualOuterFiniteTreeAtMaterial trees
  let M:=16+13+price+texConcreteEarlyEpochRootCap price 2+price*4
  have count : trees.length≤3 :=by rw [measured.treeCount]; exact small
  have each (j : Nat) (hj : j∈Finset.range trees.length) : texConcreteEpochWholeCost price f j≤M :=by
    have hlen:=Finset.mem_range.mp hj
    have hlim : j≤2 :=by omega
    have hs : j<s := measured.treeCount ▸ hlen
    have certificate:=measured.treeCert j hs (f j) (texActualOuterFiniteTreeAtAgreementMaterial trees j hlen)
    by_cases zero:j=0
    · subst j
      simp only [texConcreteEpochWholeCost,ite_true]
      dsimp [M]
      omega
    · have rootBound:=Nat.le_trans certificate.invoice.earlyRootCap
        (texConcreteEarlyEpochRootCapMonotone price j 2 hlim)
      have exp : price*2^j≤price*4:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hlim)
      simp only [texConcreteEpochWholeCost,ite_eq_right zero]
      dsimp [M]
      omega
  calc
    paid≤texActualOuterEpochInvoiceListFromMaterial price 0 trees:=measured.charged
    _=(Finset.range trees.length).sum (texConcreteEpochWholeCost price f):=
      texActualOuterEpochInvoiceListRangeMaterial price trees
    _≤(Finset.range trees.length).sum (fun _=>M):=Finset.sum_le_sum each
    _=trees.length*M:=by simp
    _≤3*M:=Nat.mul_le_mul_right _ count
    _=3*(16+13+price+texConcreteEarlyEpochRootCap price 2+price*4):=rfl

end TwoTapes.Physical.Preparation
