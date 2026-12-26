module
public import UpperPhysicalOriginalActualSingleEpochEnergyAndNormalizedCost
public import UpperPhysicalConcreteEarlyEpochRootCap
public import NormalizedDyadicEpochPrefix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
@[expose] public section
namespace TwoTapes.Schedule
open TwoTapes.Physical.Preparation TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Exact invoice cost family of the actual cold+dyadic P″ run.
The sole cold term is the physical cold16, the actual first unit13,
and one proved fixed boundary allowance. Every positive index is
the same measured root tree's elapsed time plus its boundary cap. -/
def texConcreteEpochWholeCost (price:Nat)(tree:Nat→ClockTree)(j:Nat):Nat:=
  if j=0 then 16+13+price else (tree j).elapsed+price*2^j

/-- The original normalized dyadic ledger from the actual *same*
elected source-indexed ClockTree certificates. Large epochs use
the manuscript's exact tagged failure/orthogonality estimate.
Small epochs have a fixed uniform bound from the very same
recursive invoice, not an independent early-cost hypothesis. -/
theorem texConcreteActualDyadicNormalizedLedger
    (lanes gamma price:Nat):
    ∃ (J:Nat)(earlyCap rateCap:ℝ),2^25≤J∧0≤earlyCap∧0≤rateCap∧
      ∀ (S T:Nat)(source:CommandSchedule (OriginalPaperParallelAction lanes (Fin gamma)))(tree:Nat→ClockTree),
      2^S≤T→
      (∀ j,j≤S→ClockTree.TexActualExponentCertificate source (epochTotal j) price j 0 (tree j))→
      let cost:=texConcreteEpochWholeCost price tree
      let total:=(Finset.range (S+1)).sum (fun j=>(cost j:ℝ))
      let early:=(Finset.range (S+1)).sum (fun j=>if j<J then (cost j:ℝ) else 0)
      (Nat.log 2 S:ℝ)*total≤(Nat.log 2 S:ℝ)*early+rateCap*(T:ℝ)*(S:ℝ)∧early≤earlyCap:=by
  obtain ⟨J,cut,largeProof⟩:=texOriginalActualSingleEpochEnergyAndNormalizedCost
  let M:=16+13+price+texConcreteEarlyEpochRootCap price J+price*2^J
  let earlyCap:ℝ:=(J:ℝ)*(M:ℝ)
  let rateCap:ℝ:=2*((price:ℝ)*(14+256*(lanes:ℝ)))
  have earlyNN:0≤earlyCap:=mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have rateNN:0≤rateCap:=mul_nonneg (by norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
  refine ⟨J,earlyCap,rateCap,cut,earlyNN,rateNN,?_⟩
  intro S T source tree hT cert cost total early
  have large (j:Nat)(jl:J≤j)(js:j≤S):
      ((Nat.log 2 j+1:Nat):ℝ)*(cost j:ℝ)≤
        (price:ℝ)*(14+256*(lanes:ℝ))*((2^j:Nat):ℝ)*(j:ℝ):=by
    have pos:0<j:=by omega
    have bound:cost j≤(tree j).elapsed+price*2^j:=by
      simp [cost,texConcreteEpochWholeCost,Nat.ne_of_gt pos]
    obtain ⟨H,hH,terminal,energy,strict,failed,noFailed,normalized⟩:=
      largeProof j lanes gamma price (cost j) source (tree j) jl (cert j js) bound
    exact normalized
  have ledger:=normalizedDyadicEpochPrefix S T J lanes cost (price:ℝ) (Nat.cast_nonneg _) hT large
  have small (j:Nat)(jl:j<J)(js:j≤S):cost j≤M:=by
    by_cases zero:j=0
    · subst j
      simp only [cost,texConcreteEpochWholeCost,ite_true]
      dsimp [M]
      omega
    · have b:=(cert j js).invoice.earlyRootCap
      have rootBound:=b.trans (texConcreteEarlyEpochRootCapMonotone price j J (by omega))
      have exp:price*2^j≤price*2^J:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [cost,texConcreteEpochWholeCost,ite_eq_right zero]
      dsimp [M]
      omega
  let z:=(Finset.range (S+1)).filter (fun j=>j<J)
  have subset:z⊆Finset.range J:=by
    intro j mem
    exact Finset.mem_range.mpr (Finset.mem_filter.mp mem).2
  have card:z.card≤J:=by
    have h:=Finset.card_le_card subset
    simpa using h
  have term (j:Nat)(mem:j∈z):(cost j:ℝ)≤(M:ℝ):=by
    have h:=Finset.mem_filter.mp mem
    exact Nat.cast_le.mpr (small j h.2 (Nat.le_of_lt_succ (Finset.mem_range.mp h.1)))
  have eq:early=z.sum (fun j=>(cost j:ℝ)):=by
    unfold early z
    rw [Finset.sum_filter]
  have bound:early≤earlyCap:=by
    rw [eq]
    calc
      _≤z.sum (fun _=>(M:ℝ)):=Finset.sum_le_sum term
      _=(z.card:ℝ)*(M:ℝ):=by simp
      _≤(J:ℝ)*(M:ℝ):=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (Nat.cast_nonneg _)
      _=earlyCap:=rfl
  exact ⟨ledger,bound⟩

end TwoTapes.Schedule
