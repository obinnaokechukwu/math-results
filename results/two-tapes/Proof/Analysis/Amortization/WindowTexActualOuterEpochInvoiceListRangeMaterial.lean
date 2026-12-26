module
public import WindowTexActualOuterMeasuredPrefixMaterial
public import WindowTexActualColdDyadicInvoiceRangeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Schedule

/-- Total notation for the finite list of *already elected* root
trees. The default is never used at a certified epoch date. -/
def texActualOuterFiniteTreeAtMaterial (trees : List ClockTree) (j : Nat) : ClockTree :=
  (trees[j]?).getD (.leaf 0 0)

theorem texActualOuterEpochInvoiceListAgreementMaterial
    (price j : Nat) (trees : List ClockTree) (f : Nat→ClockTree)
    (agree : ∀ i<trees.length,trees[i]?=some (f (j+i))) :
    texActualOuterEpochInvoiceListFromMaterial price j trees=
      texConcreteEpochInvoiceFrom (fun i=>texConcreteEpochWholeCost price f i) j trees.length :=by
  induction trees generalizing j with
  | nil => rfl
  | cons t rest ih =>
    have atHead:=agree 0 (by simp)
    rw [Nat.add_zero] at atHead
    have eq : t=f j:=Option.some.inj atHead
    have tailAgree (i : Nat) (hi : i<rest.length) : rest[i]?=some (f (j+1+i)) :=by
      have h:=agree (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)
      change rest[i]?=some (f (j+(i+1))) at h
      rw [show j+(i+1)=j+1+i by omega] at h
      exact h
    change texActualOuterEpochChargeMaterial price j t+texActualOuterEpochInvoiceListFromMaterial price (j+1) rest=
      texConcreteEpochWholeCost price f j+texConcreteEpochInvoiceFrom (fun i=>texConcreteEpochWholeCost price f i) (j+1) rest.length
    rw [ih (j+1) tailAgree,eq]
    rfl

theorem texActualOuterFiniteTreeAtAgreementMaterial (trees : List ClockTree) (i : Nat) (hi : i<trees.length) :
    trees[i]?=some (texActualOuterFiniteTreeAtMaterial trees i) :=by
  have eq : trees[i]?=some trees[i]:=(List.getElem?_eq_some_getElem_iff hi).mpr True.intro
  unfold texActualOuterFiniteTreeAtMaterial
  simp only [eq,Option.getD_some]

/-- Exact bridge from the actual finite chronological root list
to the existing original normalized dyadic range accounting. -/
theorem texActualOuterEpochInvoiceListRangeMaterial (price : Nat) (trees : List ClockTree) :
    texActualOuterEpochInvoiceListFromMaterial price 0 trees=
      (Finset.range trees.length).sum (texConcreteEpochWholeCost price (texActualOuterFiniteTreeAtMaterial trees)) :=by
  let f:=texActualOuterFiniteTreeAtMaterial trees
  have agree (i : Nat) (hi : i<trees.length) : trees[i]?=some (f (0+i)):=by
    rw [Nat.zero_add]
    exact texActualOuterFiniteTreeAtAgreementMaterial trees i hi
  rw [texActualOuterEpochInvoiceListAgreementMaterial price 0 trees f agree]
  have eq:=texConcreteEpochInvoiceFromRange (texConcreteEpochWholeCost price f) trees.length 0
  simpa only [Finset.range_zero,Finset.sum_empty,Nat.zero_add] using eq

end TwoTapes.Physical.Preparation
