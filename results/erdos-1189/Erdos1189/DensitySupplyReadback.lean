module
public import Erdos1189.DensityPhysicalChoices
public import Erdos1189.SupplyTableCardBridge
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- Recover the actual original tuple and multiplier from its physical
integer. Every bin/control prime is above Y while the actual base
multiplier divides the base period. -/
theorem density_supply_cell_injective (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
    (hp:Function.Injective p) (hPrime:∀ i,(p i).Prime) (hY:∀ i,Y<p i) :
    Function.Injective (fun z:SupplyCell (large:=large) (u:=u) (x:=x) (Q:=Q) Y H=>
      supplyTupleValue p z.1*z.2.val) := by
  exact supplyPatternCellValue_injective Y (actualPatternMultipliers Y H) p hp hPrime hY
    (fun A d hd=>⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩)

/-- Exact mandatory modulus roster agrees with the one in the
physical choice theorem. -/
theorem densityMandatory_eq_supply (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ) :
    densityMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p=
      supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨j,_,hj⟩:=mem_biUnion.mp hn
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hj
    let z:SupplyCell (large:=large) (u:=u) (x:=x) (Q:=Q) Y H:=
      ⟨j,⟨d,(filter_subset _ _) hd⟩⟩
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩
  · intro hn
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hn
    exact mem_biUnion.mpr ⟨z.1,mem_univ _,mem_image.mpr ⟨z.2.val,(mem_filter.mp hz).2,rfl⟩⟩

omit [∀ a,DecidableEq (Q a)] in
/-- Exact sum over every original tuple, with no relabeling collapse. -/
theorem density_tuple_sum (f:ConstructionType large u x→ℕ) :
    (∑ j:DensityTuple Q large u x,f j.1)=
      ∑ A:ConstructionType large u x,Fintype.card (ConstructionTuple Q A)*f A:=by
  unfold DensityTuple
  rw [Fintype.sum_sigma]
  simp

/-- The true optional capacity B is exactly the full supplied count
minus mandatory count, with no duplicate modulus. -/
theorem density_optional_capacity_readback (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
    (hp:Function.Injective p) (hPrime:∀ i,(p i).Prime) (hY:∀ i,Y<p i) :
    (∑ j:DensityTuple Q large u x,(optionalPatternMultipliers Y H j.1).card)=
      (supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card-
      (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card := by
  rw [supplyFullModuli_card_exact Y H p hp hPrime hY,
    supplyMandatoryModuli_card_exact Y H p hp hPrime hY,
    constructionPatternCard,constructionPatternCard,
    ←density_tuple_sum (Q:=Q) (actualFullCount Y H),
    ←density_tuple_sum (Q:=Q) (actualMandatoryCount Y H)]
  rw [←sum_tsub_distrib _ (fun j _=>actualMandatoryCount_le Y H j.1)]
  apply sum_congr rfl
  intro j _
  exact card_sdiff_of_subset (filter_subset _ _)

end Erdos1189
