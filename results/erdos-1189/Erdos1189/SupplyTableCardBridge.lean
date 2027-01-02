module
public import Erdos1189.SupplyPhysicalRoster
public import Erdos1189.ActualPatternTrace
public import Erdos1189.PhysicalMultiplierChoice
public import Erdos1189.ReciprocalWeight

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- Literal tuple-times-multiplier cells of an original per-type
multiplier roster, including the full and mandatory cases. -/
abbrev supplyPatternCells (M:ConstructionType large u x→Finset ℕ) :=
  Σ j:SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x),↥(M j.1)

noncomputable def supplyPatternCellValue (p:ConstructionCoordinate I Q h b→ℕ)
    {M:ConstructionType large u x→Finset ℕ}
    (z:supplyPatternCells (Q:=Q) M) : ℕ :=
  supplyTupleValue p z.1*z.2.val

/-- Distinct original tuples and distinct actual L0 multipliers
give distinct integer moduli. This proves the literal supply
cardinality = physical pattern-row cardinal identity. -/
theorem supplyPatternCellValue_injective
    (Y:ℕ) (M:ConstructionType large u x→Finset ℕ)
    (p:ConstructionCoordinate I Q h b→ℕ)
    (hp:Function.Injective p) (hPrime:∀ i,(p i).Prime)
    (hY:∀ i,Y<p i)
    (hM:∀ A d,d∈M A→0<d∧d∣basePeriod Y) :
    Function.Injective (supplyPatternCellValue (M:=M) p) := by
  classical
  intro z z' he
  let C:Finset ℕ:=Finset.univ.image p
  let P:=(patternKeySupport (h:=h) z.1).image p
  let Q':=(patternKeySupport (h:=h) z'.1).image p
  have hP (U:Finset (ConstructionCoordinate I Q h b)) : ∀ q∈U.image p,q.Prime:=by
    intro q hq
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
    exact hPrime i
  have hPC (U:Finset (ConstructionCoordinate I Q h b)) : U.image p⊆C:=by
    intro q hq
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hdC (d:ℕ) (hd:d∣basePeriod Y) : Disjoint d.primeFactors C:=by
    apply Finset.disjoint_left.mpr
    intro q hq hqC
    have hle:=base_divisor_prime_le hd hq
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hqC
    exact (not_le_of_gt (hY i)) hle
  have hprodA:(∏ q∈P,q)=supplyTupleValue p z.1:=
    Finset.prod_image (fun i _ j _ h=>hp h)
  have hprodB:(∏ q∈Q',q)=supplyTupleValue p z'.1:=
    Finset.prod_image (fun i _ j _ h=>hp h)
  have he':(∏ q∈P,q)*z.2.val=(∏ q∈Q',q)*z'.2.val:=by
    rw [hprodA,hprodB]
    exact he
  have hdz:=hM z.1.1 z.2.val z.2.property
  have hdz':=hM z'.1.1 z'.2.val z'.2.property
  have hId:=core_modulus_identity C P Q' z.2.val z'.2.val hdz.1 hdz'.1
    (hP _) (hP _) (hPC _) (hPC _) (hdC _ hdz.2) (hdC _ hdz'.2) he'
  have hkey:z.1=z'.1:=patternKeySupport_injective
    (Finset.image_injective hp hId.1)
  apply Sigma.ext hkey
  cases z with
  | mk j d =>
    cases z' with
    | mk j' d' =>
      change j=j' at hkey
      subst j'
      exact heq_of_eq (Subtype.ext hId.2)

omit [∀ a,DecidableEq (Q a)] in
theorem supplyPatternCells_card (M:ConstructionType large u x→Finset ℕ) :
    Fintype.card (supplyPatternCells (Q:=Q) M)=
      Fintype.card (ConstructionPattern Q (fun A=>(M A).card)) := by
  unfold supplyPatternCells SupplyTuple ConstructionPatternKey ConstructionPattern
  simp only [Fintype.card_sigma,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro A _
  simp

theorem supplyFullModuli_card_exact (Y H:ℕ)
    (p:ConstructionCoordinate I Q h b→ℕ) (hp:Function.Injective p)
    (hPrime:∀ i,(p i).Prime) (hY:∀ i,Y<p i) :
    (supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card=
      Fintype.card (ConstructionPattern Q (actualFullCount (large:=large) (u:=u) (x:=x) Y H)) := by
  unfold supplyFullModuli
  have hinj:=supplyPatternCellValue_injective Y (actualPatternMultipliers (large:=large) (u:=u) (x:=x) Y H)
    p hp hPrime hY (fun A d hd=>⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1,(Finset.mem_filter.mp hd).2⟩)
  change ((Finset.univ:Finset (supplyPatternCells (Q:=Q)
    (actualPatternMultipliers (large:=large) (u:=u) (x:=x) Y H))).image
      (supplyPatternCellValue p)).card=_
  rw [Finset.card_image_of_injOn hinj.injOn,Finset.card_univ]
  exact supplyPatternCells_card (Q:=Q) (actualPatternMultipliers (large:=large) (u:=u) (x:=x) Y H)

theorem supplyMandatoryModuli_card_exact (Y H:ℕ)
    (p:ConstructionCoordinate I Q h b→ℕ) (hp:Function.Injective p)
    (hPrime:∀ i,(p i).Prime) (hY:∀ i,Y<p i) :
    (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card=
      Fintype.card (ConstructionPattern Q (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H)) := by
  let M:=mandatoryPatternMultipliers (large:=large) (u:=u) (x:=x) Y H
  have he:supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p=
      (Finset.univ:Finset (supplyPatternCells (Q:=Q) M)).image (supplyPatternCellValue p):=by
    ext n
    constructor
    · intro hn
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hn
      exact Finset.mem_image.mpr ⟨⟨z.1,⟨z.2.val,(Finset.mem_filter.mp hz).2⟩⟩,Finset.mem_univ _,rfl⟩
    · intro hn
      obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hn
      let d:↥(actualPatternMultipliers Y H z.1.1):=
        ⟨z.2.val,(Finset.mem_filter.mp z.2.property).1⟩
      exact Finset.mem_image.mpr ⟨⟨z.1,d⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.2.property⟩,rfl⟩
  rw [he]
  have hinj:=supplyPatternCellValue_injective Y M p hp hPrime hY (fun A d hd=>by
    have h:=(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1)
    exact ⟨(Finset.mem_Icc.mp h.1).1,h.2⟩)
  rw [Finset.card_image_of_injOn hinj.injOn,Finset.card_univ]
  exact supplyPatternCells_card (Q:=Q) M

/-- Actual mandatory roster membership is included in the integer
set supplied by the final physical construction. -/
theorem supplyMandatory_subset_of_physical (Y H:ℕ)
    (p:ConstructionCoordinate I Q h b→ℕ) (U:Finset ℕ)
    (h:∀ (A:ConstructionType large u x) (f:ConstructionTuple Q A) d,
      d∈mandatoryPatternMultipliers Y H A→
      (∏ i∈constructionKeySupport (h:=h) (.pattern A f),p i)*d∈U) :
    supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p⊆U := by
  intro n hn
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hn
  exact h z.1.1 z.1.2 z.2.val (Finset.mem_filter.mp hz).2

theorem physical_weight_of_mandatory (Y H:ℕ)
    (p:ConstructionCoordinate I Q h b→ℕ) (U:Finset ℕ)
    (h:∀ (A:ConstructionType large u x) (f:ConstructionTuple Q A) d,
      d∈mandatoryPatternMultipliers Y H A→
      (∏ i∈constructionKeySupport (h:=h) (.pattern A f),p i)*d∈U) :
    reciprocalWeight (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p)≤reciprocalWeight U :=
  reciprocalWeight_mono (supplyMandatory_subset_of_physical Y H p U h)

end Erdos1189
