module
public import Erdos1189.DensityControlMonotone
public import Erdos1189.DensityReceiptPhysical
public import Erdos1189.MainPhysicalFromSupply
public import Erdos1189.SupplyTableCardBridge
public import Erdos1189.FixedSizeTail
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- The same actual rich physical construction, with synchronized
optional increments and independent per-tuple multiplier choices.
This produces the literal finite entropy receipt at the prescribed
size, not an asserted limiting count. -/
theorem rich_physical_density_step
    (Y H X V J:ℕ) (reserved:Finset ℕ) (C:Finset ℕ)
    (hY:2≤Y) (hC:∀ p∈C,p.Prime)
    (hSC:Disjoint (Nat.primesLE Y∪reserved) C)
    (hReserved:∀ p∈reserved,p.Prime ∧ Y<p ∧ p≤X ∧
      p-1≤(boundedBaseDivisors Y X).card)
    (hBound:∀ extra≤J,max (2^extra*Y) (Y*Y)*Y≤x)
    (hSq:X*X≤x) (hH:1≤H) (hHX:H≤X) (hV:V≤X)
    (hRequired:∀ extra≤J,∀ A O:Finset ℕ,O⊆reserved→
      ∀ d∈requiredRootMultipliers Y O (chosenAuxLevels Y extra A),d≤X)
    (p:ConstructionCoordinate I Q h b→ℕ) (hp:Function.Injective p)
    (hpC:∀ i,p i∈C)
    (root:ℕ) (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
    (c:∀a,Q a→Fin h→ℕ)
    (hRoot:Y+1≤root-b ∧ root-b≤(boundedBaseDivisors Y X).card)
    (hCode:∀ a v,s a v-l a≤(boundedBaseDivisors Y X).card)
    (hRootSwitch:∀ i,t i-1≤(boundedBaseDivisors Y X).card)
    (hCodePrime:∀ a q v,c a q v≤(boundedBaseDivisors Y X).card)
    (hSwitchPrime:D≤(boundedBaseDivisors Y V).card)
    (hu:∀ a,0<u a) (hBin:∀ a q,p (.prime a q)≤u a)
    (hRootProd:p .root≤X) (hCodeProd:∀ a v,p (.code a v)≤X)
    (hRootSwitchProd:∀ i,p .root*p (.switch i)≤X)
    (hCodePrimeProd:∀ a q v,p (.code a v)*p (.prime a q)≤X)
    (hSwitchPrimeProd:∀ i j:Fin b,∀ q:Q (large j),p (.switch i)*p (.prime (large j) q)*V≤x)
    (ε B:ℝ) (hB:0≤B)
    (hFull:∀ j,constructionWstar (actualFullCount (large:=large) (u:=u) (x:=x) Y H) j+1≤D)
    (hTuple:∀ A:ConstructionType large u x,(Fintype.card (ConstructionTuple Q A):ℝ)≤B)
    (hSmall:((supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)+
      (Fintype.card (ConstructionControl large root s t l D c
        (constructionWstar (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H))):ℝ)+
        primePowerCost (basePeriod Y) < ε*(x:ℝ))
    (hLarge:(1-Real.log 2-ε)*(x:ℝ)≤
      ((supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ))
    (hMass:(3/2-Real.log 2-ε)*Real.log (x:ℝ)≤
      reciprocalMass (supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p))
    (hI:∀ w:ConstructionType large u x→ℕ,
      (∀ A,0<w A ∧ actualMandatoryCount Y H A≤w A ∧ w A≤actualFullCount Y H A) →
      (∀ j,constructionWstar w j+1≤D) →
      RowIrreducible p constructionRowSupport
        (Finset.univ:Finset (ConstructionRow w root s t l D c (constructionWstar w))))
    (hAdjust:∀ gap:ℕ,(gap:ℝ)≤B→
      ∃ extra≤J,∃ A O:Finset ℕ,A⊆oddPrimeExtras Y ∧ O⊆reserved ∧
        extra+(∑ p∈A,(p-1))+(∑ p∈O,(p-1))=gap)
    (γ:ℝ) (hε:0<ε) (hεγ:ε≤γ) (hx:2≤x)
    (hBsmall:B≤ε*(x:ℝ))
    (hTuples:((supplyTupleRoster (large:=large) (u:=u) (x:=x) p).card:ℝ)≤ε*(x:ℝ))
    (hFullUpper:((supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)≤
      (1-Real.log 2+ε)*(x:ℝ)) :
    ∀ k:ℕ,ε*(x:ℝ)≤(k:ℝ)→(k:ℝ)≤(1-Real.log 2-ε)*(x:ℝ)→
    Nonempty (DensityCountReceipt x k ((highCutoffRoster x γ).filter (fun S=>S.card=k)).card (2*ε)) := by
  classical
  intro k hkLo hkHi
  have hPrime:∀ i,(p i).Prime:=fun i=>hC _ (hpC i)
  have hpY:∀ i,Y<p i:=by
    intro i
    by_contra hn
    have hh:p i∈Nat.primesLE Y:=Nat.mem_primesLE.mpr ⟨by omega,hPrime i⟩
    exact Finset.disjoint_left.mp hSC (Finset.mem_union_left _ hh) (hpC i)
  have hMandCard:=supplyMandatoryModuli_card_exact (large:=large) (u:=u) (x:=x) Y H p hp hPrime hpY
  have hFullCard:=supplyFullModuli_card_exact (large:=large) (u:=u) (x:=x) Y H p hp hPrime hpY
  have hStart:constructionSizeWithBase (Q:=Q) Y
      (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H) root s t l D c<k:=by
    have hsz:(constructionSizeWithBase (Q:=Q) Y
      (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H) root s t l D c:ℝ) =
      ((supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p).card:ℝ)+
      (Fintype.card (ConstructionControl large root s t l D c
        (constructionWstar (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H))):ℝ)+
        primePowerCost (basePeriod Y):=by
      unfold constructionSizeWithBase ConstructionRow
      rw [Fintype.card_sum,←hMandCard]
      simp only [Nat.cast_add]
    exact_mod_cast hsz.trans_lt (hSmall.trans_le hkLo)
  have hEnd:k≤constructionSizeWithBase (Q:=Q) Y
      (actualFullCount (large:=large) (u:=u) (x:=x) Y H) root s t l D c:=by
    have hle:k≤(supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p).card:=by
      exact_mod_cast hkHi.trans hLarge
    unfold constructionSizeWithBase ConstructionRow
    rw [Fintype.card_sum,←hFullCard]
    omega
  have hCap (w:ConstructionType large u x→ℕ)
      (hw:∀ A,(mandatoryPatternMultipliers Y H A).card≤w A∧w A≤(actualPatternMultipliers Y H A).card) (j:Fin b):
      constructionWstar w j+1≤D:=
    (Nat.add_le_add_right (constructionWstar_mono w (actualFullCount Y H) (fun A=>(hw A).2) j) 1).trans (hFull j)
  have hTupleNat (A:ConstructionType large u x):Fintype.card (ConstructionTuple Q A)≤⌊B⌋₊:=
    (Nat.le_floor_iff hB).mpr (hTuple A)
  obtain ⟨P,e,he,hSync,hBelow,hGap⟩:=density_table_crossing Y H (primePowerCost (basePeriod Y)) k ⌊B⌋₊
    root s t l D c hCap hTupleNat hStart hEnd
  let v:=fun A:ConstructionType large u x=>(optionalPatternMultipliers Y H A).card
  let w:=densityTableWeights Y H P
  let size:=constructionSizeWithBase (Q:=Q) Y w root s t l D c
  have hBelow':size<k:=hBelow
  have hGap':((k-size:ℕ):ℝ)≤B:=(show ((k-size:ℕ):ℝ)≤(⌊B⌋₊:ℝ) by exact_mod_cast hGap).trans (Nat.floor_le hB)
  obtain ⟨extra,heX,A,O,hA,hO,hcost⟩:=hAdjust (k-size) hGap'
  have hw:∀ A,(mandatoryPatternMultipliers Y H A).card≤w A ∧ w A≤(actualPatternMultipliers Y H A).card:=densityTableWeights_bounds Y H P
  have hCapW:=hCap w hw
  have hwPos:∀ A,0<w A∧actualMandatoryCount Y H A≤w A∧w A≤actualFullCount Y H A:=
    fun A=>⟨(actualMandatoryCount_pos Y H A hH hu).trans_le (hw A).1,(hw A).1,(hw A).2⟩
  have hSC':Disjoint (concreteAuxPrimes Y O) C:=by
    apply Finset.disjoint_left.mpr
    intro q hq hqC
    apply Finset.disjoint_left.mp hSC _ hqC
    rcases Finset.mem_union.mp hq with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hO h)
  have hO':∀ q∈O,q.Prime ∧ Y<q ∧ q≤X:=fun q hq=>
    let hh:=hReserved q (hO hq)
    ⟨hh.1,hh.2.1,hh.2.2.1⟩
  have hSupply:∀ q∈O,q-1≤(boundedBaseDivisors Y X).card:=fun q hq=>(hReserved q (hO hq)).2.2.2
  have hRoot':(requiredRootMultipliers Y O (chosenAuxLevels Y extra A)).card≤root-b ∧
      root-b≤(boundedBaseDivisors Y X).card:=⟨(requiredRoot_card_le_Y Y O _).trans hRoot.1,hRoot.2⟩
  have hSize:Fintype.card (ConstructionRow w root s t l D c (constructionWstar w))+
        primePowerCost (basePeriod Y)+extra+(∑ q∈A,(q-1))+(∑ q∈O,(q-1))=k:=by
    change size+extra+(∑ q∈A,(q-1))+(∑ q∈O,(q-1))=k
    omega
  have hxR:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  have hlog:0≤Real.log (x:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤x by omega))
  have hMass':(3/2-Real.log 2-γ)*Real.log (x:ℝ)≤
      (reciprocalWeight (densityMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p):ℝ):=by
    rw [densityMandatory_eq_supply,←reciprocalMass_eq_weight]
    exact (mul_le_mul_of_nonneg_right (by linarith) hlog).trans hMass
  have hCount:=density_physical_choice_count w root s t l D c (constructionWstar w)
    Y H X V extra k A O C γ hY hA hO' hC hSC' hSupply (hBound extra heX) hSq hHX hV
    p hp hpC (hI w hwPos hCapW) hw hRoot' hCode hRootSwitch hCodePrime hSwitchPrime
    hu hBin hRootProd hCodeProd hRootSwitchProd hCodePrimeProd hSwitchPrimeProd
    (hRequired extra heX A O hO) hSize hMass'
  let T:=DensityTuple Q large u x
  let sv (j:T):ℕ:=v j.1
  let su (j:T):ℕ:=synchronizedCount v P j.1
  have hU (j:T):w j.1-(mandatoryPatternMultipliers Y H j.1).card=su j:=by
    change (mandatoryPatternMultipliers Y H j.1).card+synchronizedCount v P j.1-
      (mandatoryPatternMultipliers Y H j.1).card=synchronizedCount v P j.1
    omega
  have hCount':(∏ j:T,(sv j).choose (su j))≤((highCutoffRoster x γ).filter (fun S=>S.card=k)).card:=by
    unfold sv v
    simpa only [hU] using hCount
  let Mand:=supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p
  let Full:=supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p
  have hLarge':(1-Real.log 2-ε)*(x:ℝ)≤(Full.card:ℝ):=hLarge
  have hFullUpper':(Full.card:ℝ)≤(1-Real.log 2+ε)*(x:ℝ):=hFullUpper
  have hMandSmall:(Mand.card:ℝ)<ε*(x:ℝ):=by
    linarith [show 0≤(Fintype.card (ConstructionControl large root s t l D c
      (constructionWstar (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H))):ℝ) by positivity,
      show 0≤(primePowerCost (basePeriod Y):ℝ) by positivity]
  have hBRead:(∑ j:T,(sv j:ℝ))=(Full.card:ℝ)-(Mand.card:ℝ):=by
    have hh:=density_optional_capacity_readback (large:=large) (u:=u) (x:=x) Y H p hp hPrime hpY
    have hSub:Mand.card≤Full.card:=card_le_card (supplyMandatory_subset (large:=large) (u:=u) (x:=x) Y H p)
    change (∑ j:T,sv j)=Full.card-Mand.card at hh
    have hR:=congrArg (fun n:ℕ=>(n:ℝ)) hh
    rw [Nat.cast_sum,Nat.cast_sub hSub] at hR
    exact hR
  have hBErr:|(∑ j:T,(sv j:ℝ))/(x:ℝ)-(1-Real.log 2)|≤2*ε:=by
    rw [hBRead,abs_le]
    constructor
    · have hh:(1-Real.log 2-2*ε)*(x:ℝ)≤(Full.card:ℝ)-(Mand.card:ℝ):=by linarith [hLarge',hMandSmall]
      have hh':1-Real.log 2-2*ε≤((Full.card:ℝ)-(Mand.card:ℝ))/(x:ℝ):=(le_div_iff₀ hxR).mpr hh
      linarith
    · have hh:((Full.card:ℝ)-(Mand.card:ℝ))/(x:ℝ)≤1-Real.log 2+ε:=
        (div_le_iff₀ hxR).mpr (by linarith [hFullUpper',show 0≤(Mand.card:ℝ) by positivity])
      linarith
  have hN:(Fintype.card T:ℝ)/(x:ℝ)≤2*ε:=by
    have hh:(supplyTupleRoster (large:=large) (u:=u) (x:=x) p).card=Fintype.card T:=by
      unfold supplyTupleRoster
      rw [card_image_of_injective _ (supplyTupleValue_injective p hp hPrime),card_univ]
    rw [hh] at hTuples
    exact (div_le_iff₀ hxR).mpr (by nlinarith)
  have hControl:=density_control_card_antitone (actualMandatoryCount Y H) w (fun A=>(hw A).1) root s t l D c
  have hRead:=density_table_size_split (Q:=Q) Y H P root s t l D c
  rw [←density_mandatory_card_readback (large:=large) (u:=u) (x:=x) Y H p hp hPrime hpY] at hRead
  have hKRead:(k:ℝ)=(Mand.card:ℝ)+(∑ j:T,(su j:ℝ))+
      (Fintype.card (ConstructionControl large root s t l D c (constructionWstar w)):ℝ)+
      (primePowerCost (basePeriod Y):ℝ)+((k-size:ℕ):ℝ):=by
    have hhN:k=Mand.card+(∑ j:T,su j)+Fintype.card (ConstructionControl large root s t l D c
      (constructionWstar w))+primePowerCost (basePeriod Y)+(k-size):=by
      change Fintype.card (ConstructionRow w root s t l D c (constructionWstar w))=
        Mand.card+(∑ j:T,su j)+Fintype.card (ConstructionControl large root s t l D c (constructionWstar w)) at hRead
      unfold size constructionSizeWithBase
      unfold size constructionSizeWithBase at hBelow'
      omega
    exact_mod_cast hhN
  have hSizeErr:|(∑ j:T,(su j:ℝ))/(x:ℝ)-(k:ℝ)/(x:ℝ)|≤2*ε:=by
    have hC' : (Fintype.card (ConstructionControl large root s t l D c (constructionWstar w)):ℝ)≤
        (Fintype.card (ConstructionControl large root s t l D c (constructionWstar (actualMandatoryCount (large:=large) (u:=u) (x:=x) Y H))):ℝ):=by exact_mod_cast hControl
    have hDiff:(k:ℝ)-(∑ j:T,(su j:ℝ))≤2*ε*(x:ℝ):=by linarith
    have hPos:0≤(k:ℝ)-(∑ j:T,(su j:ℝ)):=by
      linarith [hKRead,show 0≤(Mand.card:ℝ) by positivity,
        show 0≤(Fintype.card (ConstructionControl large root s t l D c (constructionWstar w)):ℝ) by positivity,
        show 0≤(primePowerCost (basePeriod Y):ℝ) by positivity,show 0≤((k-size:ℕ):ℝ) by positivity]
    rw [show (∑ j:T,(su j:ℝ))/(x:ℝ)-(k:ℝ)/(x:ℝ)= -((k:ℝ)-(∑ j:T,(su j:ℝ)))/(x:ℝ) by ring,
      abs_div,abs_of_pos hxR,abs_neg,abs_of_nonneg hPos]
    exact (div_le_iff₀ hxR).mpr hDiff
  obtain ⟨hξ,hξ1⟩:=incrementFraction_bounds v e
  exact ⟨density_receipt_of_tuple_count x k _ (2*ε) sv su (incrementFraction v e) hξ.le hξ1
    (fun j=>synchronizedCount_le v P j.1) (fun j=>hSync j.1) hBErr hN hSizeErr hCount'⟩

end Erdos1189
