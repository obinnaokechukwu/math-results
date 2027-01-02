module
public import Erdos1189.AreaGreedyValue
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset

noncomputable def areaKeyEquiv (U:Finset AreaSegment) :
    U≃↥(U.image areaKey) :=
  Equiv.ofBijective (fun r:U=>⟨areaKey r.val,mem_image_of_mem _ r.property⟩)
    ⟨fun a b he=>Subtype.ext (areaKey_injective (congrArg Subtype.val he)),by
      intro b
      obtain ⟨a,ha,he⟩:=mem_image.mp b.property
      exact ⟨⟨a,ha⟩,Subtype.ext he⟩⟩

noncomputable def areaPrefixOrder (U:Finset AreaSegment) :
    Fin U.card≃U :=
  ((U.image areaKey).orderIsoOfFin (card_image_of_injective U areaKey_injective)).toEquiv.trans
    (areaKeyEquiv U).symm

theorem areaPrefixOrder_strict (U:Finset AreaSegment) :
    StrictMono (fun i=>areaKey ((areaPrefixOrder U i).val)) := by
  intro a b hab
  let E:=areaKeyEquiv U
  let I:Fin U.card≃o ↥(U.image areaKey):=
    (U.image areaKey).orderIsoOfFin (card_image_of_injective U areaKey_injective)
  have he (j:Fin U.card) : areaKey (E.symm (I j)).val=(I j).val :=
    congrArg Subtype.val (E.apply_symm_apply (I j))
  change areaKey (E.symm (I a)).val<areaKey (E.symm (I b)).val
  rw [he,he]
  exact I.strictMono hab

theorem areaPrefixOrder_complete (U:Finset AreaSegment) {x:AreaSegment} (hx:x∈U) :
    ∃ j:Fin U.card,(areaPrefixOrder U j).val=x :=
  ⟨(areaPrefixOrder U).symm ⟨x,hx⟩,
    congrArg Subtype.val ((areaPrefixOrder U).apply_symm_apply ⟨x,hx⟩)⟩

theorem area_same_prime_slope {a b:AreaSegment} (hp:a.val.1=b.val.1)
    (hj:a.val.2<b.val.2) : areaSlope b<areaSlope a := by
  have hC:areaSegmentCost a=areaSegmentCost b:=by
    unfold areaSegmentCost
    rw [hp]
  have hG:areaSegmentGain b<areaSegmentGain a:=segmentGain_strictAnti a.property.2.2 hj
  unfold areaSlope
  rw [hC]
  exact div_lt_div_of_pos_right hG (by linarith [areaSegmentCost_ge b])

/-- Every earlier level at a prime is present before the corresponding
segment in the true greedy list. Thus the ordered prefix is physically
realizable as prime powers, not an arbitrary order of labelled digits. -/
theorem areaPrefixOrder_lower_level (U:Finset AreaSegment) (q:AreaSegment)
    (hU:∀ r:AreaSegment,r∈U↔areaKey r<areaKey q)
    (i:Fin U.card) (r:AreaSegment)
    (hp:r.val.1=((areaPrefixOrder U i).val).val.1)
    (hj:r.val.2<((areaPrefixOrder U i).val).val.2) :
    ∃ j:Fin U.card,j < i ∧ (areaPrefixOrder U j).val=r := by
  have hSlope:=area_same_prime_slope hp hj
  have hK:areaKey r<areaKey (areaPrefixOrder U i).val:=by
    unfold areaKey
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by linarith))
  have hQi:areaKey (areaPrefixOrder U i).val<areaKey q:=
    (hU _).mp (areaPrefixOrder U i).property
  obtain ⟨j,hj'⟩:=areaPrefixOrder_complete U ((hU r).mpr (hK.trans hQi))
  refine ⟨j,?_ ,hj'⟩
  apply (areaPrefixOrder_strict U).lt_iff_lt.mp
  rw [hj']
  exact hK

end Erdos1189
