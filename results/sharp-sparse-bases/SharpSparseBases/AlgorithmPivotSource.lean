module
public import SharpSparseBases.AlgorithmPivotDispatch
import Mathlib.Tactic

/-! Transfer the actual retained-grid exceptional witness to the
deterministic enumerated pivot on original physical cells. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C : ℕ} {Z : Fin d→Type} [∀ i,DecidableEq (Z i)]

theorem rawPivotColumns_remaining_card (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (hL:PartialGridLatin (restrictRemaining E remaining))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (hF:F⊆MarkedCells (restrictRemaining E remaining))
    (p:Fin R) (z:GridTuple Z) :
    (rawPivotColumns F p z).card≤remaining.card := by
  classical
  let P:=rawPivotColumns F p z
  have hm (y : P) : ∃ c∈remaining,(p,z,y.val)∈restrictRemaining E remaining c := by
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp (hF (Finset.mem_filter.mp y.property).2)
    have he : c∈remaining := by
      by_contra hn
      simp [restrictRemaining,hn] at hc
    exact ⟨c,he,hc⟩
  let f : P→↥remaining := fun y=>⟨(hm y).choose,(hm y).choose_spec.1⟩
  have hi : Function.Injective f := by
    intro y y' he
    have hc := congrArg Subtype.val he
    have hy := (hm y').choose_spec.2
    change (hm y).choose=(hm y').choose at hc
    rw [←hc] at hy
    exact Subtype.ext (hL.last_unique _ _ _ _ _ (hm y).choose_spec.2 hy)
  have hh:=Fintype.card_le_of_injective f hi
  simpa [P] using hh

theorem pivotTrials_from_exceptional_grid (order : ∀ i,List (Z i)) (horder:∀ i a,a∈order i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (hL:PartialGridLatin (restrictRemaining E remaining))
    (v:ℕ) (hv:v≤remaining.card)
    {b:Fin d→ℕ} {g:GridDraw Z b}
    (G:RetainedGrid (dyadicClass (restrictRemaining E remaining) v) g)
    (p:Fin R) (S:Finset (Fin R)) (hne:∀ x∈S,x≠p) (k:GridIndex b)
    (H W:ℝ) (hH:0<H) (hW:0≤W) (hr0:0<remaining.card) (s:ℕ) (hs:0<s)
    (hcount:(S.card:ℝ)*H≤∑ x∈S,((gridCommonTupleColumns G p x k).card:ℝ))
    (hslarge:(s:ℝ)*remaining.card≤(S.card:ℝ)*H/2)
    (costMid:Fin d→ℚ) (costLast:ℚ) (hm0:∀i,0≤costMid i) (hl0:0≤costLast)
    (hm:∀i,(costMid i:ℝ)≤W) (hl:(costLast:ℝ)≤W) :
    ∃ t:Trial (Fin C) (GridBox R N Z),t∈allPivotTrials order E remaining costMid costLast ∧
      t.marks.Nonempty ∧ (t.cost:ℝ)≤(t.marks.card:ℝ)*(4/H*((s:ℝ)+W*(d+(remaining.card:ℝ)/s))) := by
  classical
  let F:=dyadicClass (restrictRemaining E remaining) v
  let z:=gridValue g k
  let r:ℝ:=remaining.card
  let J:=S.filter (fun x=>H/2≤(gridCommonTupleColumns G p x k).card)
  have hF : F⊆MarkedCells (restrictRemaining E remaining) := Finset.filter_subset _ _
  have hr : (rawPivotColumns F p z).card≤remaining.card := rawPivotColumns_remaining_card E remaining hL F hF p z
  have hcap (x:Fin R) : ((gridCommonTupleColumns G p x k).card:ℝ)≤r := by
    unfold r; exact_mod_cast (Finset.card_le_card ((gridCommonTuple_raw_subset G p x k).trans Finset.inter_subset_left)).trans hr
  have hJ : (S.card:ℝ)*H/2≤(J.card:ℝ)*r := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun x=>H/2≤(gridCommonTupleColumns G p x k).card)
      (fun x=>((gridCommonTupleColumns G p x k).card:ℝ))
    have h1 : (∑ x∈J,((gridCommonTupleColumns G p x k).card:ℝ))≤(J.card:ℝ)*r := by
      calc
        _ ≤ ∑ x∈J,r := Finset.sum_le_sum (fun x _=>hcap x)
        _ = _ := by simp
    have h2 : (∑ x∈S.filter (fun x=>¬H/2≤(gridCommonTupleColumns G p x k).card),
      ((gridCommonTupleColumns G p x k).card:ℝ))≤(S.card:ℝ)*(H/2) := by
      calc
        _ ≤ ∑ _x∈S.filter (fun x=>¬H/2≤(gridCommonTupleColumns G p x k).card),H/2 :=
          Finset.sum_le_sum (fun x hx=>le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2))
        _ = ((S.filter (fun x=>¬H/2≤(gridCommonTupleColumns G p x k).card)).card:ℝ)*(H/2) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    change (∑ x∈J,_) + _ = _ at hsplit
    linarith only [h1,h2,hsplit,hcount]
  have hrpos : 0<r := by unfold r; exact_mod_cast hr0
  have hsj : s≤J.card := by
    exact_mod_cast le_of_mul_le_mul_right (hslarge.trans hJ) hrpos
  obtain ⟨rows,hrows,hcard⟩:=Finset.exists_subset_card_eq hsj
  have hsne : ∀ x∈rows,x≠p := fun x hx=>hne x (Finset.mem_filter.mp (hrows hx)).1
  have hs' : s≤R-1 := by
    have hh : rows⊆Finset.univ.erase p := fun x hx=>Finset.mem_erase.mpr ⟨hsne x hx,Finset.mem_univ _⟩
    simpa [hcard] using Finset.card_le_card hh
  have hgood : ∀ x∈rows,H/2≤(pivotIntersection F z p x:ℝ) := by
    intro x hx
    exact ((Finset.mem_filter.mp (hrows hx)).2).trans
      (by exact_mod_cast Finset.card_le_card (gridCommonTuple_raw_subset G p x k))
  exact pivotTrials_favorable order horder E remaining hL v hv z p s hs hs' rows hcard hsne H W r hH hW hgood (by unfold r; exact_mod_cast hr) costMid costLast hm0 hl0 hm hl

end SharpSparseBases.Algorithm
