module
public import SharpSparseBases.AlgorithmPivotExpectation
import Mathlib.Tactic

/-! Every favorable source pivot has a deterministic actual trial no more
expensive per new mark than the printed Bernoulli bound. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C : ℕ} {Z : Fin d→Type} [∀ i,DecidableEq (Z i)]

theorem pivotCandidate_complete (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (hL:PartialGridLatin E)
    (F : Finset (GridCell (Fin R) (Fin N) Z)) (hF:F⊆MarkedCells E)
    (z:GridTuple Z) (p:Fin R) (s:ℕ) (hs:0<s) (hs':s≤R-1)
    (S:Finset (Fin R)) (hS:S.card=s) (hne:∀ x∈S,x≠p)
    (H W r:ℝ) (hH:0<H) (hW:0≤W)
    (hgood:∀ x∈S,H/2≤(pivotIntersection F z p x:ℝ))
    (hr:(rawPivotColumns F p z).card≤r)
    (costMid:Fin d→ℚ) (costLast:ℚ) (hm0:∀i,0≤costMid i) (hl0:0≤costLast)
    (hm:∀i,(costMid i:ℝ)≤W) (hl:(costLast:ℝ)≤W) :
    ∃ t:Trial (Fin C) (GridBox R N Z),
      pivotCandidate E F z p s costMid costLast=some t ∧ t.marks.Nonempty ∧
      (t.cost:ℝ)≤(t.marks.card:ℝ)*(4/H*((s:ℝ)+W*(d+r/s))) := by
  classical
  let rows:=topRows (pivotIntersection F z p) p s
  let P:=rawPivotColumns F p z
  let ys:=P.sort (·≤·)
  let marks:=pivotColumnMarks E z rows
  let cs:=ys.map fun y=>(costLast,marks y)
  let c:ℚ:=rows.card+∑ i,costMid i
  let prob:ℚ:=1/s
  have hrows : rows.card=s := topRows_card _ _ _ hs'
  have htop : ∀ x∈rows,H/2≤(pivotIntersection F z p x:ℝ) := by
    intro x hx
    by_cases h:x∈S
    · exact hgood x h
    · have hn : ¬ S⊆rows := by
        intro hsub
        have he:=Finset.eq_of_subset_of_card_le hsub (by rw [hrows,hS])
        exact h (he ▸ hx)
      obtain ⟨y,hy,hy'⟩:=Finset.not_subset.mp hn
      exact (hgood y hy).trans (by exact_mod_cast topRows_dominates _ p s x y hx hy' (hne y hy))
  have hsub : ∀ x∈rows, pivotIntersection F z p x≤(P.filter fun y=>(x,z,y)∈MarkedCells E).card := by
    intro x _
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hP,hF'⟩:=Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨hP,hF ((Finset.mem_filter.mp hF').2)⟩
  have hsum : (s:ℝ)*(H/2)≤∑ x∈rows,((P.filter fun y=>(x,z,y)∈MarkedCells E).card:ℝ) := by
    simpa [hrows] using (Finset.sum_le_sum (s:=rows)
      (f:=fun _=>H/2) (g:=fun x=>((P.filter fun y=>(x,z,y)∈MarkedCells E).card:ℝ))
      fun x hx=>(htop x hx).trans (by exact_mod_cast hsub x hx))
  have hi : (∑ x∈rows,((P.filter fun y=>(x,z,y)∈MarkedCells E).card:ℝ))≤
      ∑ a:Fin C,((pivotMarkedFilter E z rows P a).card:ℝ) := by
    simp only [markedFilter_card]
    exact_mod_cast weightedPivot_incidence_bound hL z rows P
  have hlow := pivotCoverage_lower E hL z rows P s hs hrows costLast
  change (∑ a:Fin C,((pivotMarkedFilter E z rows P a).card:ℚ))/(2*s)≤pivotCoverage prob ∅ cs at hlow
  have hlow' : (∑ a:Fin C,((pivotMarkedFilter E z rows P a).card:ℝ))/(2*s)≤
      (pivotCoverage prob ∅ cs:ℝ) := by
    have hc := (Rat.cast_mono (K:=ℝ) hlow)
    push_cast at hc
    exact hc
  have hsR : 0<(s:ℝ) := by exact_mod_cast hs
  have hu : H/4≤(pivotCoverage prob ∅ cs:ℝ) := by
    apply le_trans _ hlow'
    apply (le_div_iff₀ (by positivity : 0<2*(s:ℝ))).mpr
    linarith only [hsum,hi]
  have hu0 : 0<pivotCoverage prob ∅ cs := by exact_mod_cast (show 0<(pivotCoverage prob ∅ cs:ℝ) by linarith)
  have hp : 0≤prob := by unfold prob; positivity
  have hp1 : prob≤1 := by unfold prob; exact (div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast hs)
  have hc0 : 0≤c := by unfold c; exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _=>hm0 i)
  have hcs0 : ∀ x∈cs,0≤x.1 := by
    intro x hx
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp hx
    exact hl0
  let ds:=pivotSelect prob c ∅ cs
  let cols:=chosenColumns ys ds
  let box:GridBox R N Z:=⟨rows,fun i=>{z i},cols⟩
  let t:Trial (Fin C) (GridBox R N Z):=⟨box,pivotMarksOf marks cols,gridBoxCost costMid costLast box⟩
  have ht : pivotCandidate E F z p s costMid costLast=some t := by
    simp [pivotCandidate,rows,P,ys,marks,cs,c,prob,ds,cols,box,t,hs.ne',not_lt.mpr hs']
    simpa [prob,cs,marks,ys,P,rows,one_div] using hu0
  have hrea : pivotRealized c ∅ cs ds = (t.cost,t.marks) := by
    rw [realized_columns marks costLast c ∅ ys ds (Finset.sort_nodup _ _)]
    simp [t,box,gridBoxCost,c,cols]
  have hout := pivotSelect_correct prob c hp hp1 hc0 ∅ cs hcs0 hu0
  change 0<((pivotRealized c ∅ cs ds).2.card:ℚ) ∧ _ at hout
  rw [hrea] at hout
  have hn : t.marks.Nonempty := Finset.card_pos.mp (by exact_mod_cast hout.1)
  have hcost : (pivotCost prob c cs:ℝ)≤(s:ℝ)+W*(d+r/s) := by
    have hmid : (∑ i:Fin d,(costMid i:ℝ))≤W*d := by
      simpa [mul_comm] using Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin d))) (f:=fun i=>(costMid i:ℝ)) (g:=fun _=>W) fun i _=>hm i
    have hlast : (costLast:ℝ)*(P.card:ℝ)/s≤W*r/s :=
      div_le_div_of_nonneg_right (mul_le_mul hl hr (by positivity) hW) hsR.le
    have hsum' : (cs.map Prod.fst).sum=(P.card:ℚ)*costLast := by
      simp [cs,ys,List.map_map,Function.comp_def]
    unfold pivotCost
    rw [hsum']
    unfold c prob
    push_cast
    change (rows.card:ℝ)+(∑ i:Fin d,(costMid i:ℝ))+(1/(s:ℝ))*((P.card:ℝ)*costLast)≤_
    rw [hrows]
    calc
      _ = (s:ℝ)+(∑ i:Fin d,(costMid i:ℝ))+(costLast:ℝ)*(P.card:ℝ)/s := by ring
      _ ≤ (s:ℝ)+W*d+W*r/s := add_le_add (add_le_add (le_refl (s:ℝ)) hmid) hlast
      _ = _ := by ring
  have hrat : (t.cost:ℝ)/(t.marks.card:ℝ)≤(pivotCost prob c cs:ℝ)/(pivotCoverage prob ∅ cs:ℝ) := by
    exact_mod_cast hout.2
  have hp0 : 0<(pivotCoverage prob ∅ cs:ℝ) := by exact_mod_cast hu0
  have hcost0 : 0≤(pivotCost prob c cs:ℝ) := by exact_mod_cast pivotCost_nonneg prob c hp hc0 cs hcs0
  have hf : (pivotCost prob c cs:ℝ)/(pivotCoverage prob ∅ cs:ℝ)≤
      4/H*((s:ℝ)+W*(d+r/s)) := by
    refine (div_le_div_of_nonneg_left hcost0 (by positivity : 0<H/4) hu).trans ?_
    convert div_le_div_of_nonneg_right hcost (by positivity : 0≤H/4) using 1
    ring
  have hnR : 0<(t.marks.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  exact ⟨t,ht,hn,by simpa [mul_comm] using (div_le_iff₀ hnR).mp (hrat.trans hf)⟩

end SharpSparseBases.Algorithm
