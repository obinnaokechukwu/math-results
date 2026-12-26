module
public import SharpSparseBases.AlgorithmPivotSource
public import SharpSparseBases.WeightedSourcePivot
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open WeightedAsymptotic WeightedAsymptotic.Parameters
variable {d R N C:ℕ} {Z:Fin d→Type}
  [∀i,DecidableEq (Z i)]

theorem pivot_trials_source (P:Parameters d) (ε η:ℝ) (n:ℕ) (he:P.PivotEnvelope ε η n)
    (order:∀i,List (Z i)) (horder:∀i z,z∈order i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (hL:PartialGridLatin (restrictRemaining E remaining)) (hv:P.v n≤remaining.card)
    {g:GridDraw Z (fun i=>P.b i.castSucc n)}
    (G:RetainedGrid (dyadicClass (restrictRemaining E remaining) (P.v n)) g)
    (x:Fin R) (S:Finset (Fin R)) (hS:S.card=P.exceptional ε n) (hSpos:0<S.card)
    (hne:∀x'∈S,x'≠x) (hr:(remaining.card:ℝ)=P.r n) (hr0:0<remaining.card)
    (hW:0≤P.Wmax n)
    (hinter:∀x'∈S,P.pivotThreshold ε n≤((GridRowColumns G x∩GridRowColumns G x').card:ℝ))
    (hcommon:∀x'∈S,(GridRowColumns G x∩GridRowColumns G x').card≤
      d*P.pivotU n+∑ k:GridIndex (fun i=>P.b i.castSucc n),(gridCommonTupleColumns G x x' k).card)
    (costMid:Fin d→ℚ) (costLast:ℚ) (hm0:∀i,0≤costMid i) (hl0:0≤costLast)
    (hm:∀i,(costMid i:ℝ)≤P.Wmax n) (hl:(costLast:ℝ)≤P.Wmax n) :
    ∃ t:Trial (Fin C) (GridBox R N Z),t∈allPivotTrials order E remaining costMid costLast ∧
      t.marks.Nonempty ∧ (t.cost:ℝ)≤(t.marks.card:ℝ)*(η*(P.J n/P.L n)) := by
  classical
  let H := P.pivotH ε n
  let J := P.pivotThreshold ε n
  let U := P.pivotU n
  obtain ⟨hs,hH,hcount,hsize,hcost⟩ := he
  have hEll : (Fintype.card (GridIndex (fun i : Fin d=>P.b i.castSucc n)):ℝ)=P.ell n := by
    rw [gridIndex_card,Nat.cast_prod]
    rfl
  have hSpos' : 0<(S.card:ℝ) := by exact_mod_cast hSpos
  have hchoose : ∃ k : GridIndex (fun i : Fin d=>P.b i.castSucc n),
      (S.card:ℝ)*H < ∑ x'∈S,((gridCommonTupleColumns G x x' k).card:ℝ) := by
    by_contra! hn
    have hsum : (S.card:ℝ)*(J-d*U)≤∑ x'∈S,∑ k : GridIndex (fun i : Fin d=>P.b i.castSucc n),
        ((gridCommonTupleColumns G x x' k).card:ℝ) := by
      calc
        _ = ∑ _x'∈S,(J-d*U) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum (fun x' hx'=>by
          have hh : ((GridRowColumns G x∩GridRowColumns G x').card:ℝ)≤
            d*U+∑ k : GridIndex (fun i : Fin d=>P.b i.castSucc n),
              ((gridCommonTupleColumns G x x' k).card:ℝ) := by
            dsimp [U]
            exact_mod_cast hcommon x' hx'
          linarith only [hh,hinter x' hx'])
    rw [Finset.sum_comm] at hsum
    have hb : (∑ k : GridIndex (fun i : Fin d=>P.b i.castSucc n),
        ∑ x'∈S,((gridCommonTupleColumns G x x' k).card:ℝ))≤
        ∑ _k : GridIndex (fun i : Fin d=>P.b i.castSucc n),(S.card:ℝ)*H :=
      Finset.sum_le_sum (fun k _=>hn k)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hEll] at hb
    have hh := mul_lt_mul_of_pos_left hsize hSpos'
    dsimp [H,J,U] at *
    nlinarith only [hsum,hb,hh]
  obtain ⟨k,hk⟩ := hchoose
  obtain ⟨trial,htrial,hpos,hc⟩:=pivotTrials_from_exceptional_grid order horder E remaining hL
    (P.v n) hv G x S hne k H (P.Wmax n) hH hW hr0 (P.pivotS ε n) hs hk.le
    (by rw [hr,hS];exact hcount) costMid costLast hm0 hl0 hm hl
  refine ⟨trial,htrial,hpos,hc.trans ?_⟩
  rw [hr]
  exact mul_le_mul_of_nonneg_left hcost (by positivity)

end SharpSparseBases.Algorithm
