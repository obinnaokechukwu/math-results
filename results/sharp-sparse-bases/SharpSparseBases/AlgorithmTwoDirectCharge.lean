module
public import SharpSparseBases.AlgorithmTwoDirectOuter
public import SharpSparseBases.AlgorithmSourceBudget
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open Real
variable {N m:ℕ}

theorem residualTrial_single_ratio (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m)) (hS:S.Nonempty):
    ∃ t∈directResidualTrials T x S,0<(newlyServed S t).card ∧ (ratio S t:ℝ)≤2 := by
  let a:Fin S.card:=⟨0,Finset.card_pos.mpr hS⟩
  let q:TwoTrial N S.card N:=⟨twoBox {x} {(relabelTwo T S).F x a emptyMiddle},{a},2⟩
  have hq:q∈directTrials (relabelTwo T S) x:=by
    unfold directTrials directSingleTrials
    refine List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨a,?_⟩))
    norm_num [q,twoBox,gridBoxCost]
  let t:=mapResidualTrial S q
  have ht:t∈directResidualTrials T x S:=List.mem_map.mpr ⟨q,hq,rfl⟩
  have h:=residualTrial_count T x S q hq
  change (newlyServed S t).card=1 at h
  refine ⟨t,ht,by omega,?_⟩
  unfold ratio
  rw [h]
  norm_num [t,mapResidualTrial,q]

theorem directComplete_charge (T:TwoTable N m N) (x:Fin N) (rate:ℕ→ℝ)
    (hm:Antitone rate)
    (hg:∀ S:Finset (Fin m),S.Nonempty→∃t∈directResidualTrials T x S,
      0<(newlyServed S t).card ∧ (ratio S t:ℝ)≤rate S.card)
    (n:ℕ) (S:Finset (Fin m)) (cur:TwoBox N N) (hn:S.card≤n):
    (twoCost (directComplete T x n S cur):ℝ)≤(twoCost cur:ℝ)+1+trialBudgetReal rate S.card := by
  induction n generalizing S cur with
  | zero=>
    have hh:S.card=0:=by omega
    have hc:(twoCost (directComplete T x 0 S cur):ℝ)≤(twoCost cur:ℝ)+1+S.card:=by
      exact_mod_cast directComplete_immediate T x 0 S cur
    simpa [hh,trialBudgetReal] using hc
  | succ n ih=>
    by_cases he:S=∅
    · subst S; simp [directComplete,trialBudgetReal]
    · obtain ⟨q,hq,hqp,hqr⟩:=hg S (Finset.ne_empty_iff_nonempty.mp he)
      obtain ⟨t,ht,htm,htp,hmin⟩:=bestTrial_correct S (directResidualTrials T x S) ⟨q,hq,hqp⟩
      have hright:=((Rat.cast_mono (K:=ℝ) (hmin q hq hqp))).trans hqr
      have hp:(0:ℝ)<(newlyServed S t).card:=by exact_mod_cast htp
      have hcost:(t.cost:ℝ)≤rate S.card*(newlyServed S t).card:=by
        apply (div_le_iff₀ hp).mp
        simpa [ratio] using hright
      have hleft:=Finset.card_sdiff_add_card_inter S t.marks
      change (S\t.marks).card+(newlyServed S t).card=S.card at hleft
      have hunion:(twoCost (unionGridBox cur t.box):ℝ)≤(twoCost cur:ℝ)+(t.cost:ℝ):=by
        have hh:=twoCost_union cur t.box
        rw [twoCost,(residualTrial_sound T x S t htm).1]
        exact_mod_cast hh
      have hchoose:(twoCost (directComplete T x (n+1) S cur):ℝ)≤
          (twoCost (directComplete T x n (S\t.marks) (unionGridBox cur t.box)):ℝ):=by
        simp only [directComplete,ite_eq_right he,ht]
        split
        · exact_mod_cast ‹_ ≤ _›
        · rfl
      have hrec:=ih (S\t.marks) (unionGridBox cur t.box) (by omega)
      have hcharge:=trialBudgetReal_step rate hm (S\t.marks).card (newlyServed S t).card
      rw [hleft] at hcharge
      linarith

theorem directProgram_charge_bound (T:TwoTable N m N) (x:Fin N) (hm:0<m)
    (cutoff:ℕ) (coef J L:ℝ) (hc:0≤coef) (hJ:0≤J) (hL:0<L)
    (hgood:∀ S:Finset (Fin m),cutoff<S.card→∃t∈directResidualTrials T x S,
      0<(newlyServed S t).card ∧ (ratio S t:ℝ)≤WeightedAsymptotic.charge m 2 coef J L S.card):
    (twoCost (directTwoProgram T x Finset.univ):ℝ)≤1+coef*(m:ℝ)*(J+2)/L+2*(cutoff:ℝ):=by
  let rate:=WeightedAsymptotic.charge m 2 coef J L
  have hmono:=cutoffRate_antitone rate (WeightedAsymptotic.charge_antitone hm hc hL) cutoff 2 (by norm_num)
  have hg:∀ S:Finset (Fin m),S.Nonempty→∃t∈directResidualTrials T x S,
    0<(newlyServed S t).card ∧ (ratio S t:ℝ)≤cutoffRate rate cutoff 2 S.card:=by
    intro S hS
    by_cases h:S.card≤cutoff
    · obtain ⟨t,ht,hp,hr⟩:=residualTrial_single_ratio T x S hS
      refine ⟨t,ht,hp,hr.trans ?_⟩
      have hh:=WeightedAsymptotic.charge_nonneg (h:=2) hm hc hJ hL S.card
      simp only [cutoffRate,ite_eq_left h,rate]
      linarith
    · obtain ⟨t,ht,hp,hr⟩:=hgood S (lt_of_not_ge h)
      exact ⟨t,ht,hp,by simpa [cutoffRate,h,rate] using hr⟩
  have h:=directComplete_charge T x _ hmono hg m Finset.univ emptyGridBox (by simp)
  have hzero:twoCost (emptyGridBox:TwoBox N N)=0:=by simp [twoCost_eq,emptyGridBox]
  simp only [Finset.card_univ,Fintype.card_fin,hzero,Rat.cast_zero,zero_add] at h
  unfold directTwoProgram
  rw [Finset.card_univ,Fintype.card_fin]
  -- both sides use the actual same telescoping charge.
  have hmain:trialBudgetReal rate m≤coef*(m:ℝ)*(J+2)/L:=by
    rw [trialBudgetReal_eq_sum]
    exact WeightedAsymptotic.charge_sum hc hL
  have hb:=cutoffRate_budget rate cutoff m 2 (by norm_num)
  linarith

end SharpSparseBases.Algorithm
