module
public import SharpSparseBases.AlgorithmTwoDirectTrials
public import SharpSparseBases.AlgorithmSourceLoop
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Direct two-factor source algorithm: enumerate every actual sampled and
pivot trial on the current residual; compare the immediate one-row finish
with every subsequent completion using the accumulated literal box cost. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Real

variable {N m:ℕ}

def relabelTwo (T : TwoTable N m N) (S:Finset (Fin m)) : TwoTable N S.card N where
  F x a z:=T.F x (S.orderEmbOfFin rfl a) z
  injective_row _a z:=T.injective_row _ z
  injective_target x z:=fun _a _b h=>(S.orderEmbOfFin rfl).injective (T.injective_target x z h)
  injective_middle _x _a _z i:=Fin.elim0 i

def mapResidualTrial (S:Finset (Fin m)) (t:TwoTrial N S.card N) : TwoTrial N m N :=
  ⟨t.box,t.marks.map (S.orderEmbOfFin rfl).toEmbedding,t.cost⟩

def directResidualTrials (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m)) : List (TwoTrial N m N) :=
  (directTrials (relabelTwo T S) x).map (mapResidualTrial S)

theorem residualTrial_sound (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m)) (t:TwoTrial N m N)
    (ht:t∈directResidualTrials T x S) :
    t.cost=gridBoxCost (fun _=>1) 1 t.box ∧ t.marks⊆S ∧
      t.marks⊆FiniteFifty.pairCover T t.box.rows t.box.last := by
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ht
  obtain ⟨hc,hm⟩:=directTrials_sound (relabelTwo T S) x q hq
  refine ⟨hc,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp ha
    exact S.orderEmbOfFin_mem rfl i
  · intro a ha
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ha
    exact (FiniteFifty.mem_pairCover T _ _ _).mpr ((FiniteFifty.mem_pairCover (relabelTwo T S) q.box.rows q.box.last i).mp (hm hi))

theorem residualTrial_count (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m))
    (t:TwoTrial N S.card N) (ht:t∈directTrials (relabelTwo T S) x) :
    (newlyServed S (mapResidualTrial S t)).card=t.marks.card := by
  have hm:mapResidualTrial S t∈directResidualTrials T x S:=List.mem_map.mpr ⟨t,ht,rfl⟩
  rw [newlyServed,Finset.inter_eq_right.mpr (residualTrial_sound T x S _ hm).2.1]
  simp [mapResidualTrial]

theorem residualTrial_fallback (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m)) (hS:S.Nonempty) :
    ∃ t∈directResidualTrials T x S,0<(newlyServed S t).card := by
  let a:Fin S.card:=⟨0,Finset.card_pos.mpr hS⟩
  obtain ⟨t,ht,ha⟩:=directTrials_nonempty_mark (relabelTwo T S) x a
  refine ⟨mapResidualTrial S t,List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩
  rw [residualTrial_count T x S t ht]
  exact Finset.card_pos.mpr ⟨a,ha⟩

theorem residualTrial_good (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m))
    (hN:3≤N) (L:ℝ) (hL:250≤L) (hNL:(N:ℝ)=exp L)
    (hrlo:exp (L/2)/L<(S.card:ℝ)) (hrhi:(S.card:ℝ)≤exp (L/2)) :
    ∃ t∈directResidualTrials T x S,0<(newlyServed S t).card ∧
      (t.cost:ℝ)≤(33*log L/L)*((newlyServed S t).card:ℝ) := by
  obtain ⟨t,ht,hp,hc⟩:=directFiniteStep (relabelTwo T S) hN L hL hNL hrlo hrhi x
  refine ⟨mapResidualTrial S t,List.mem_map.mpr ⟨t,ht,rfl⟩,?_ ,?_⟩
  · rwa [residualTrial_count T x S t ht]
  · rw [residualTrial_count T x S t ht]
    exact hc

def directFinish (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m)) : TwoBox N N :=
  twoBox {x} (S.image fun a=>T.F x a emptyMiddle)

def twoCost (B:TwoBox N N) : ℚ := gridBoxCost (fun _=>1) 1 B

theorem twoCost_eq (B:TwoBox N N) : twoCost B=(B.rows.card:ℚ)+B.last.card := by
  simp [twoCost,gridBoxCost]

theorem directFinish_cover (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m)) :
    S⊆FiniteFifty.pairCover T (directFinish T x S).rows (directFinish T x S).last := by
  intro a ha
  exact (FiniteFifty.mem_pairCover T _ _ a).mpr ⟨x,by simp [directFinish,twoBox],
    Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩

theorem directFinish_cost (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m)) :
    twoCost (directFinish T x S)≤1+S.card := by
  rw [twoCost_eq]
  have hc: (S.image (fun a=>T.F x a emptyMiddle)).card≤S.card:=Finset.card_image_le
  simp only [directFinish,twoBox,Finset.card_singleton,Nat.cast_one]
  exact add_le_add_right (by exact_mod_cast hc) 1

theorem twoCost_union (A B:TwoBox N N) : twoCost (unionGridBox A B)≤twoCost A+twoCost B :=
  unionGridBox_cost A B _ _ (fun i=>Fin.elim0 i) (by norm_num)

/-- At every step record the cost of finishing now, including at the outset.
The recursive branch keeps the previous physical box's actual union. -/
def directComplete (T:TwoTable N m N) (x:Fin N) : ℕ→Finset (Fin m)→TwoBox N N→TwoBox N N
  | 0,S,cur=>unionGridBox cur (directFinish T x S)
  | n+1,S,cur=>
    let now:=unionGridBox cur (directFinish T x S)
    if S=∅ then cur else
      match bestTrial S (directResidualTrials T x S) with
      | none=>now
      | some t=>
        let later:=directComplete T x n (S\t.marks) (unionGridBox cur t.box)
        if twoCost now≤twoCost later then now else later

theorem directComplete_immediate (T:TwoTable N m N) (x:Fin N) (n:ℕ) (S:Finset (Fin m)) (cur:TwoBox N N) :
    twoCost (directComplete T x n S cur)≤twoCost cur+1+S.card := by
  cases n with
  | zero=>
    unfold directComplete
    have h:=twoCost_union cur (directFinish T x S)
    linarith [directFinish_cost T x S]
  | succ n=>
    unfold directComplete
    split
    · linarith [show (0:ℚ)≤S.card by positivity]
    · split
      · have h:=twoCost_union cur (directFinish T x S)
        linarith [directFinish_cost T x S]
      · dsimp only
        split
        · have h:=twoCost_union cur (directFinish T x S)
          linarith [directFinish_cost T x S]
        · have h:=twoCost_union cur (directFinish T x S)
          linarith [directFinish_cost T x S]

theorem directComplete_cover (T:TwoTable N m N) (x:Fin N) (n:ℕ)
    (S:Finset (Fin m)) (cur:TwoBox N N) :
    FiniteFifty.pairCover T cur.rows cur.last ∪ S ⊆
      FiniteFifty.pairCover T (directComplete T x n S cur).rows (directComplete T x n S cur).last := by
  have hnow : ∀ S : Finset (Fin m), ∀ cur : TwoBox N N,
      FiniteFifty.pairCover T cur.rows cur.last ∪ S ⊆
        FiniteFifty.pairCover T (unionGridBox cur (directFinish T x S)).rows
          (unionGridBox cur (directFinish T x S)).last := by
    intro S cur a ha
    rcases Finset.mem_union.mp ha with h|h
    · exact FiniteFifty.pairCover_mono T Finset.subset_union_left Finset.subset_union_left h
    · exact FiniteFifty.pairCover_mono T Finset.subset_union_right Finset.subset_union_right (directFinish_cover T x S h)
  induction n generalizing S cur with
  | zero=>exact hnow S cur
  | succ n ih=>
    by_cases he:S=∅
    · subst S; simp [directComplete]
    · obtain ⟨t,ht,hm,_,_⟩:=bestTrial_correct S (directResidualTrials T x S)
        (residualTrial_fallback T x S (Finset.ne_empty_iff_nonempty.mp he))
      simp only [directComplete,ite_eq_right he,ht]
      split
      · exact hnow S cur
      · apply Finset.Subset.trans _ (ih (S\t.marks) (unionGridBox cur t.box))
        intro a ha
        rcases Finset.mem_union.mp ha with ha|ha
        · exact Finset.mem_union_left _ (FiniteFifty.pairCover_mono T Finset.subset_union_left Finset.subset_union_left ha)
        · by_cases hb:a∈t.marks
          · exact Finset.mem_union_left _ (FiniteFifty.pairCover_mono T Finset.subset_union_right Finset.subset_union_right
                ((residualTrial_sound T x S t hm).2.2 hb))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hb⟩)

theorem directComplete_budget (T:TwoTable N m N) (x:Fin N) (hN:3≤N)
    (L:ℝ) (hL:250≤L) (hNL:(N:ℝ)=exp L) (n:ℕ)
    (S:Finset (Fin m)) (cur:TwoBox N N) (hn:S.card≤n) (hS:(S.card:ℝ)≤exp (L/2)) :
    (twoCost (directComplete T x n S cur):ℝ)≤(twoCost cur:ℝ)+
      (33*log L/L)*(S.card:ℝ)+1+exp (L/2)/L := by
  have hLp : 0<L:=by linarith
  have hlogp : 0<log L:=log_pos (by linarith)
  have hrate:0≤33*log L/L:=by positivity
  induction n generalizing S cur with
  | zero=>
    have hh:S.card=0:=by omega
    have hp:(twoCost (directComplete T x 0 S cur):ℝ)≤(twoCost cur:ℝ)+1+S.card:=by
      exact_mod_cast directComplete_immediate T x 0 S cur
    rw [hh] at hp ⊢
    simp only [Nat.cast_zero,mul_zero,add_zero] at hp ⊢
    linarith [show 0≤exp (L/2)/L by positivity]
  | succ n ih=>
    by_cases hlo:(S.card:ℝ)≤exp (L/2)/L
    · have hp:(twoCost (directComplete T x (n+1) S cur):ℝ)≤(twoCost cur:ℝ)+1+S.card:=by
        exact_mod_cast directComplete_immediate T x (n+1) S cur
      linarith [mul_nonneg hrate (Nat.cast_nonneg S.card)]
    · obtain ⟨q,hq,hqp,hqc⟩:=residualTrial_good T x S hN L hL hNL (lt_of_not_ge hlo) hS
      obtain ⟨t,ht,hm,hp,hmin⟩:=bestTrial_correct S (directResidualTrials T x S) ⟨q,hq,hqp⟩
      have hleft:=Finset.card_sdiff_add_card_inter S t.marks
      change (S\t.marks).card+(newlyServed S t).card=S.card at hleft
      have he:S≠∅:=by intro h;subst S;simp [newlyServed] at hp
      have hpos:(0:ℝ)<(newlyServed S t).card:=by exact_mod_cast hp
      have hqpos:(0:ℝ)<(newlyServed S q).card:=by exact_mod_cast hqp
      have hrat:=hmin q hq hqp
      have hrat':(t.cost:ℝ)/(newlyServed S t).card≤(q.cost:ℝ)/(newlyServed S q).card:=by
        exact_mod_cast hrat
      have hc:(t.cost:ℝ)≤(33*log L/L)*(newlyServed S t).card:=
        (div_le_iff₀ hpos).mp (hrat'.trans ((div_le_iff₀ hqpos).mpr hqc))
      have hsub:(S\t.marks).card≤S.card:=Finset.card_le_card Finset.sdiff_subset
      have hlater:=ih (S\t.marks) (unionGridBox cur t.box) (by omega)
        ((by exact_mod_cast hsub : ((S\t.marks).card:ℝ)≤S.card).trans hS)
      have hunion:(twoCost (unionGridBox cur t.box):ℝ)≤(twoCost cur:ℝ)+(t.cost:ℝ):=by
        have hh:=twoCost_union cur t.box
        rw [twoCost,(residualTrial_sound T x S t hm).1] 
        exact_mod_cast hh
      have hchoose:(twoCost (directComplete T x (n+1) S cur):ℝ)≤
          (twoCost (directComplete T x n (S\t.marks) (unionGridBox cur t.box)):ℝ):=by
        simp only [directComplete,ite_eq_right he,ht]
        split
        · exact_mod_cast ‹_ ≤ _›
        · rfl
      have hl:( (S\t.marks).card:ℝ)+(newlyServed S t).card=S.card:=by exact_mod_cast hleft
      calc
        _ ≤ _ := hchoose
        _ ≤ _ := hlater
        _ ≤ (twoCost cur:ℝ)+(33*log L/L)*(S.card:ℝ)+1+exp (L/2)/L := by
          rw [←hl,mul_add]
          linarith

def directTwoProgram (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m)) : TwoBox N N :=
  directComplete T x S.card S emptyGridBox

theorem directTwoProgram_finite_fifty (T:TwoTable N m N) (x:Fin N) (S:Finset (Fin m))
    (hN:3≤N) (hS:(S.card:ℝ)≤sqrt N) :
    S⊆FiniteFifty.pairCover T (directTwoProgram T x S).rows (directTwoProgram T x S).last ∧
      (twoCost (directTwoProgram T x S):ℝ)≤50*sqrt N*log (log N)/log N := by
  refine ⟨(Finset.subset_union_right).trans (directComplete_cover T x S.card S emptyGridBox),?_⟩
  have hN':(3:ℝ)≤N:=by exact_mod_cast hN
  have hNp:0<(N:ℝ):=by linarith
  have hzero:twoCost (emptyGridBox:TwoBox N N)=0:=by simp [twoCost_eq,emptyGridBox]
  have hroot:exp (log (N:ℝ)/2)=sqrt N:=by
    rw [sqrt_eq_rpow,rpow_def_of_pos hNp]
    congr 1; ring
  by_cases hs:(N:ℝ)≤exp 250
  · have hc:=directComplete_immediate T x S.card S emptyGridBox
    rw [hzero,zero_add] at hc
    have hc':(twoCost (directTwoProgram T x S):ℝ)≤1+S.card:=by exact_mod_cast hc
    have hb:=FiniteFifty.small_order_bound hN' hs
    have hrootp:0<sqrt (N:ℝ):=sqrt_pos.2 hNp
    have hm:=mul_le_mul_of_nonneg_right hb hrootp.le
    have he:(1+1/sqrt (N:ℝ))*sqrt N=1+sqrt N:=by field_simp;ring
    rw [he] at hm
    exact hc'.trans ((add_le_add_right hS 1).trans (by convert hm using 1;ring))
  · have hL:250≤log (N:ℝ):=(le_log_iff_exp_le hNp).mpr (le_of_not_ge hs)
    have hc:=directComplete_budget T x hN (log N) hL (exp_log hNp).symm S.card S emptyGridBox le_rfl (by rw [hroot];exact hS)
    rw [hzero,Rat.cast_zero,zero_add,hroot] at hc
    have hp:0<log (N:ℝ):=log_pos (by linarith)
    have hg:0<log (log (N:ℝ)):=log_pos (by linarith)
    have hlog:5<log (log (N:ℝ)):=by linarith [(FiniteFifty.large_log_bounds hL).1]
    let v:=sqrt (N:ℝ)/log N
    have hE:1≤v:=by
      unfold v
      rw [←hroot]
      apply (le_div_iff₀ hp).mpr
      have he:=(FiniteFifty.large_exponential_comparisons hL).2.trans (exp_le_exp.mpr (by linarith : 3*log (N:ℝ)/8≤log N/2))
      have hh:=le_self_pow₀ (by linarith : 1≤log (N:ℝ)) (by decide : 7≠0)
      simpa only [one_mul] using hh.trans he
    have hK:0≤33*log (log (N:ℝ))/log N:=by positivity
    have hmul:=mul_le_mul_of_nonneg_left hS hK
    have hu:(33*log (log (N:ℝ))/log N)*sqrt N=33*v*log (log N):=by unfold v;ring
    rw [hu] at hmul
    have hF:1+v≤17*v*log (log N):=by
      calc
        _≤2*v:=by linarith
        _≤v*(17*log (log N)):=by rw [mul_comm 2 v];exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _=_:=by ring
    change (twoCost (directComplete T x S.card S emptyGridBox):ℝ)≤_
    calc
      _≤(33*log (log (N:ℝ))/log N)*S.card+1+v:=hc
      _≤33*v*log (log N)+(1+v):=by linarith
      _≤33*v*log (log N)+17*v*log (log N):=add_le_add_right hF _
      _=_:=by unfold v;ring

end SharpSparseBases.Algorithm
