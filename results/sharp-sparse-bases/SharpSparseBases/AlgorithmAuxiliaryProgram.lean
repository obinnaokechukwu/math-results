module
public import SharpSparseBases.AlgorithmAuxiliaryWeight
public import SharpSparseBases.AlgorithmSourceUpper
public import SharpSparseBases.WeightedSourceRange
import Mathlib.Tactic

/-! The literal sizes-only individual-representative branch and the
single integer auxiliary weight for the executable source program. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Filter Topology Real
open scoped BigOperators
open WeightedAsymptotic WeightedAsymptotic.Parameters

variable {d R N C : ℕ} {Z : Fin d→Type} [∀ i,DecidableEq (Z i)]

def singleRepresentative (p : GridCell (Fin R) (Fin N) Z) : GridBox R N Z :=
  ⟨{p.1},fun i=>{p.2.1 i},{p.2.2}⟩

/-- Scan only the supplied incidence lists: take their first cell and
combine its axes, without enumerating the declared ambient alphabets. -/
def individualRepresentatives : List (List (GridCell (Fin R) (Fin N) Z))→Option (GridBox R N Z)
  | []=>some emptyGridBox
  | []::_=>none
  | (p::_)::ss=>(individualRepresentatives ss).map (unionGridBox (singleRepresentative p))

theorem individualRepresentatives_correct (ss : List (List (GridCell (Fin R) (Fin N) Z)))
    (h : ∀ s∈ss,s≠[]) (w : Fin d→ℚ) (v : ℚ)
    (hw : ∀ i,0≤w i) (hv : 0≤v) :
    ∃ B,individualRepresentatives ss=some B ∧
      (∀ s∈ss,∃ p∈s,p.1∈B.rows ∧ (∀ i,p.2.1 i∈B.middle i) ∧ p.2.2∈B.last) ∧
      gridBoxCost w v B≤ss.length*(1+(∑ i,w i)+v) := by
  induction ss with
  | nil=>
    refine ⟨emptyGridBox,rfl,?_,?_⟩
    · intro s hs; simp at hs
    · simp [gridBoxCost,emptyGridBox]
  | cons s ss ih=>
    cases s with
    | nil=>exact False.elim (h [] (by simp) rfl)
    | cons p ys=>
      obtain ⟨B,hB,hcov,hcost⟩:=ih (fun s hs=>h s (by simp [hs]))
      refine ⟨unionGridBox (singleRepresentative p) B,by simp [individualRepresentatives,hB],?_,?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl|hs
        · exact ⟨p,by simp,by simp [unionGridBox,singleRepresentative],
            fun i=>by simp [unionGridBox,singleRepresentative],by simp [unionGridBox,singleRepresentative]⟩
        · obtain ⟨q,hq,hx,hz,hy⟩:=hcov s hs
          exact ⟨q,hq,Finset.mem_union_right _ hx,fun i=>Finset.mem_union_right _ (hz i),
            Finset.mem_union_right _ hy⟩
      · have hc:=unionGridBox_cost (singleRepresentative p) B w v hw hv
        have hs:gridBoxCost w v (singleRepresentative p)=1+(∑ i,w i)+v:=by
          simp [gridBoxCost,singleRepresentative,add_assoc]
        rw [hs] at hc
        calc
          _ ≤ 1+(∑i,w i)+v+gridBoxCost w v B:=hc
          _ ≤ 1+(∑i,w i)+v+ss.length*(1+(∑i,w i)+v):=by linarith
          _ = _ := by simp only [List.length_cons,Nat.cast_succ]; ring

variable [∀ i,Fintype (Z i)]

/-- Actual source program with the integer auxiliary weight and the
source sizes-only early branch. -/
def auxiliaryProgram (order : ∀ i,List (Z i)) (horder : ∀ i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hN : 0<N) : Option (GridBox R N Z) :=
  let W:ℚ:=auxiliaryWeight (d+2) N C
  if N>C^(2*(d+2)) then individualRepresentatives (List.ofFn input)
  else sourceProgram order horder seed input N hN (fun _=>W) W

theorem auxiliaryProgram_branch_covers (order : ∀ i,List (Z i)) (horder : ∀ i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hN : 0<N) (hE:∀ a,input a≠[]) (hsize:N>C^(2*(d+2))) :
    ∃ B,auxiliaryProgram order horder seed input hN=some B ∧
      (∀ a,boxCovers (fun c=>(input c).toFinset) B a) ∧
      gridBoxCost (fun _=>1) 1 B≤(C:ℚ)*(d+2:ℕ) := by
  obtain ⟨B,hB,hc,hcost⟩:=individualRepresentatives_correct (List.ofFn input)
    (by intro s hs; obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hs; exact hE a)
    (fun _=>1) 1 (by intro i; norm_num) (by norm_num)
  refine ⟨B,by simp [auxiliaryProgram,hsize,hB],?_,?_⟩
  · intro a
    obtain ⟨p,hp,hx,hz,hy⟩:=hc (input a) (List.mem_ofFn.mpr ⟨a,rfl⟩)
    exact ⟨p.1,hx,p.2.1,hz,p.2.2,hy,List.mem_toFinset.mpr hp⟩
  · norm_num at hcost ⊢
    convert hcost using 1; ring

/-- The actual same integer-weight source program achieves both bounds.
For the solved-table case the literal request mass has collision factor one;
no growing real weights or rate-dependent choices are supplied to the program. -/
theorem auxiliaryProgram_small_sides {d:ℕ} (R N C:ℕ→ℕ) (Z:ℕ→Fin d→Type)
    [∀ n i,Fintype (Z n i)] [∀ n i,DecidableEq (Z n i)] [∀ n i,Nonempty (Z n i)]
    (order:∀ n i,List (Z n i)) (horder:∀ n i z,z∈order n i) (seed:∀n i,Z n i)
    (input:∀ n,Fin (C n)→List (GridCell (Fin (R n)) (Fin (N n)) (Z n)))
    (μ:∀ n,Fin (C n)→GridCell (Fin (R n)) (Fin (N n)) (Z n)→ℝ)
    (Q:ℕ→ℝ) (H:LowerCountingRange (d+2) (fun n=>(N n:ℝ)) (fun n=>(C n:ℝ)) (fun _=>1))
    (hN0:∀n,0<N n)
    (hR:LogScale (fun n=>(N n:ℝ)) (fun n=>(R n:ℝ)) 1)
    (hQ:LogScale (fun n=>(N n:ℝ)) Q 0)
    (hRN:∀ᶠ n in atTop,(R n:ℝ)≤N n)
    (hZ:∀ᶠ n in atTop,∀i,1/(Fintype.card (Z n i):ℝ)≤Q n/(N n:ℝ))
    (hμ:∀n c,RequestMass (input n c).toFinset (μ n c))
    (hcoll:∀ᶠ n in atTop,∀c i,collisionProbability (fun j=>gridDelete j)
      (input n c).toFinset (μ n c) i≤1/((R n:ℝ)*Fintype.card (GridTuple (Z n)))) :
    ∀ δ:ℝ,0<δ→∀ᶠ n in atTop,∃ B:GridBox (R n) (N n) (Z n),
      auxiliaryProgram (order n) (horder n) (seed n) (input n) (hN0 n)=some B ∧
      (∀ a,boxCovers (fun c=>(input n c).toFinset) B a) ∧
      (gridBoxCost (fun _=>1) 1 B:ℝ)≤(1+δ)*sparseValue (d+2) (N n) (C n) ∧
      ((∑ i,((B.middle i).card:ℝ))+B.last.card)≤δ*sparseValue (d+2) (N n) (C n) := by
  let W:ℕ→ℝ:=fun n=>(auxiliaryWeight (d+2) (N n) (C n):ℝ)
  let P : Parameters d :=
    ⟨fun n=>N n,fun n=>C n,fun _=>0,W,fun _=>0,fun _=>W,fun _=>0⟩
  let cost:ℕ→ℚ:=fun n=>auxiliaryWeight (d+2) (N n) (C n)
  let J0:ℕ→ℝ:=fun n=>lowerJ (d+2) (N n) (C n) 1
  have hJ0:Tendsto J0 atTop atTop:=H.J_atTop
  have hw:∀ n,1≤W n:=by
    intro n
    unfold W auxiliaryWeight
    exact_mod_cast le_max_left 1 (Nat.log 2 (N n*(Nat.log 2 (N n))^(d+2)/(C n)^(d+2)))
  obtain ⟨hWR,hprice,_⟩:=auxiliaryWeight_range (h:=d+2) (by omega) N C H
  obtain ⟨hW,_,hsmall⟩:=auxiliaryWeight_limits (h:=d+2) (by omega) N C H
  have hPi(n:ℕ):P.Pi n=W n^(d+1):=by simp [P,Parameters.Pi]
  have hJ(n:ℕ):P.J n=lowerJ (d+2) (N n) (C n) (W n^(d+1)):=by simp [Parameters.J,hPi,P]
  have hJtop:Tendsto P.J atTop atTop:=by
    apply hWR.J_atTop.congr
    intro n
    exact (hJ n).symm
  have hJsmall:Tendsto (fun n=>P.J n/P.L n) atTop (𝓝 0):=by
    apply hWR.J_small.congr
    intro n
    change lowerJ (d+2) (N n) (C n) (W n^(d+1))/log (N n:ℝ)=P.J n/P.L n
    rw [hJ]
    rfl
  have hWscale:LogScale P.N W 0:=by
    refine ⟨Eventually.of_forall fun n=>zero_lt_one.trans_le (hw n),?_⟩
    have ht:=hsmall.mul H.J_small
    simp only [zero_mul] at ht
    apply ht.congr'
    filter_upwards [hJ0.eventually_gt_atTop 0] with n hn
    change log (W n)/J0 n*(J0 n/log (N n:ℝ))=_
    field_simp [hn.ne']
    rfl
  let Amax:=sourceAmax (d:=d) (fun _=>1)
  have hFixed:P.FixedRange Amax:=P.fixedRange_of_source (fun _=>1)
    H.N_atTop H.m_pos
    (fun i=>Eventually.of_forall fun n=>⟨hw n,le_rfl⟩)
    (fun i=>hWscale) (Eventually.of_forall fun n=>⟨Fin.last d,rfl⟩)
    hJtop hJsmall (Eventually.of_forall fun _=>le_rfl) (by simp)
  have hOut:=sourceProgram_weighted_upper P Amax Q (fun _=>1) hFixed R N C Z order horder seed input μ
    (fun n _=>cost n) cost (fun _ _=>by simp [P,W,cost]) (fun _=>by simp [P,W,cost])
    (fun _=>rfl) hN0 (fun _=>rfl) hR hQ hRN hZ
    (Eventually.of_forall fun _=>⟨le_rfl,le_rfl⟩) hμ hcoll
  let V:ℕ→ℝ:=fun n=>sparseValue (d+2) (N n) (C n)
  let weightedV:ℕ→ℝ:=fun n=>((d+2:ℕ):ℝ)/(d+1:ℕ)*(C n:ℝ)*P.J n/P.L n
  have hVtop:Tendsto V atTop atTop:=sparseValue_atTop (by omega) _ _ H
  have hvRatio:Tendsto (fun n=>weightedV n/V n) atTop (𝓝 1) := by
    apply hprice.congr'
    filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos,hJ0.eventually_gt_atTop 0] with n hn hm hj
    have hJ0eq:J0 n=((d+2:ℕ):ℝ)*sparseU (d+2) (N n) (C n):=
      lowerJ_eq_h_sparseU (by omega) hn hm
    have hh:0<((d+2:ℕ):ℝ):=by positivity
    have hu:0<sparseU (d+2) (N n) (C n):=by
      rw [hJ0eq] at hj
      exact pos_of_mul_pos_right hj hh.le
    unfold weightedV V sparseValue
    rw [hJ]
    change lowerJ (d+2) (N n) (C n) (W n^(d+1))/J0 n=_
    rw [hJ0eq]
    dsimp [Parameters.L,P]
    field_simp [hm.ne',hu.ne',(Real.log_pos hn).ne']
  intro δ hδ
  let η:=min (δ/4) (1/4)
  have hη:0<η:=lt_min (by positivity) (by norm_num)
  filter_upwards [hOut η hη,hvRatio.eventually (gt_mem_nhds (show (1:ℝ)<1+η by linarith)),
    hVtop.eventually_gt_atTop 0,hW.eventually_ge_atTop ((1+δ)/δ),
    sizes_only_cutoff_eventually_absent (h:=d+2) (by omega) N C H] with n hB hr hv hWn hsize
  obtain ⟨B,hprog,hcov,hc⟩:=hB
  have hscale:weightedV n≤(1+η)*V n:=(div_lt_iff₀ hv).mp hr |>.le
  have hcostBound:(1+η)^2≤1+δ:=by
    have hη1:η≤1/4:=min_le_right _ _
    have hηδ:η≤δ/4:=min_le_left _ _
    nlinarith [mul_nonneg hη.le (show 0≤1/4-η by linarith)]
  have hc' : (gridBoxCost (fun _=>cost n) (cost n) B:ℝ)≤(1+η)*weightedV n:=by
    convert hc using 1
    unfold weightedV P
    ring
  have hcost:(gridBoxCost (fun _=>cost n) (cost n) B:ℝ)≤(1+δ)*V n := by
    calc
      _ ≤ (1+η)*weightedV n:=hc'
      _ ≤ (1+η)*((1+η)*V n):=mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (1+η)^2*V n:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right hcostBound hv.le
  let other:ℝ:=(∑ i,((B.middle i).card:ℝ))+B.last.card
  have hother:0≤other:=by unfold other; positivity
  have hsplit:(gridBoxCost (fun _=>cost n) (cost n) B:ℝ)=B.rows.card+W n*other:=by
    unfold gridBoxCost cost W other
    push_cast
    rw [mul_add,Finset.mul_sum]
    ring
  rw [hsplit] at hcost
  have hsmall' : other≤δ*V n := by
    have hWδ:1+δ≤δ*W n:=by simpa [mul_comm] using (div_le_iff₀ hδ).mp hWn
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (hw n))
    have hrow:0≤(B.rows.card:ℝ):=Nat.cast_nonneg _
    have hprod:=mul_le_mul_of_nonneg_right hWδ hv.le
    calc
      W n*other≤(1+δ)*V n:=by linarith
      _ ≤ (δ*W n)*V n:=hprod
      _ = _:=by ring
  have hunit:(gridBoxCost (fun _=>1) 1 B:ℝ)=B.rows.card+other:=by
    unfold gridBoxCost other
    push_cast
    simp
    ring
  refine ⟨B,?_,hcov,?_,hsmall'⟩
  · unfold auxiliaryProgram
    rw [ite_eq_right (not_lt.mpr hsize)]
    exact hprog
  · rw [hunit]
    have hle:=mul_le_mul_of_nonneg_right (hw n) hother
    nlinarith

end SharpSparseBases.Algorithm

