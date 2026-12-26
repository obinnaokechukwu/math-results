module
public import SharpSparseBases.AlgorithmSourceDetGrid
public import SharpSparseBases.AlgorithmSourcePrice
public import SharpSparseBases.AlgorithmSourcePivot
public import SharpSparseBases.AlgorithmSampleMembership
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
open WeightedAsymptotic WeightedAsymptotic.Parameters
variable {d R N C:ℕ} {Z:Fin d→Type}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

set_option maxHeartbeats 1000000 in
theorem deterministic_grid_step (P:Parameters d) (Q:ℕ→ℝ) (ε η:ℝ) (n:ℕ)
    (hε:0<ε) (hε1:ε<1) (hη:0<η)
    (he:P.GridEnvelope Q n) (hp:P.PivotEnvelope ε η n)
    (R0:ℕ→ℝ) (heO:P.OrdinaryEnvelope R0 ε n)
    (hR0:0<R0 n) (hR0bound:R0 n≤(R:ℝ)/(P.g n*P.loss n))
    (order:∀i,List (Z i)) (horder:∀i z,z∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (hL:PartialGridLatin (fun c:↥remaining=>E c.val))
    (hL':PartialGridLatin (restrictRemaining E remaining))
    (hR:0<R) (hRN:(R:ℝ)≤P.N n)
    (hr:(remaining.card:ℝ)=P.r n) (hr0:0<remaining.card)
    (hZ:∀i,1/(Fintype.card (Z i):ℝ)≤Q n/P.N n)
    (hFsize:8*(R:ℝ)*Fintype.card (GridTuple Z)*P.r n/(P.g n*P.loss n)≤
      (dyadicClass (restrictRemaining E remaining) (P.v n)).card)
    (globalN A:ℕ) (hglobal:(globalN:ℝ)=P.N n) (hA:(A:ℝ)=P.A n) (hglobal0:0<globalN)
    (hN:0<N) (hNval:(N:ℝ)=P.N n) (hP:0<P.loss n) (hM:0≤P.Wmax n)
    (costMid:Fin d→ℚ) (costLast:ℚ)
    (hm0:∀i,0≤costMid i) (hl0:0≤costLast)
    (hm:∀i,(costMid i:ℝ)=P.W i.castSucc n) (hl:(costLast:ℝ)=P.W (Fin.last d) n)
    (hW:∀i,0<P.W i n ∧ P.W i n≤P.Wmax n)
    (hSpos:0<P.exceptional ε n)
    (hLp:0<P.L n) (hJ:0<P.J n) (hstep:P.J n≤P.stepLog n)
    (hrowprice:1/((1-ε)*P.g n*(P.k ε n:ℝ))≤
      (1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n)
    (hlistprice:((d+1:ℕ):ℝ)*P.r n/(P.L n*(P.loss n)^4)≤
      η*P.J n/P.L n*(ε^2*P.r n/(128*(P.loss n)^2)))
    (hparam:(∀i,1≤P.b i n ∧ (P.b i n:ℝ)≤P.r n) ∧ 2/ε≤P.g n*(P.k ε n:ℝ)) :
    let budget := ((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n
    ∃ trial:Trial (Fin C) (GridBox R N Z),
      (trial∈allSampleTrials order horder seed E globalN A remaining hN costMid costLast ∨
       trial∈allPivotTrials order E remaining costMid costLast) ∧
      trial.marks.Nonempty ∧ (trial.cost:ℝ)≤(trial.marks.card:ℝ)*budget := by
  classical
  let budget := ((1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+η)*P.stepLog n/P.L n
  let b:Fin d→ℕ:=fun i=>P.b i.castSucc n
  let F:=dyadicClass (restrictRemaining E remaining) (P.v n)
  let mult:ℕ:=2^P.v n
  let T:=remaining.card*∏i,b i
  let T0:=T/(mult*(32*A*(P.v n+1)^2))
  let a:=8*(d+2)
  let B:ℚ:=((T/(2*ceilRoot (4*(d+2)) globalN):ℕ):ℚ)^a
  let g:=gridChoose (fun s=>order s.1) (slotsOrder b) F fullGridSupport
    (fullGridSeed (fun i _=>seed i)) a B ((R:ℚ)*T)
  let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
  let G:=trimGrid S (siteOrder b N) T0
  let rows:=goodRows S T0
  have hg:=ordered_grid_source P Q n he order horder seed E remaining hL hR hRN hr hZ hFsize
    globalN A hglobal0 hglobal hA
  change T0=P.T0 n ∧ _≤(rows.card:ℝ) ∧
    (∀x∈rows,(GridRowColumns G x).card=P.T0 n) ∧
    (∀x∉rows,GridRowColumns G x=∅) ∧
    (∀x x',x≠x'→(GridRowColumns G x∩GridRowColumns G x').card≤
      d*P.pivotU n+∑k:GridIndex b,(gridCommonTupleColumns G x x' k).card) at hg
  obtain ⟨hT0,hsize,hrows,hout,hcommon⟩:=hg
  have hgpos:0<P.g n:=by unfold Parameters.g;positivity
  have hrp:0<P.r n:=by rw [←hr];positivity
  have hF:F.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0<(F.card:ℝ) from (by positivity:
    0<8*(R:ℝ)*Fintype.card (GridTuple Z)*P.r n/(P.g n*P.loss n)).trans_le hFsize))
  have hv:P.v n≤remaining.card:=by have hh:=List.mem_range.mp (class_trial_index E remaining hF);omega
  have hFclass:F⊆dyadicClass (fun c:↥remaining=>E c.val) (P.v n):=by unfold F;rw [restrictClass_exact]
  have hrowsp:0<rows.card:=by exact_mod_cast hR0.trans_le (hR0bound.trans hsize)
  have hT0p:0<T0:=hT0.symm ▸ heO.2.2.1
  by_cases hex:∃x∈rows,P.exceptional ε n≤(P.exceptionalNeighbors ε n G rows x).card
  · obtain ⟨x,hx,hx'⟩:=hex
    obtain ⟨J,hJsub,hJcard⟩:=Finset.exists_subset_card_eq hx'
    have hne:∀ y∈J,y≠x:=fun y hy=>(Finset.mem_filter.mp (hJsub hy)).2.1.symm
    have hinter:∀y∈J,P.pivotThreshold ε n≤((GridRowColumns G x∩GridRowColumns G y).card:ℝ):=
      fun y hy=>(Finset.mem_filter.mp (hJsub hy)).2.2.le
    obtain ⟨trial,ht,hpos,hcost⟩:=pivot_trials_source P ε η n hp order horder E remaining hL' hv G x J hJcard
      (hJcard.symm ▸ hSpos) hne hr hr0 hM hinter (fun y hy=>hcommon x y (hne y hy).symm)
      costMid costLast hm0 hl0 (fun i=>by rw [hm];exact (hW i.castSucc).2) (by rw [hl];exact (hW _).2)
    refine ⟨trial,Or.inr ht,hpos,hcost.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←mul_div_assoc η]
    apply div_le_div_of_nonneg_right _ hLp.le
    have h0:0≤(1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ):=by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hstep hη.le,mul_nonneg h0 (hJ.le.trans hstep)]
  · push Not at hex
    let Bad (x:↥rows):Finset ↥rows:=Finset.univ.filter (fun y=>y.val=x.val ∨ y.val∈P.exceptionalNeighbors ε n G rows x.val)
    have hbad (x:↥rows):(Bad x).card≤P.exceptional ε n+1:=by
      have hsub : (Bad x).image Subtype.val⊆insert x.val (P.exceptionalNeighbors ε n G rows x.val) := by
        intro y hy
        obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
        exact Finset.mem_insert.mpr (Finset.mem_filter.mp ha).2
      have hh:=Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
      exact hh.trans ((Finset.card_insert_le _ _).trans (by have :=hex x.val x.property;omega))
    have hinter (x y:↥rows) (hy:y∉Bad x):
      ((GridRowColumns G x.val∩GridRowColumns G y.val).card:ℝ)≤P.T0 n*P.delta ε n:=by
      by_contra! hh
      apply hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      by_cases heq:y.val=x.val
      · exact Or.inl heq
      · exact Or.inr (Finset.mem_filter.mpr ⟨y.property,Ne.symm heq,hh⟩)
    have hmult:(mult:ℝ)=P.g n:=by unfold mult Parameters.g;push_cast;rfl
    let k:=P.k ε n
    let l:=P.b (Fin.last d) n
    let t:=⌈(1-ε)*(mult*k:ℕ)⌉₊
    have htbound:2/ε≤((mult*k:ℕ):ℝ):=by rw [Nat.cast_mul,hmult];exact hparam.2
    obtain ⟨ht,htupper,hε0',hε1'⟩:=threshold_integer ε hε hε1 (mult*k) htbound
    change 1≤t at ht
    change t≤2*(mult*k) at htupper
    change ε/2≤1-(t:ℝ)/((mult*k:ℕ):ℝ) at hε0'
    change 1-(t:ℝ)/((mult*k:ℕ):ℝ)≤ε at hε1'
    rw [Nat.cast_mul] at hε0' hε1'
    have htu:t≤2*2^P.v n*k:=by simpa [mult,mul_assoc] using htupper
    obtain ⟨trial,htrial,hpos,hcov,hrow,hcost⟩:=checkedCandidate_source_ordinary P ε n hε heO hR0 hP hN hNval
      E remaining hr hr0 hL hFclass G rows (hR0bound.trans hsize) hrows hout Bad hbad hinter
      t hε0' hε1' (by omega) costMid costLast hm0 hl0
    have hlbr:l≤remaining.card:=by exact_mod_cast ((hparam.1 (Fin.last d)).2.trans_eq hr.symm)
    have hkbr:k≤min l remaining.card:=by exact le_min heO.2.1 (heO.2.1.trans hlbr)
    have hbbr:∀i,1≤b i ∧ b i≤remaining.card:=fun i=>⟨(hparam.1 i.castSucc).1,by exact_mod_cast ((hparam.1 i.castSucc).2.trans_eq hr.symm)⟩
    have hmem:=sampledLengthsTrial_mem order horder seed E globalN A (P.v n) remaining b hN costMid costLast l k t
      ⟨(hparam.1 (Fin.last d)).1,hlbr⟩ ⟨heO.1,hkbr⟩ ⟨ht,htu⟩ trial
      ⟨hF,hT0p,Finset.card_pos.mp hrowsp,htrial⟩
    have hmem':=allSampleTrials_mem order horder seed E globalN A (P.v n) remaining b hN costMid costLast hv hbbr trial hmem
    have hprice:=source_trial_price P ε η n hε1 hη (by have :=heO.1;omega) hrp hP hLp hJ hstep
      (fun i=>(hW i).1) hrowprice hlistprice trial hcov hrow (by simpa only [hm,hl] using hcost)
    exact ⟨trial,Or.inl hmem',hpos,hprice⟩

end SharpSparseBases.Algorithm
