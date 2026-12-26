module
public import SharpSparseBases.AlgorithmSourceClass
public import SharpSparseBases.AlgorithmSourceDispatch
public import SharpSparseBases.AlgorithmTrialUniform
public import SharpSparseBases.WeightedLeading
import Mathlib.Tactic

/-! Actual deterministic source program achieves the same asymptotic weighted
upper bound as the existence proof. All scalar parameters below are proof
witnesses; the executed program enumerates integer trials independently. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Filter Topology
open scoped BigOperators
open WeightedAsymptotic WeightedAsymptotic.Parameters

set_option maxHeartbeats 1600000 in
theorem sourceProgram_weighted_upper {d:ℕ} (P:Parameters d)
    (Amax Q Δ:ℕ→ℝ) (H:P.FixedRange Amax)
    (R N C:ℕ→ℕ) (Z:ℕ→Fin d→Type)
    [∀ n i,Fintype (Z n i)] [∀ n i,DecidableEq (Z n i)] [∀ n i,Nonempty (Z n i)]
    (order:∀ n i,List (Z n i)) (horder:∀ n i z,z∈order n i) (seed:∀n i,Z n i)
    (input:∀ n,Fin (C n)→List (GridCell (Fin (R n)) (Fin (N n)) (Z n)))
    (μ:∀ n,Fin (C n)→GridCell (Fin (R n)) (Fin (N n)) (Z n)→ℝ)
    (costMid:ℕ→Fin d→ℚ) (costLast:ℕ→ℚ)
    (hmW:∀ n i,(costMid n i:ℝ)=P.W i.castSucc n)
    (hlW:∀ n,(costLast n:ℝ)=P.W (Fin.last d) n)
    (hN:∀n,(N n:ℝ)=P.N n) (hN0:∀n,0<N n) (hm:∀n,(C n:ℝ)=P.m n)
    (hR:LogScale P.N (fun n=>(R n:ℝ)) 1) (hQ:LogScale P.N Q 0)
    (hRN:∀ᶠ n in atTop,(R n:ℝ)≤P.N n)
    (hZ:∀ᶠ n in atTop,∀i,1/(Fintype.card (Z n i):ℝ)≤Q n/P.N n)
    (hΔ:∀ᶠ n in atTop,1≤Δ n ∧ (⌈((d+2:ℕ):ℝ)^2*Δ n⌉₊:ℝ)≤Amax n)
    (hμ:∀n c,RequestMass (input n c).toFinset (μ n c))
    (hcoll:∀ᶠ n in atTop,∀c i,collisionProbability (fun j=>gridDelete j)
      (input n c).toFinset (μ n c) i≤Δ n/((R n:ℝ)*Fintype.card (GridTuple (Z n))))
    (ζ:ℝ) (hζ:0<ζ) :
    ∀ᶠ n in atTop,∃ B:GridBox (R n) (N n) (Z n),
      sourceProgram (order n) (horder n) (seed n) (input n) (N n) (hN0 n) (costMid n) (costLast n)=some B ∧
      (∀ a,boxCovers (fun c=>(input n c).toFinset) B a) ∧
      (gridBoxCost (costMid n) (costLast n) B:ℝ)≤(1+ζ)*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.m n*P.J n/P.L n := by
  classical
  obtain ⟨ε,hε,hε',hc⟩:=stepCoeff_choose d hζ
  let c:=stepCoeff d ε ε
  have hc0:0≤c := by unfold c stepCoeff;positivity
  have hsingle : ∀ᶠ n in atTop,1≤ε*P.J n*P.L n := by
    have ht:=(H.J_top.const_mul_atTop hε).eventually_ge_atTop 1
    filter_upwards [ht,(Real.tendsto_log_atTop.comp H.N_top).eventually_ge_atTop 1] with n hj hl
    exact one_le_mul_of_one_le_of_one_le hj hl
  filter_upwards [trial_envelopes_uniform P Amax (fun n=>(R n:ℝ)) Q H hR hQ hε hε' hε,
    P.total_charge_leading Amax H hζ hε hε' hc,
    H.N_top.eventually_gt_atTop 1,H.m_pos,hR.1,hRN,hZ,hΔ,hcoll,Filter.eventually_all.mpr H.W_range,
    H.max_ge_one,H.J_top.eventually_gt_atTop 0,hsingle] with n hen htotal hn hmp hRp hRN hZ hΔ hcoll hW hM hJ hsingle
  have hLp:0<P.L n:=Real.log_pos hn
  have hR0:0<R n:=by exact_mod_cast hRp
  have hC0:0<C n:=by exact_mod_cast (show 0<(C n:ℝ) by rw [hm]; exact hmp)
  have hE : ∀ a,(input n a).toFinset.Nonempty := by
    intro a
    have hh:=(hμ n a).2
    by_contra! he
    rw [he,Finset.sum_empty] at hh
    norm_num at hh
  let E:=orderedThin (input n)
  let V:=sourceVolume (R:=R n) (Z:=Z n)
  let A:=actualA V E
  have hVe : (V:ℝ)=(R n:ℝ)*Fintype.card (GridTuple (Z n)) := by
    unfold V sourceVolume
    rw [Fintype.card_pi]
    push_cast
    rfl
  have hV:0<V := by
    exact_mod_cast (show 0<(V:ℝ) by rw [hVe]; positivity)
  have hD : 1≤((d+2:ℕ):ℝ)^2*Δ n := by
    have hh : 1≤((d+2:ℕ):ℝ)^2 := by push_cast; nlinarith [show 0≤(d:ℝ) by positivity]
    exact one_le_mul_of_one_le_of_one_le hh hΔ.1
  have hcard:∀ a,(V:ℝ)/(((d+2:ℕ):ℝ)^2*Δ n)≤(E a).card := by
    rw [hVe]
    exact orderedThin_card (input n) (μ n) _ _ (by positivity) hΔ.1 (hμ n) hcoll
  obtain ⟨_,hA,hAmax,hmin⟩:=actualA_legal V E hC0 hV _ hD hcard
  have hAlim : (A:ℝ)≤Amax n := (by exact_mod_cast hAmax : (A:ℝ)≤(⌈((d+2:ℕ):ℝ)^2*Δ n⌉₊:ℝ)).trans hΔ.2
  have hLatin:PartialGridLatin E:=orderedThin_partialLatin (input n)
  have hcm0 : ∀i,0≤costMid n i := fun i=>by exact_mod_cast (show 0<(costMid n i:ℝ) by rw [hmW];linarith [(hW i.castSucc).1]).le
  have hcl0 : 0≤costLast n := by exact_mod_cast (show 0<(costLast n:ℝ) by rw [hlW];linarith [(hW (Fin.last d)).1]).le
  have hcm : ∀i,(costMid n i:ℝ)≤P.Wmax n := fun i=>by rw [hmW];exact (hW _).2
  have hcl : (costLast n:ℝ)≤P.Wmax n := by rw [hlW];exact (hW _).2
  let cutoff := ⌊P.m n/(P.Wmax n*(P.L n)^2)⌋₊
  let costF := charge (C n) (d+2) c (P.J n) (P.L n)
  have hgood : ∀ r:Finset (Fin (C n)),cutoff<r.card→
      ∃ t∈sourceGenerator (order n) (horder n) (seed n) (input n) (N n) (hN0 n) (costMid n) (costLast n) r,
        0<(newlyServed r t).card ∧ (ratio r t:ℝ)≤costF r.card := by
    intro r hcut
    have hr0:0<r.card:=by omega
    have hrr:P.m n/(P.Wmax n*(P.L n)^2)<(r.card:ℝ) := by
      have h1:=Nat.lt_floor_add_one (P.m n/(P.Wmax n*(P.L n)^2))
      exact h1.trans_le (by exact_mod_cast (show cutoff+1≤r.card by omega))
    have hrm:r.card≤C n:=by simpa using Finset.card_le_univ r
    have hcosteq : costF r.card=c*(P.J n+(d+2:ℕ)*Real.log (P.m n/r.card))/P.L n := by
      unfold costF
      rw [charge_eq hr0 hrm,hm]
    have hsprice : 1/(P.L n)^2≤costF r.card := by
      rw [hcosteq]
      have hh:0≤Real.log (P.m n/r.card) := Real.log_nonneg ((le_div_iff₀ (by exact_mod_cast hr0)).mpr (by rw [←hm,one_mul];exact_mod_cast hrm))
      have hstep:P.J n≤P.J n+(d+2:ℕ)*Real.log (P.m n/r.card):=le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
      have hεc:ε≤c:=by unfold c stepCoeff;exact le_add_of_nonneg_left (by positivity)
      have hh' : 1/(P.L n)^2≤ε*P.J n/P.L n := by
        apply (div_le_iff₀ (by positivity : 0<(P.L n)^2)).mpr
        field_simp [hLp.ne']
        nlinarith only [hsingle]
      exact hh'.trans (div_le_div_of_nonneg_right (mul_le_mul hεc hstep hJ.le hc0) hLp.le)
    by_cases hlarge:∃ p:GridCell (Fin (R n)) (Fin (N n)) (Z n),
      ((d+2:ℕ):ℝ)*P.Wmax n*(P.L n)^2<(Marks (restrictRemaining E r) p).card
    · obtain ⟨p,hp⟩:=hlarge
      obtain ⟨t,ht,hp,hc⟩:=sourceLargeCell (order n) (horder n) (seed n) E (N n) A (hN0 n) (costMid n) (costLast n)
        hcm0 hcl0 r p (P.Wmax n) (P.L n) hM hLp hcm hcl hp
      exact ⟨t,ht,hp,hc.trans hsprice⟩
    · push Not at hlarge
      obtain ⟨v,hclass⟩:=sourceCurrentClass E r hr0 V A (by positivity) (by exact_mod_cast (show 0<A by omega)) hmin
      have hne:(dyadicClass (restrictRemaining E r) v).Nonempty := by
        apply Finset.card_pos.mp
        have hp:0<8*(V:ℝ)*r.card/((2:ℝ)^v*(32*(A:ℝ)*((v:ℝ)+1)^2)) := by positivity
        exact_mod_cast hp.trans_le hclass
      obtain ⟨p,hp⟩:=hne
      have hgn:(2:ℝ)^v≤(d+2:ℕ)*P.Wmax n*(P.L n)^2 := 
        (show (2:ℝ)^v≤(Marks (restrictRemaining E r) p).card by exact_mod_cast (dyadicClass_card_bounds _ _ hp).1).trans (hlarge p)
      let s:Current:=⟨r.card,A,v⟩
      have hstate:P.allowed Amax n s:=⟨hrr,by change (r.card:ℝ)≤P.m n;rw [←hm];exact_mod_cast hrm,
        by change (1:ℝ)≤A;exact_mod_cast hA,hAlim,hgn⟩
      let P':=P.withCurrent (fun _=>s)
      obtain ⟨⟨hg,hp,ho,hRpos,hSpos,hP,hL,hJ',hst,hrow,_⟩,hlist,hparam⟩:=hen s hstate
      have hsize':8*(R n:ℝ)*Fintype.card (GridTuple (Z n))*P'.r n/(P'.g n*P'.loss n)≤
          (dyadicClass (restrictRemaining E r) (P'.v n)).card := by
        rw [hVe] at hclass
        simpa [P',s,withCurrent,Parameters.g,loss,mul_assoc] using hclass
      have hrbound : P'.rowLower (fun n=>(R n:ℝ)) n≤(R n:ℝ)/(P'.g n*P'.loss n) := le_rfl
      obtain ⟨trial,htrial,hpos,hcost⟩:=deterministic_grid_step P' Q ε ε n hε (by linarith) hε hg hp
        (P'.rowLower (fun n=>(R n:ℝ))) ho hRpos hrbound (order n) (horder n) (seed n) E r
        (residual_partialLatin E r hLatin) (restrictRemaining_partialLatin E r hLatin) hR0 hRN rfl hr0 hZ hsize'
        (N n) A (hN n) rfl (hN0 n) (hN0 n) (hN n) hP (show 0≤P'.Wmax n from zero_le_one.trans hM)
        (costMid n) (costLast n) hcm0 hcl0 (hmW n) (hlW n)
        (fun i=>⟨zero_lt_one.trans_le (hW i).1,(hW i).2⟩) hSpos hL hJ' hst hrow hlist hparam
      have hsound : trial.cost=gridBoxCost (costMid n) (costLast n) trial.box ∧ trial.marks⊆r ∧ ∀a∈trial.marks,boxCovers E trial.box a := by
        rcases htrial with hs|hs
        · exact allSampleTrials_sound (order n) (horder n) (seed n) E (N n) A r (hN0 n) (costMid n) (costLast n) trial hs
        · exact pivotTrials_sound (order n) E r (costMid n) (costLast n) trial hs
      have he : newlyServed r trial=trial.marks := Finset.inter_eq_right.mpr hsound.2.1
      have hpos' : 0<(newlyServed r trial).card := by rw [he];exact Finset.card_pos.mpr hpos
      have htc : 0≤trial.cost := by rw [hsound.1];exact sourceTrial_cost_nonneg (costMid n) (costLast n) hcm0 hcl0 _
      obtain ⟨t,ht,htp,htr⟩:=allSourceTrials_includes_ratio (order n) (horder n) (seed n) E (N n) A (hN0 n)
        (costMid n) (costLast n) r trial (htrial.imp id Or.inl) hsound.1 htc hsound.2.2 hpos'
      refine ⟨t,ht,htp,(Rat.cast_mono (K:=ℝ) htr).trans ?_⟩
      unfold ratio; push_cast
      rw [he]
      apply (div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hpos)).mpr
      simpa [hcosteq,c,stepCoeff,stepLog,P',s,withCurrent,L,J,Pi,mul_comm] using hcost
  obtain ⟨B,hB,hcov,hcost⟩:=sourceProgram_charge_bound (order n) (horder n) (seed n) (input n) hE (N n) (hN0 n)
    (costMid n) (costLast n) hcm0 hcl0 hC0 cutoff c (P.J n) (P.L n) (P.Wmax n) hc0 hJ.le hLp hM hcm hcl hgood
  refine ⟨B,hB,hcov,hcost.trans ?_⟩
  have htail := cutoff_cost (m:=C n) (show 0<P.Wmax n by linarith) hLp (d+2)
  rw [hm n] at htail
  rw [show (C n:ℝ)=P.m n from hm n]
  exact (add_le_add (le_refl _) htail).trans (by linarith only [htotal])

end SharpSparseBases.Algorithm
