module
public import SharpSparseBases.AlgorithmTwoDirectAsymptoticLocal
public import SharpSparseBases.AlgorithmTwoDirectCharge
public import SharpSparseBases.WeightedUniformity
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open Filter Topology Real
open WeightedAsymptotic

noncomputable def directParams (N m r:ℕ→ℕ):UnweightedAsymptotic.Parameters 0 :=
  ⟨N,m,r,N,fun _=>1⟩

theorem directParams_range (N m r:ℕ→ℕ)
    (hN:Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hm:∀ᶠ n in atTop,0<m n)
    (hu:Tendsto (fun n=>primeSparseU 2 (N n) (m n)) atTop atTop)
    (hus:Tendsto (fun n=>primeSparseU 2 (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0))
    (hr:∀ᶠ n in atTop,(m n:ℝ)/(log (N n:ℝ))^2<(r n:ℝ) ∧ r n≤m n):
    (directParams N m r).InRange := by
  refine ⟨hN,hm,hu,hus,hr,LogScale.self hN,?_,?_⟩
  · exact LogScale.const hN (by norm_num : (0:ℝ)<1)
  · exact Filter.Eventually.of_forall (fun _=>le_rfl)

theorem direct_u_relation (N m r:ℕ) (hN:1<N) (hm:0<m) (hr:0<r):
    primeSparseU 2 N r=primeSparseU 2 N m+log ((m:ℝ)/r):=by
  have hN':(1:ℝ)<N:=by exact_mod_cast hN
  have hp:0<rootScale 2 N*log (N:ℝ):=mul_pos (by unfold rootScale;positivity) (log_pos hN')
  unfold primeSparseU
  rw [←log_mul (by positivity : rootScale 2 N*log (N:ℝ)/(m:ℝ)≠0) (by positivity : (m:ℝ)/r≠0)]
  congr 1
  field_simp

theorem direct_uniform_local (N m:ℕ→ℕ)
    (hN:Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hm:∀ᶠ n in atTop,0<m n)
    (hu:Tendsto (fun n=>primeSparseU 2 (N n) (m n)) atTop atTop)
    (hus:Tendsto (fun n=>primeSparseU 2 (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0))
    (δ:ℚ) (hδ:0<δ) (hδ':δ<1):
    ∀ᶠ n in atTop,∀ r:ℕ,(m n:ℝ)/(log (N n:ℝ))^2<(r:ℝ) → r≤m n →
      ∀ (T:TwoTable (N n) r (N n)) (x:Fin (N n)),
        ∃ t∈directTrials T x,0<t.marks.card ∧
          (t.cost:ℝ)≤(t.marks.card:ℝ)*
            ((1/(1-(δ:ℝ))^2+(δ:ℝ))*4*primeSparseU 2 (N n) r/log (N n:ℝ)) := by
  have hδr:0<(δ:ℝ):=by exact_mod_cast hδ
  have hδr':(δ:ℝ)<1:=by exact_mod_cast hδ'
  let allowed (n r:ℕ):Prop := (m n:ℝ)/(log (N n:ℝ))^2<(r:ℝ) ∧ r≤m n
  let good (n r:ℕ):Prop :=
    ∀ (T:TwoTable (N n) r (N n)) (x:Fin (N n)),
        ∃ t∈directTrials T x,0<t.marks.card ∧
          (t.cost:ℝ)≤(t.marks.card:ℝ)*
            ((1/(1-(δ:ℝ))^2+(δ:ℝ))*4*primeSparseU 2 (N n) r/log (N n:ℝ))
  have hdefault:∀ᶠ n in atTop,∃r,allowed n r:=by
    filter_upwards [hm,(Real.tendsto_log_atTop.comp hN).eventually_gt_atTop 1] with n hp hL
    change 1<log (N n:ℝ) at hL
    refine ⟨m n,?_,le_rfl⟩
    apply (div_lt_iff₀ (by positivity : 0<(log (N n:ℝ))^2)).mpr
    have hpow:1<(log (N n:ℝ))^2:=by nlinarith
    have hmp:0<(m n:ℝ):=by exact_mod_cast hp
    nlinarith [mul_lt_mul_of_pos_left hpow hmp]
  have hh:∀ f:ℕ→ℕ,(∀ᶠ n in atTop,allowed n (f n))→∀ᶠ n in atTop,good n (f n):=by
    intro f hf
    let P:=directParams N m f
    have hP:P.InRange:=directParams_range N m f hN hm hu hus hf
    have hleg:=P.finite_parameters_legal hP hδr hδr'
    have hprice:=P.prices_legal hP hδr hδr' hδr (show (1:ℝ)≤1 by norm_num)
    have hk2:∀ᶠ n in atTop,2≤P.k (δ:ℝ) n:=by
      filter_upwards [(P.k_top hP hδr').eventually_ge_atTop 2] with n hk
      exact_mod_cast hk
    have hbR:∀ᶠ n in atTop,P.b n≤f n:=by
      filter_upwards [(Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with n hL
      change 1≤P.L n at hL
      have hh: (P.b n:ℝ)≤(f n:ℝ):=(Nat.floor_le (by unfold UnweightedAsymptotic.Parameters.rawB;positivity)).trans
        (div_le_self (Nat.cast_nonneg _) hL)
      exact_mod_cast hh
    filter_upwards [hleg,hprice,hk2,hbR,hN.eventually_gt_atTop 1] with n hleg hprice hk2 hbR hn
    intro T x
    obtain ⟨hk,hkb,hkr,hr,hQ,hH,hC,hC2,hs,hsS⟩:=hleg
    have hNp:0<N n:=by exact_mod_cast (show (0:ℝ)<N n by linarith)
    obtain ⟨t,ht,hpos,hcost⟩:=directLocalStep T hNp (P.k δ n) (P.b n) (P.exceptional δ n)
      (P.pivotRows δ n) hk2 hkb hbR (P.threshold δ n) hH δ hδ hδ' hC hC2 hs hsS
      (P.budget δ δ n) (by simpa [UnweightedAsymptotic.Parameters.pivotPrice,directParams,P] using hprice.1)
      (by simpa [UnweightedAsymptotic.Parameters.samplePrice,directParams,P] using hprice.2) x
    refine ⟨t,ht,hpos,?_⟩
    norm_num [UnweightedAsymptotic.Parameters.budget,UnweightedAsymptotic.Parameters.w,UnweightedAsymptotic.Parameters.L, directParams,P] at hcost
    simpa [mul_comm] using hcost
  exact (eventual_uniform_choice' allowed good hdefault hh).mono (fun n h r h1 h2=>h r ⟨h1,h2⟩)


theorem direct_two_bound_eps (N m:ℕ→ℕ) (T:∀n,TwoTable (N n) (m n) (N n))
    (x:∀n,Fin (N n))
    (hN:Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hm:∀ᶠ n in atTop,0<m n)
    (hu:Tendsto (fun n=>primeSparseU 2 (N n) (m n)) atTop atTop)
    (hus:Tendsto (fun n=>primeSparseU 2 (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0))
    (δ:ℚ) (hδ:0<δ) (hδ':δ<1):
    ∀ᶠ n in atTop,(twoCost (directTwoProgram (T n) (x n) Finset.univ):ℝ)≤
      1+4*(1/(1-(δ:ℝ))^2+(δ:ℝ))*(m n:ℝ)*(primeSparseU 2 (N n) (m n)+1)/log (N n:ℝ)+
      2*(m n:ℝ)/(log (N n:ℝ))^2 := by
  let c:ℝ:=1/(1-(δ:ℝ))^2+(δ:ℝ)
  have hd:0<(δ:ℝ):=by exact_mod_cast hδ
  have hc:0≤c:=by unfold c;positivity
  filter_upwards [direct_uniform_local N m hN hm hu hus δ hδ hδ',hm,
    hu.eventually_gt_atTop 0,hN.eventually_gt_atTop 1] with n hl hmp hU hNp
  let L:=log (N n:ℝ)
  let u:=primeSparseU 2 (N n) (m n)
  let cutoff:ℕ:=⌊(m n:ℝ)/L^2⌋₊
  have hL:0<L:=log_pos hNp
  have hgood:∀ S:Finset (Fin (m n)),cutoff<S.card→∃ t∈directResidualTrials (T n) (x n) S,
      0<(newlyServed S t).card ∧ (ratio S t:ℝ)≤charge (m n) 2 (2*c) (2*u) L S.card := by
    intro S hs
    have hr:0<S.card:=by omega
    have hrm:S.card≤m n:=Finset.card_le_univ S |>.trans_eq (Fintype.card_fin _)
    have hcut:(m n:ℝ)/L^2<(S.card:ℝ):=(Nat.lt_floor_add_one _).trans_le
      (by exact_mod_cast (show cutoff+1≤S.card by omega))
    obtain ⟨q,hq,hpos,hcost⟩:=hl S.card hcut hrm (relabelTwo (T n) S) (x n)
    let t:=mapResidualTrial S q
    have ht:t∈directResidualTrials (T n) (x n) S:=List.mem_map.mpr ⟨q,hq,rfl⟩
    have he:(newlyServed S t).card=q.marks.card:=residualTrial_count (T n) (x n) S q hq
    refine ⟨t,ht,by omega,?_⟩
    have hpos':(0:ℝ)<q.marks.card:=by exact_mod_cast hpos
    rw [charge_eq hr hrm]
    have hrel:=direct_u_relation (N n) (m n) S.card (by exact_mod_cast hNp) hmp hr
    have hrate:(t.cost:ℝ)/(newlyServed S t).card≤
        c*4*primeSparseU 2 (N n) S.card/L := by
      rw [he]
      apply (div_le_iff₀ hpos').mpr
      simpa [t,mapResidualTrial,c,L,mul_comm] using hcost
    have hrate':(ratio S t:ℝ)≤c*4*primeSparseU 2 (N n) S.card/L:=by
      simpa [ratio] using hrate
    refine hrate'.trans ?_
    rw [hrel]
    unfold u
    push_cast
    ring_nf
    exact le_rfl
  have h:=directProgram_charge_bound (T n) (x n) hmp cutoff (2*c) (2*u) L (by positivity) (by positivity) hL hgood
  have htail:(cutoff:ℝ)≤(m n:ℝ)/L^2:=Nat.floor_le (by positivity)
  calc
    _≤1+(2*c)*(m n:ℝ)*(2*u+2)/L+2*(cutoff:ℝ):=h
    _≤1+4*c*(m n:ℝ)*(u+1)/L+2*(m n:ℝ)/L^2:=by
      rw [show (2*c)*(m n:ℝ)*(2*u+2)/L=4*c*(m n:ℝ)*(u+1)/L by ring,
        show 2*(m n:ℝ)/L^2=2*((m n:ℝ)/L^2) by ring]
      linarith
    _=_:=rfl

theorem direct_two_program_asymptotic (N m:ℕ→ℕ) (T:∀n,TwoTable (N n) (m n) (N n))
    (x:∀n,Fin (N n))
    (hN:Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hm:∀ᶠ n in atTop,0<m n)
    (hu:Tendsto (fun n=>primeSparseU 2 (N n) (m n)) atTop atTop)
    (hus:Tendsto (fun n=>primeSparseU 2 (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0))
    (η:ℝ) (hη:0<η):
    ∀ᶠ n in atTop,
      Finset.univ⊆FiniteFifty.pairCover (T n) (directTwoProgram (T n) (x n) Finset.univ).rows
        (directTwoProgram (T n) (x n) Finset.univ).last ∧
      (twoCost (directTwoProgram (T n) (x n) Finset.univ):ℝ)≤(1+η)*sparseScale 2 (N n) (m n) := by
  obtain ⟨δ,hδ0,hδ1⟩:=exists_rat_btwn (show (0:ℝ)<min (1/4) (η/10) by positivity)
  have hδ:0<δ:=by exact_mod_cast hδ0
  have hδ':δ<1:=by exact_mod_cast (hδ1.trans_le ((min_le_left _ _).trans (by norm_num : (1/4:ℝ)≤1)))
  let c:ℝ:=1/(1-(δ:ℝ))^2+(δ:ℝ)
  have hc:c<1+η:=by
    have hd:(δ:ℝ)<1/4:=hδ1.trans_le (min_le_left _ _)
    have hηd:(δ:ℝ)<η/10:=hδ1.trans_le (min_le_right _ _)
    have hp:0<(1-(δ:ℝ))^2:=sq_pos_of_ne_zero (by linarith)
    have h1:1/(1-(δ:ℝ))^2≤1+4*(δ:ℝ):=by
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg hδ0.le (show 0≤1/4-(δ:ℝ) by linarith),
        mul_nonneg (sq_nonneg (δ:ℝ)) (show 0≤1/4-(δ:ℝ) by linarith)]
    unfold c;linarith
  let L (n:ℕ):ℝ:=log (N n:ℝ)
  let u (n:ℕ):ℝ:=primeSparseU 2 (N n) (m n)
  let v (n:ℕ):ℝ:=sparseScale 2 (N n) (m n)
  have hLt:Tendsto L atTop atTop:=Real.tendsto_log_atTop.comp hN
  -- The actual main scale diverges: m has log-scale 1/2 and L log-scale zero.
  have hmRange:∀ᶠ n in atTop,(m n:ℝ)/(L n)^2<(m n:ℝ) ∧ m n≤m n:=by
    filter_upwards [hm,hLt.eventually_gt_atTop 1] with n hmp hL
    refine ⟨?_,le_rfl⟩
    apply (div_lt_iff₀ (by positivity : 0<(L n)^2)).mpr
    have hp:0<(m n:ℝ):=by exact_mod_cast hmp
    have hpow:1<(L n)^2:=by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hpow hp]
  let P:=directParams N m m
  have hP:P.InRange:=directParams_range N m m hN hm hu hus hmRange
  have hscale:= (P.m_scale hP).div (LogScale.log hN)
  have hbase:Tendsto (fun n=>(m n:ℝ)/L n) atTop atTop:=
    hscale.to_atTop hN (by norm_num)
  have hv:Tendsto v atTop atTop:=by
    apply tendsto_atTop_mono' _ _ hbase
    filter_upwards [hm,hu.eventually_ge_atTop 1,hLt.eventually_gt_atTop 0] with n hmp hu' hL
    have hp:0≤(m n:ℝ)/L n:=by positivity
    change 1≤u n at hu'
    unfold v sparseScale
    change _≤((2:ℝ)^2/(2-1:ℕ))*(m n:ℝ)*u n/L n
    norm_num
    have h1: (m n:ℝ)/L n≤4*u n*((m n:ℝ)/L n):=by nlinarith [mul_nonneg hp (show 0≤u n-1 by linarith)]
    convert h1 using 1; ring
  have hlimit:Tendsto (fun n=>(v n)⁻¹+c*(1+(u n)⁻¹)+((2:ℝ)*(u n)*(L n))⁻¹) atTop (𝓝 c):=by
    have huinv:=tendsto_inv_atTop_zero.comp hu
    have hLinv:=tendsto_inv_atTop_zero.comp hLt
    have hvinv:=tendsto_inv_atTop_zero.comp hv
    have ht:= (huinv.mul hLinv).const_mul (1/2:ℝ)
    have htotal:= (hvinv.add ((tendsto_const_nhds (x:=(1:ℝ))).add huinv |>.const_mul c)).add ht
    simpa [u,L,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm,div_eq_mul_inv] using htotal
  filter_upwards [direct_two_bound_eps N m T x hN hm hu hus δ hδ hδ',
    hlimit.eventually (gt_mem_nhds hc),hm,hu.eventually_gt_atTop 0,hLt.eventually_gt_atTop 0] with n hb hlim hmp hU hL
  refine ⟨Finset.subset_union_right.trans (directComplete_cover (T n) (x n) (Finset.univ:Finset (Fin (m n))).card Finset.univ emptyGridBox),?_⟩
  have hmp':0<(m n:ℝ):=by exact_mod_cast hmp
  have hu':0<u n:=hU
  have hvc:v n=4*(m n:ℝ)*u n/L n:=by simp [v,sparseScale,u,L];ring
  have hvp:0<v n:=by rw [hvc];positivity
  have hratio:(1+4*c*(m n:ℝ)*(u n+1)/L n+2*(m n:ℝ)/(L n)^2)/v n=
      (v n)⁻¹+c*(1+(u n)⁻¹)+((2:ℝ)*(u n)*(L n))⁻¹:=by
    rw [hvc]
    field_simp [ne_of_gt hmp',ne_of_gt hu',ne_of_gt hL]
    ; ring
  change (twoCost (directTwoProgram (T n) (x n) Finset.univ):ℝ)≤(1+η)*v n
  apply hb.trans
  apply (div_le_iff₀ hvp).mp
  change (1+4*c*(m n:ℝ)*(u n+1)/L n+2*(m n:ℝ)/(L n)^2)/v n≤1+η
  rw [hratio]
  exact hlim.le 

end SharpSparseBases.Algorithm
