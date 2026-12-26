module
public import SharpSparseBases.WeightedLeading
public import SharpSparseBases.WeightedSourceStep
public import SharpSparseBases.WeightedCoverClass
import all SharpSparseBases.WeightedThinning

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
namespace Parameters
variable {d:ℕ} (P:Parameters d)

/-- Actual weighted covering theorem, uniform over all current request
subfamilies and all dyadic thinning classes. R and Q are logarithmic row-size
and inverse middle-aperture sequences. The bound Amax ≥ ceil(h² Δ) is the
literal finite thinning loss, not an additional collision approximation. -/
theorem weighted_cover_upper
    (Amax R Q Δ:ℕ→ℝ) (H:P.FixedRange Amax)
    (hR:LogScale P.N R 1) (hQ:LogScale P.N Q 0)
    (N:ℕ→ℕ) (X C:ℕ→Type) (Z:ℕ→Fin d→Type)
    [∀n,Fintype (X n)] [∀n,DecidableEq (X n)]
    [∀n,Fintype (C n)] [∀n,DecidableEq (C n)]
    [∀n i,Fintype (Z n i)] [∀n i,DecidableEq (Z n i)] [∀n i,Nonempty (Z n i)]
    (E:∀n,C n→Finset (GridCell (X n) (Fin (N n)) (Z n)))
    (μ:∀ n, C n→GridCell (X n) (Fin (N n)) (Z n)→ℝ)
    (hN:∀n,(N n:ℝ)=P.N n) (hm:∀n,(Fintype.card (C n):ℝ)=P.m n)
    (hRn:∀n,(Fintype.card (X n):ℝ)=R n)
    (hRN:∀ᶠ n in atTop,(Fintype.card (X n):ℝ)≤P.N n)
    (hZ:∀ᶠ n in atTop,∀i,1/(Fintype.card (Z n i):ℝ)≤Q n/P.N n)
    (hΔ:∀ᶠ n in atTop,1≤Δ n ∧ (⌈((d+2:ℕ):ℝ)^2*Δ n⌉₊:ℝ)≤Amax n)
    (hμ:∀n c,RequestMass (E n c) (μ n c))
    (hcoll:∀ᶠ n in atTop,∀c i,collisionProbability
      (fun j=>gridDelete (X:=X n) (Y:=Fin (N n)) (Z:=Z n) j) (E n c) (μ n c) i≤
      Δ n/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))))
    (ζ:ℝ) (hζ:0<ζ) :
    ∀ᶠ n in atTop,∃ B:GridBox (X n) (Fin (N n)) (Z n), B.covers (E n) Finset.univ ∧
      B.cost (fun i=>P.W i n)≤(1+ζ)*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.m n*P.J n/P.L n := by
  classical
  obtain ⟨ε,hε,hε',hc⟩:=stepCoeff_choose d hζ
  let c:=stepCoeff d ε ε
  have hc0:0≤c := by unfold c stepCoeff;positivity
  have hsingle : ∀ᶠ n in atTop,1≤ε*P.J n*P.L n := by
    have ht := ((H.J_top.const_mul_atTop hε).eventually_ge_atTop 1)
    filter_upwards [ht,(Real.tendsto_log_atTop.comp H.N_top).eventually_ge_atTop 1] with n hj hl
    exact one_le_mul_of_one_le_of_one_le hj hl
  filter_upwards [P.allEnvelopes_uniform Amax R Q H hR hQ hε hε' hε,
    P.total_charge_leading Amax H hζ hε hε' hc,
    H.N_top.eventually_gt_atTop 1,H.m_pos,hR.1,hRN,hZ,hΔ,hcoll,Filter.eventually_all.mpr H.W_range,
    H.max_ge_one,H.J_top.eventually_gt_atTop 0,hsingle] with n hen htotal hn hmp hrp hRN hZ hΔ hcoll hW hM hJ hsingle
  have hLp:0<P.L n := Real.log_pos hn
  have hNpos:0<N n:=by exact_mod_cast (show 0<(N n:ℝ) by rw [hN];linarith)
  have hXpos : 0<Fintype.card (X n) := by exact_mod_cast (show 0<(Fintype.card (X n):ℝ) by rw [hRn];exact hrp)
  have hmpos:0<Fintype.card (C n):=by exact_mod_cast (show 0<(Fintype.card (C n):ℝ) by rw [hm];exact hmp)
  let m := Fintype.card (C n)
  let cutoff := ⌊P.m n/(P.Wmax n*(P.L n)^2)⌋₊
  let costF := charge m (d+2) c (P.J n) (P.L n)
  have hcharge := charge_nonneg (m:=m) (h:=d+2) hmpos hc0 hJ.le hLp
  have hmono := charge_antitone (m:=m) (h:=d+2) (J:=P.J n) hmpos hc0 hLp
  have hE : ∀ a∈(Finset.univ:Finset (C n)),(E n a).Nonempty := by
    intro a _
    have hh := (hμ n a).2
    by_contra! hh'
    rw [hh',Finset.sum_empty] at hh
    norm_num at hh
  have hstep : ∀ T⊆(Finset.univ:Finset (C n)),cutoff<T.card→
      ∃ (B:GridBox (X n) (Fin (N n)) (Z n)) (U:Finset (C n)),U⊆T ∧ U.Nonempty ∧
       B.covers (E n) U ∧ B.cost (fun i=>P.W i n)≤(U.card:ℝ)*costF T.card := by
    intro T hT hTc
    let r := T.card
    have hr0 : 0<r := by omega
    have hrr : P.m n/(P.Wmax n*(P.L n)^2)<(r:ℝ) := by
      have h1 := Nat.lt_floor_add_one (P.m n/(P.Wmax n*(P.L n)^2))
      have h2 : cutoff+1≤r := by omega
      exact h1.trans_le (by exact_mod_cast h2)
    have hrm : r≤m := Finset.card_le_univ T
    have hV : 0<(Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n)) := by positivity
    let Ec := fun a:↥T=>E n a.val
    let Mc := fun a:↥T=>μ n a.val
    obtain ⟨Ec',M,A,v,hsub,hLat,_,_,_,hAeq,hA,hAb,hsize⟩:=grid_thin_exact_class Ec Mc
      ((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))) (Δ n) hV hΔ.1
      (by rw [Fintype.card_coe];exact hr0) (fun a=>hμ n a.val) (fun a i=>hcoll a.val i)
    apply grid_lift_current_step (E n) T (fun i=>P.W i n) (costF r)
    have hcosteq : costF r = c*(P.J n+(d+2:ℕ)*Real.log (P.m n/r))/P.L n := by
      unfold costF
      rw [charge_eq hr0 hrm,show (m:ℝ)=P.m n from hm n]
    have hsprice : 1/(P.L n)^2≤costF r := by
      rw [hcosteq]
      have hh : 0≤Real.log (P.m n/r) := Real.log_nonneg ((le_div_iff₀ (by exact_mod_cast hr0)).mpr (by rw [←hm];simpa using (show (r:ℝ)≤Fintype.card (C n) by exact_mod_cast hrm)))
      have hstep : P.J n≤P.J n+(d+2:ℕ)*Real.log (P.m n/r) := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
      have hηc:ε≤c := by unfold c stepCoeff; exact le_add_of_nonneg_left (by positivity)
      have hh' : 1/(P.L n)^2≤ε*P.J n/P.L n := by
        apply (div_le_iff₀ (by positivity : 0<(P.L n)^2)).mpr
        field_simp [hLp.ne']
        nlinarith only [hsingle]
      refine hh'.trans ?_
      apply div_le_div_of_nonneg_right _ hLp.le
      exact mul_le_mul hηc hstep hJ.le hc0
    suffices hex : ∃ B:GridBox (X n) (Fin (N n)) (Z n),∃ U:Finset ↥T,
        U.Nonempty ∧ B.covers Ec' U ∧ B.cost (fun i=>P.W i n)≤(U.card:ℝ)*costF r by
      obtain ⟨B,U,hU,hB,hcost⟩:=hex
      exact ⟨B,U,hU,grid_cover_of_subrelations Ec Ec' hsub B U hB,hcost⟩
    apply grid_single_dispatch Ec' (fun i=>P.W i n) (P.Wmax n) (P.L n) (costF r) hM
      (fun i=>(hW i).2) hLp hsprice
    intro hnosingle
    have hclasspos : 0<(dyadicClass Ec' v).card := by
      have hh : 0<8*((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n)))*Fintype.card (↥T)/
        ((2:ℝ)^v*(32*(A:ℝ)*((v:ℝ)+1)^2)) := by
        rw [Fintype.card_coe]
        have hApos:0<A:=by omega
        positivity
      exact_mod_cast hh.trans_le hsize
    obtain ⟨cell,hcell⟩:=Finset.card_pos.mp hclasspos
    have hgn : (2:ℝ)^v≤(d+2:ℕ)*P.Wmax n*(P.L n)^2 :=
      (show (2:ℝ)^v≤(Marks Ec' cell).card by exact_mod_cast (dyadicClass_card_bounds Ec' v hcell).1).trans (hnosingle cell).le
    let state : Current := ⟨r,A,v⟩
    have hstate : P.allowed Amax n state :=
      ⟨hrr,by change (r:ℝ)≤P.m n;rw [←hm];exact_mod_cast hrm,by change (1:ℝ)≤A; exact_mod_cast hA,
        (by exact_mod_cast hAb : (A:ℝ)≤(⌈((d+2:ℕ):ℝ)^2*Δ n⌉₊:ℝ)).trans hΔ.2,hgn⟩
    let P' := P.withCurrent (fun _=>state)
    obtain ⟨hg,hp,ho,hR0,hSpos,hP,hL,hJ,hst,hrow,hlist⟩:=hen state hstate
    have hsize' : 8*(Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))*P'.r n/(P'.g n*P'.loss n)≤(dyadicClass Ec' (P'.v n)).card := by
      change _≤_ at hsize
      rw [Fintype.card_coe] at hsize
      simpa [P',state,withCurrent,Parameters.g,loss,r,mul_assoc] using hsize
    have hsingle' : 1/(P'.L n)^2≤((1+ε)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)+ε)*P'.stepLog n/P'.L n := by
      simpa [hcosteq,c,stepCoeff,stepLog,P',state,withCurrent,L,J,Pi] using hsprice
    obtain ⟨B,U,hU,hB,hcost⟩:=P'.actual_source_step_of_class Q n ε ε hε (by linarith) hε hg hp
      (P'.rowLower R) ho hR0 (by unfold rowLower;rw [←hRn]) (E:=Ec') (E':=Ec') (fun _=>Finset.Subset.rfl)
      hLat hXpos hRN (by rw [Fintype.card_coe];rfl) (by rw [Fintype.card_coe];exact hr0) hZ hsize'
      (fun i=>⟨zero_lt_one.trans_le (hW i).1,(hW i).2⟩) hM hSpos hP hNpos (hN n) hL hJ hst hrow hlist hsingle'
    refine ⟨B,U,hU,hB,?_⟩
    simpa [hcosteq,c,stepCoeff,stepLog,P',state,withCurrent,L,J,Pi] using hcost
  obtain ⟨B,hB,hcost⟩:=grid_cover_telescope (E n) Finset.univ hE (fun i=>P.W i n) (P.Wmax n) hM
    (fun i=>⟨zero_le_one.trans (hW i).1,(hW i).2⟩) cutoff costF hcharge hmono hstep
  refine ⟨B,hB,?_⟩
  have htail := cutoff_cost (m:=m) (show 0<P.Wmax n by linarith) hLp (d+2)
  have hsum := charge_sum (m:=m) (h:=d+2) (J:=P.J n) hc0 hLp
  have hbound : B.cost (fun i=>P.W i n)≤((d+2:ℕ):ℝ)*P.m n/(P.L n)^2+
      c*P.m n*(P.J n+(d+2:ℕ))/P.L n := by
    simp only [Finset.card_univ] at hcost
    change _ ≤ (cutoff:ℝ)*(d+2:ℕ)*P.Wmax n+∑ i∈Finset.range m,costF (i+1) at hcost
    rw [show (m:ℝ)=P.m n from hm n] at htail hsum
    exact hcost.trans (add_le_add htail hsum)
  exact hbound.trans htotal

end Parameters
end SharpSparseBases.WeightedAsymptotic
