module
public import SharpSparseBases.AlgorithmMachineSampleGroupSourceOrder
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource RawArithmeticBudget AxisClearedWeights GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def sampleGroupW (d S:ℕ):ℕ:=sampleInputP d S+GridJobs.rawGridBound d S
noncomputable def sampleGroupTime (d S:ℕ):ℕ:=SampleGroupAttempt.priceP d (sampleGroupW d S)
set_option maxHeartbeats 1500000 in
theorem sample_group_actual (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup) (seed:∀i,Z i)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2)))
    (hpos:∀i,0<axisSizes R N order i) (hC:0<C) (hN:0<N) (hE:∀c,inc c≠[])
    (r:Finset (Fin C)) (hr:r.Nonempty):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=weightedWidth N sizes qs fr
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let E:=orderedThin inc
    let A:=actualA (sourceVolume (R:=R) (Z:=Z)) E
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    ∀q∈SampleParameterOrder.jobs d r.card,∀old:List (List Bool),∃n≤sampleGroupTime d S,
       let src:=SampleGroupAttempt.rawWords sizes q.2 (2*u+1) N A q.1 C r.card req (Bitmap.mask r)
       Ticks (TM2.step (SampleGroupAttempt.machine d)) n
         (SampleGroupAttempt.input src (TrialList.queueWire old))
         ⟨none,none,SampleGroupAttempt.owners src (TrialList.queueWire
           (TrialList.sourceBoxes O (sampledLengthsTrial order ho seed E N A q.1 r q.2 hN mid last)++old))⟩:=by
  intro sizes qs S u O req E A mid last q hq old
  let P:=ambientBound d S
  let w:=2*u+1
  let wmax:=2*upperWidth d S+1
  let Q:=4*singletonAmbient d S
  let incidence:=Recount.recountWire req
  let res:=Bitmap.mask r
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hZ':∀i,(order i).length≤N:=fun i=>(order_length_card order ho hnd i).trans_le (hZ i)
  have hsmall':N≤qs.length^(2*(d+2)):=by simpa [hLen] using hsmall
  have hCN':qs.length≤N:=by simpa [hLen] using hCN
  obtain ⟨hN',_,_⟩:=AxisCompactWidth.small_guard_bound N sizes qs fr hsmall' (axisSizes_le order hR hZ') hCN'
  rw [hLen] at hN'
  change N≤S^(2*(d+2)) at hN'
  have hNP:N≤P:=hN'.trans (Nat.pow_le_pow_left (by omega) _)
  have hCP:C≤P:=hCN.trans hNP
  have hRP:R≤P:=hR.trans hNP
  have hwEq:u=RawPadding.chooseWidth (fun _=>P_common (d+2) S) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S,hLen]
  have hu:=RawPadding.chooseWidth_bound (fun _=>P_common (d+2) S) N C sizes qs
  rw [←hwEq] at hu
  have hS:RawPadding.compactSize N C sizes qs≤S:=by unfold S AxisCompactWidth.augmentedSize;omega
  have hU:u≤upperWidth d S:=by
    unfold upperWidth
    exact hu.trans (by have H:=Nat.mul_le_mul_left (2*(d+2)+4) hS;omega)
  have hwmax:w≤wmax:=by unfold w wmax;omega
  have hRad:∀i,sizes i≤P:=(fun i=>(axisSizes_le order hR hZ' i).trans hNP)
  have hrP:r.card≤P:=(Finset.card_le_univ r).trans (by simpa using hCP)
  have hRes:res.length=C:=by simp [res,Bitmap.mask]
  have hInc:incidence.length≤Q:=by
    have H:=singleton_input_bound order ho hnd hR hZ hCN hsmall inc fr r
    unfold RawSingleton.inputSize ClassRawQuery.inputSize at H
    change singletonAmbient d S+w+0+incidence.length+res.length≤Q at H
    omega
  have hMin:=RawGlobalReady.actual_min_pos inc hC hE
  have hVol:sourceVolume (R:=R) (Z:=Z)≤P^(d+1):=by
    unfold sourceVolume
    have H:∏i:Fin d,Fintype.card (Z i)≤P^d:=by
      calc
        _ ≤ ∏_i:Fin d,P:=Finset.prod_le_prod (fun i _=>(hZ i).trans hNP)
        _ = _:=by simp
    calc
      _ ≤ P*P^d:=Nat.mul_le_mul hRP H
      _ = _:=by rw [pow_succ']
  have hA:A≤P^(d+1):=by
    unfold A actualA
    apply Nat.ceil_le.mpr
    have hm:(1:ℚ)≤representativeMin E:=by exact_mod_cast hMin
    have hV:(sourceVolume (R:=R) (Z:=Z):ℚ)≤(P^(d+1):ℕ):=by exact_mod_cast hVol
    exact (div_le_self (by positivity) hm).trans hV
  let W:=sampleGroupW d S
  let z:=fun i:Fin d=>(order i).length
  let rz:=SingletonSourceOrder.rankEquiv order ho hnd
  have hOrder:(fun i=>List.ofFn (rz i).symm)=order:=SingletonSourceOrder.rank_order order ho hnd
  have hRadEq:LocalGridLookup.rad d R N z=sizes:=sample_rad_order order
  have hRpos:0<R:=hpos 0
  have hZpos:∀i,0<z i:=by intro i;have H:=hpos i.castSucc.succ;simpa [sizes,axisSizes] using H
  have hCS:C≤S:=by
    have H:=AxisCompactWidth.compact_requests_le qs
    rw [hLen] at H
    unfold S AxisCompactWidth.augmentedSize RawPadding.compactSize
    omega
  have hrC:r.card≤C:=by simpa using Finset.card_le_univ r
  have hb:∀i,0<q.2 i:=fun i=>(SampleOuterLoop.jobs_valid d r.card q hq).2 i |>.1
  have hbr:∀i,q.2 i≤r.card:=fun i=>(SampleOuterLoop.jobs_valid d r.card q hq).2 i |>.2
  have hv:q.1≤r.card:=(SampleOuterLoop.jobs_valid d r.card q hq).1
  have hGrid:GridJobs.gridRawWord d (GridPrep.sampleA d) S≤w:=by
    have H:=(weighted_components N sizes qs fr).2.2.1
    change gridBudget (d+2) (AxisCompactWidth.augmentedSize N qs.length sizes qs fr)≤u at H
    rw [hLen] at H
    unfold gridBudget at H
    simp only [Nat.add_sub_cancel] at H
    exact H.trans (by unfold w;omega)
  have hFit:C<2^w:=by
    have H:=covered_count_fit (d+2) S C (by omega) (show C≤X (d+2) S from hCP)
    have hBase:baseBudget (d+2) S≤u:=by
      have H':=(weighted_components N sizes qs fr).2.2.2.2
      change P_common (d+2) (AxisCompactWidth.augmentedSize N qs.length sizes qs fr)≤u at H'
      rw [hLen] at H'
      exact (base_le _ _).trans H'
    exact H.trans_le (Nat.pow_le_pow_right (by decide) (show baseBudget (d+2) S≤w by unfold w;omega))
  let Lims:=GridPrep.sampledLimits q.2 z R N r.card N C S w hRpos hN hb hZpos hCS hrC hbr hsmall hR (le_refl N) hZ' hGrid
  have hW:P+P^(d+1)+wmax+Q+GridJobs.rawGridBound d S=W:=rfl
  have hR_W:R≤W:=by omega
  have hN_W:N≤W:=by omega
  have hC_W:C≤W:=by omega
  have hr_W:r.card≤W:=by omega
  have hv_W:q.1≤W:=by omega
  have hw_W:w≤W:=by omega
  have hA_W:A≤W:=by omega
  have hLU:Lims.U≤W:=by change GridJobs.rawGridBound d S≤W;omega
  have hRadW:∀i,LocalGridLookup.rad d R N z i≤W:=by intro i;rw [hRadEq];have H:=hRad i;omega
  have hbW:∀i,LocalGridLookup.rad d R N q.2 i≤W:=sample_rad_counts q.2 W hR_W hN_W (fun i=>(hbr i).trans hr_W)
  have hWire:(Recount.recountWire (rawRequests rz (ThinScan.sourceRetained inc))).length≤W:=by
    rw [sample_raw_requests order ho hnd]
    change incidence.length≤W
    omega
  have hQuota:WeightedGroup.quota q.2 r.card A q.1≤W:=by
    unfold WeightedGroup.quota
    have H:GridPrep.sampleT q.2 r.card≤GridJobs.rawGridBound d S:=(GridJobs.sourceT_bound q.2 hCS hrC hbr).2
    exact (Nat.div_le_self _ _).trans (H.trans (by omega))
  have hV:0<sourceVolume (R:=R) (Z:=Z):=by
    unfold sourceVolume
    apply Nat.mul_pos hRpos
    apply Finset.prod_pos
    intro i _
    rw [←order_length_card order ho hnd]
    exact hZpos i
  have hApos:0<A:=by
    unfold A actualA
    have hqpos:0<(sourceVolume (R:=R) (Z:=Z):ℚ)/(representativeMin E:ℚ):=div_pos (by exact_mod_cast hV) (by exact_mod_cast hMin)
    have H:=hqpos.trans_le (Nat.le_ceil _)
    exact_mod_cast H
  have hIncEq:∀c x,x∈ThinScan.sourceRetained inc c↔x∈E c:=by
    intro c x
    change x∈ThinScan.sourceRetained inc c↔x∈orderedThin inc c
    rw [←ThinScan.sourceRetained_finset inc c,List.mem_toFinset]
  obtain ⟨n,hn,H⟩:=SampleGroupAttempt.encoded_complete_all Lims rz seed hRpos hN hC E
    (ThinScan.sourceRetained inc) hIncEq r hr N A q.1 C S W hApos hN hCS hrC hbr hb hsmall hR hGrid
    (by change 0<w;unfold w;omega) hFit (by rw [hRadEq];exact hpos) hRadW hbW hR_W hN_W hC_W hr_W hv_W hw_W hWire hQuota rfl rfl hA_W hN_W hLU mid last old
  refine ⟨n,hn,?_⟩
  have hSrc:(SampleGroupAttempt.sourceData Lims rz (ThinScan.sourceRetained inc) r N A q.1).src=
      SampleGroupAttempt.rawWords sizes q.2 w N A q.1 C r.card req res:=by
    unfold SampleGroupAttempt.sourceData SampleGroupAttempt.Data.src
    rw [hRadEq,sample_raw_requests order ho hnd]
    rfl
  rw [hSrc] at H
  -- convert the canonical rank enumeration to the original order, retaining literal source masks
  simpa only [hOrder,TrialList.sourceBoxes,O,w,res,List.map_reverse] using H
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
