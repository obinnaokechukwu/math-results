module
public import SharpSparseBases.AlgorithmMachineAdaptivePivotProjection
public import SharpSparseBases.AlgorithmMachinePivotCompactMonotone
public import SharpSparseBases.AlgorithmMachineAdaptiveSingletonParkClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotRawAttemptRoute PivotRawAttemptMachine AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d:ℕ} {X:Type} [DecidableEq X] {R N C:ℕ} {Z:Fin d→Type}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def pivotInputP (d S:ℕ):ℕ:=ambientBound d S+(2*upperWidth d S+1)+4*singletonAmbient d S+
  (d+2)*ambientBound d S*(2*(2*upperWidth d S+1)+1)+2
def pivotRunP (d S:ℕ):ℕ:=
  PivotRawPrepared.paramBudget d (ambientBound d S)+(2*(2*upperWidth d S+1)+5+
    Fintype.card (RawBank d)*(2*pivotInputP d S+4)+2)+
    PivotAttemptCycle.compactClock d (ambientBound d S) (2*upperWidth d S+1) (4*singletonAmbient d S)+1
def pivotParkP (d S:ℕ):ℕ:=FramedPark.price (PivotRawPrepared.Bank d) (pivotInputP d S) (pivotRunP d S) 4

theorem pivot_dynamic_parked (j:PivotRawPrepared.Bank d↪X) (save:X) (side:Bool)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2)))
    (hpos:∀i,0<axisSizes R N order i) (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1)
    (current:GridBox R N Z) (r:Finset (Fin C)) (s:Bank d X→List Bool):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=weightedWidth N sizes qs fr
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let E:=orderedThin inc
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (lastAxis d)).value
    let out:=TrialList.queueWire (TrialList.sourceBoxes O (allPivotTrials order E r mid last))
    ready save (literalInvariant (X:=X) order inc fr (2*u+1)) O u
      (common fr) (RawRationalCosts.values sizes fr) req side current r s→
    (∀k,s (.inr (.inr (j k)))=[])→
    ∃t≤pivotParkP d S,Ticks (TM2.step (pivotMachine j side)) t
      ⟨some (pivotStart d),none,s⟩
      ⟨none,none,Function.update s (AdaptiveFamilyCompose.pivotKey (j (PivotRawPrepared.outKey d))) out⟩:=by
  intro sizes qs S u O req E mid last out hReady hScratch
  let P:=ambientBound d S
  let w:=2*u+1
  let wmax:=2*upperWidth d S+1
  let Q:=4*singletonAmbient d S
  let L:=pivotInputP d S
  let W:=cleared fr (lastAxis d)
  let D:=common fr
  let mids:=fun i:Fin d=>cleared fr i.castSucc.succ
  let wei:=WeightScan.rawWeights w (RawRationalCosts.values sizes fr)
  let incidence:=Recount.recountWire req
  let res:=Bitmap.mask r
  let b:=fun i:Fin d=>(order i).length
  let rz:=SingletonSourceOrder.rankEquiv order ho hnd
  have hCanon:canonical b rz=order:=SingletonSourceOrder.rank_order order ho hnd
  have hRad:sizes=forwardRad R N b:=pivot_axis_sizes order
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
  have hb:∀i,b i≤P:=fun i=>(hZ' i).trans hNP
  have hRpos:0<R:=hpos 0
  have hNpos:0<N:=by have H:=hpos (lastAxis d);change 0<sizes (lastAxis d) at H;rw [hRad,rad_last] at H;exact H
  have hbp:∀i,0<b i:=by intro i;have H:=hpos (middleAxis i);change 0<sizes (middleAxis i) at H;rw [hRad,rad_middle] at H;exact H
  have hPos:∀i,0<forwardRad R N b i:=by rw [←hRad];exact hpos
  have hwEq:u=RawPadding.chooseWidth (fun _=>P_common (d+2) S) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S,hLen]
  have hu:=RawPadding.chooseWidth_bound (fun _=>P_common (d+2) S) N C sizes qs
  rw [←hwEq] at hu
  have hS:RawPadding.compactSize N C sizes qs≤S:=by unfold S AxisCompactWidth.augmentedSize;omega
  have hU:u≤upperWidth d S:=by
    unfold upperWidth
    exact hu.trans (by have H:=Nat.mul_le_mul_left (2*(d+2)+4) hS;omega)
  have hwmax:w≤wmax:=by unfold w wmax;omega
  have hBudget:AxisCompactWidth.pivotWidth d S P≤u:=by
    have H:=(RawArithmeticBudget.weighted_components N sizes qs fr).2.2.2.1
    change pivotBudget (d+2) (AxisCompactWidth.augmentedSize N qs.length sizes qs fr)≤u at H
    rw [hLen] at H
    exact H
  have hw:AxisCompactWidth.pivotWidth d S P≤w:=hBudget.trans (by unfold w;omega)
  have hwpos:0<w:=by unfold w;omega
  have hP:P<2^w:=by
    have h1:P<w:=by unfold AxisCompactWidth.pivotWidth at hw;omega
    exact h1.trans_le (AxisCompactWidth.nat_le_pow w)
  have hD:0<D:=common_pos fr
  have hFit:=AxisCompactWidth.source_fits N C sizes qs fr
  have hDsize:D≤2^AxisSelectedWeight.sourceWidth d S:=hFit.1.le
  have hW:W≤2^AxisSelectedWeight.sourceWidth d S:=(hFit.2.1 _).le
  have hmids:∀i,mids i≤2^AxisSelectedWeight.sourceWidth d S:=fun i=>(hFit.2.1 _).le
  have hInc:incidence.length≤Q:=by
    have H:=singleton_input_bound order ho hnd hR hZ hCN hsmall inc fr r
    unfold RawSingleton.inputSize ClassRawQuery.inputSize at H
    change singletonAmbient d S+w+0+incidence.length+res.length≤Q at H
    omega
  have hQ:(Recount.recountWire (Recount.sourceRequests
      (GreedyBox.canonicalOrder (canonical b rz)) (ThinScan.sourceRetained inc))).length≤Q:=by
    rw [hCanon];exact hInc
  have hIncEq:∀c x,x∈ThinScan.sourceRetained inc c↔x∈E c:=by
    intro c x
    change x∈ThinScan.sourceRetained inc c↔x∈orderedThin inc c
    rw [←ThinScan.sourceRetained_finset inc c,List.mem_toFinset]
  have hMid:(fun i:Fin d=>(mids i:ℚ)/D)=mid:=funext fun i=>cleared_exact fr _ (hn _)
  have hLast:(W:ℚ)/D=last:=cleared_exact fr _ (hn _)
  have hWei:=pivot_cleared_weights (R:=R) (N:=N) order fr hn hrow
  obtain ⟨n,ht,z,hRun,hOut,hFrame⟩:=PivotRawPrepared.encoded_source_compact b rz E
    (ThinScan.sourceRetained inc) hIncEq r S P D W w Q mids hw hwpos hP hD hRpos hRP hCP hNP hNpos hb hbp hDsize hW hmids hPos hQ
  rw [hCanon,←hRad,←hWei] at ht hRun hFrame
  rw [hCanon,hMid,hLast] at hOut
  let raw:=PivotRawStatic.inputWords sizes C w W wei incidence res
  have hProj:project (pivotLayout j side) s=(PivotRawPrepared.input raw).stk:=
    pivot_projection_ready j side order inc fr u current r s hReady.1 hReady.2.2 hScratch
  have hAxis:∀i,sizes i≤P:=fun i=>(axisSizes_le order hR hZ' i).trans hNP
  have hK:O.length≤(d+2)*P:=by
    rw [show O.length=(List.ofFn sizes).sum from canonical_length order]
    exact RawSmallPrep.size_sum_bound sizes P hAxis
  have hWlen:(RawRationalCosts.values sizes fr).length=O.length:=by
    have H:=RawRationalGlobal.values_source (R:=R) (N:=N) order fr
    simpa [O,sizes] using congrArg List.length H
  have hWL:wei.length≤(d+2)*P*(2*wmax+1):=by
    unfold wei
    rw [WeightScan.rawWeights_length,hWlen]
    gcongr
  have hLdef:L=P+wmax+Q+(d+2)*P*(2*wmax+1)+2:=rfl
  have hL:Bounded (PivotRawPrepared.input raw).stk L:=by
    apply pivot_input_bound
    · intro i;have H:=hAxis i;rw [hLdef];omega
    · rw [hLdef];omega
    · rw [hLdef];omega
    · rw [hLdef];omega
    · rw [hLdef];omega
    · have H:res.length=C:=by simp [res,Bitmap.mask]
      rw [hLdef];omega
  have hRawPrice:PivotAllFanout.price PivotRawStatic.route (PivotRawStatic.seedWords raw)≤Fintype.card (RawBank d)*(2*L+4)+2:=by
    apply route_price_bound
    intro k
    generalize PivotRawStatic.route k=k'
    by_cases h1:k'=.oneRev
    · subst k'
      simp [PivotRawStatic.seedWords,raw,PivotRawStatic.inputWords,rawWords,bits_length]
      rw [hLdef];omega
    · by_cases h2:k'=.sentinel
      · subst k'
        simp [PivotRawStatic.seedWords]
        rw [hLdef];omega
      · rw [PivotRawStatic.seedWords,Function.update_of_ne h2,Function.update_of_ne h1]
        exact hL (.raw k')
  have hTime:n≤pivotRunP d S:=by
    apply ht.trans
    change PivotRawPrepared.paramBudget d P+(2*w+5+PivotAllFanout.price PivotRawStatic.route (PivotRawStatic.seedWords raw))+
      PivotAttemptCycle.compactClock d P w Q+1≤_
    have H:=PivotAttemptCycle.compactClock_mono d P w Q P wmax Q le_rfl hwmax le_rfl
    unfold pivotRunP
    change _≤PivotRawPrepared.paramBudget d P+(2*wmax+5+Fintype.card (RawBank d)*(2*L+4)+2)+
      PivotAttemptCycle.compactClock d P wmax Q+1
    omega
  obtain ⟨t,hT,hPark⟩:=pivot_parking j side s raw out n L z hProj hL hRun hOut hFrame
    (pivot_input_blank side sizes C w W wei incidence res)
  refine ⟨t,hT.trans ?_,hPark⟩
  unfold pivotParkP FramedPark.price
  gcongr
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
