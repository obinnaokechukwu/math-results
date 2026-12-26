module
public import SharpSparseBases.AlgorithmMachineSampleOuterClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget SampleOuterLoop
variable {d:ℕ} {X:Type} [DecidableEq X] {R N C:ℕ} {Z:Fin d→Type}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def sampleParkBudget (d S Tg calls:ℕ):ℕ:=
  FramedPark.price (SampleBank d) (sampleInputP d S) (sampleLoopP d (ambientBound d S) Tg) calls
theorem sample_dynamic_parked (j:SampleBank d↪X) (save:X) (side:Bool)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup) (seed:∀i,Z i)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2)))
    (_hpos:∀i,0<axisSizes R N order i) (hC:0<C) (hN:0<N) (hE:∀c,inc c≠[])
    (current:GridBox R N Z) (r:Finset (Fin C)) (hr:r.Nonempty) (s:Bank d X→List Bool)
    (Tg calls:ℕ) (hCalls:∀p,stackCalls (sampleMain d p)≤calls):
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
    let out:=TrialList.queueWire (TrialList.sourceBoxes O (allSampleTrials order ho seed E N A r hN mid last))
    ready save (literalInvariant (X:=X) order inc fr (2*u+1)) O u
      (common fr) (RawRationalCosts.values sizes fr) req side current r s→
    (∀k,s (.inr (.inr (j k)))=[])→
    (∀q∈SampleParameterOrder.jobs d r.card,∀old:List (List Bool),∃n≤Tg,
       let src:=SampleGroupAttempt.rawWords sizes q.2 (2*u+1) N A q.1 C r.card req (Bitmap.mask r)
       Ticks (TM2.step (SampleGroupAttempt.machine d)) n
         (SampleGroupAttempt.input src (TrialList.queueWire old))
         ⟨none,none,SampleGroupAttempt.owners src (TrialList.queueWire
           (TrialList.sourceBoxes O (sampledLengthsTrial order ho seed E N A q.1 r q.2 hN mid last)++old))⟩)→
    ∃t≤sampleParkBudget d S Tg calls,Ticks (TM2.step (sampleMachine j side)) t
      ⟨some (sampleStart d),none,s⟩
      ⟨none,none,Function.update s (AdaptiveFamilyCompose.candidateKey d X) out⟩:=by
  intro sizes qs S u O req E A mid last out hReady hScratch hGroup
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
  have hL:Bounded (initialOwners (d:=d) res (sampleStatic sizes w N A C req)) (sampleInputP d S):=by
    apply sample_input_bound
    · intro i;have H:=hRad i;change sizes i≤P+P^(d+1)+wmax+Q;omega
    · change w≤P+P^(d+1)+wmax+Q;omega
    · change A≤P+P^(d+1)+wmax+Q;omega
    · change C≤P+P^(d+1)+wmax+Q;omega
    · change incidence.length≤P+P^(d+1)+wmax+Q;omega
    · change res.length≤P+P^(d+1)+wmax+Q;omega
  have hProjection:=sample_projection_ready j side order inc fr u current r s hReady.1 hReady.2.2 hScratch
  obtain ⟨t,ht,z,hRun,hResz,hOut,hFrame⟩:=sample_main_actual order ho seed E N A w r hr hN mid last P Tg hrP req hGroup
  have ht':t≤sampleLoopP d P Tg:=by
    apply ht.trans
    rw [hRes]
    exact sample_loop_bound d C r.card P Tg hCP hrP
  obtain ⟨k,hk,H⟩:=sample_parking j side s sizes w N A C req res out z t (sampleInputP d S) calls hProjection hL hCalls hRun hOut hResz hFrame
  refine ⟨k,hk.trans ?_,H⟩
  unfold sampleParkBudget FramedPark.price
  gcongr
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
