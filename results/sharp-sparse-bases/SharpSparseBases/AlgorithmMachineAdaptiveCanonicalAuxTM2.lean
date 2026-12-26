module
public import SharpSparseBases.AlgorithmMachineAdaptiveCanonicalTM2
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
variable {d:ℕ} 
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_canonical_auxiliary_tm2
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hTwo:2≤N)
    (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
:
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let fr:=AuxiliaryHeader.fractions (d+2) N C
    let S0:=RawPadding.compactSize N C sizes qs
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let Tp:=pivotParkP d S
    let Ts:=sampleParkP d S
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let w:=2*u+1
    let raw:=SparseExpand.encodeBinary w qs
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let weights:=RawRationalCosts.values sizes fr
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let I:=cleanInvariant (X:=ActualFrame d) order inc fr w
    let Ready:=ready (C:=C) (actualSave d) I O u (common fr) weights req
    let generate:=sourceGenerator order ho seed inc N hN mid last
    let _Generated:=generated (actualSave d) I O u (common fr) weights req generate
    let _Gtime:=AdaptiveFamilyCompose.generatorBound d S Tp Ts
    ∃out,auxiliaryProgram order ho seed inc hN=some out ∧
      ∃t≤AuxiliaryIngress.auxRawClock d S0 Tp Ts,∃flag z s,
        Ticks (TM2.step (actualAuxiliaryMachine d)) t
          (AuxiliaryIngress.input w N C sizes (SparseRepresentatives.inputWire raw)) ⟨none,flag,s⟩ ∧
        project (AuxiliaryIngress.hostLayout d (ActualFrame d)) s=z ∧
        (∀j,(∀k,j≠AuxiliaryIngress.hostSlot k)→s j=[]) ∧
        ((C^(2*(d+2))<N ∧ flag=some true ∧
           z (.inl (.ready (.raw (.guard (RawGuard.guardSlot (.reps .output))))))=
              SparseRepresentatives.requestWire ((heads (List.ofFn inc)).map (encodedHead w order)) ∧
           (∀j,(∀k,j≠.inl (.ready (.raw (.guard k))))→z j=[]) ∧
           out=headsBox (List.ofFn inc) ∧
           (∀p∈heads (List.ofFn inc),(encodedHead w order p).map value=Recount.sourceCell O p) ∧
           (∀c,∃p∈inc c,p.1∈out.rows ∧ (∀i,p.2.1 i∈out.middle i) ∧ p.2.2∈out.last) ∧
           gridBoxCost mid last out≤(C:ℚ)*(1+(∑i,mid i)+last)) ∨
         (N≤C^(2*(d+2)) ∧ flag=none ∧ ∃side,Ready side out ∅ z ∧
           z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O out ∧
           z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)))) :=by
  intro sizes qs fr S0 S Tp Ts u w raw O req weights mid last I Ready generate Generated Gtime
  have hn:∀i,0≤(fr i).numerator:=by
    intro i
    change 0 ≤ (if i.val=0 then (1:ℤ) else Int.ofNat (auxiliaryWeight (d+2) N C))
    split
    · decide
    · exact Int.natCast_nonneg _
  have hrow:(fr 0).value=1:=by simp [fr,AuxiliaryHeader.fractions,Fraction.value]
  have hmid:mid=fun _=>(auxiliaryWeight (d+2) N C:ℚ):=by
    funext i
    simp [mid,fr,AuxiliaryHeader.fractions,Fraction.value]
  have hlast:last=(auxiliaryWeight (d+2) N C:ℚ):=by
    simp [last,fr,AuxiliaryHeader.fractions,Fraction.value]
  obtain ⟨out,hOut,n,hnTick,flag,z,hRun,hResult⟩:=
    encoded_canonical_all_tm2 order ho hnd seed hR hZ hC hCN hN inc hndInc hE fr hn hrow
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hwEq:u=RawPadding.chooseWidth (fun _=>P_common (d+2) S) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S,hLen]
  have hFit:=RawPadding.chooseWidth_fit (fun _=>P_common (d+2) S) N C sizes qs (by omega)
  rw [←hwEq] at hFit
  have hpow:(2:ℕ)^u≤2^w:=Nat.pow_le_pow_right (by decide) (by unfold w;omega)
  have hw:0<w:=by unfold w;omega
  obtain ⟨M,hM,s,hMain,hProj,hFrame⟩:=AuxiliaryIngress.encoded_attach (actualSave d) (actualGenerator d) (fun _=>AdaptiveFamilyCompose.start)
    w N C sizes raw hw hTwo (hFit.2.1.trans_le hpow) (hFit.2.2.2.2.1.trans_le hpow)
    hC (hFit.2.2.1.trans_le hpow) (hFit.2.2.2.2.2.1.trans_le hpow) (hFit.2.2.2.2.2.2.1.trans_le hpow) n flag z hRun
  have hW:w≤AuxiliaryHeader.widthBudget d S0:=by
    have H:=AuxiliaryHeader.actual_width_bound N sizes qs
    dsimp only at H
    rw [hLen] at H
    exact H
  have hL:AuxiliaryIngress.inputSize w N C sizes (SparseRepresentatives.inputWire raw)≤AuxiliaryIngress.auxInputBound d S0:=by
    have H:=AuxiliaryIngress.input_compact N sizes qs
    simpa [hLen] using H
  have hS:S≤AuxiliaryHeader.augmentedBudget (d+2) S0:=AuxiliaryHeader.augmented_bound N C sizes qs
  have hM' : M≤AuxiliaryIngress.auxRawClock d S0 Tp Ts:=by
    apply hM.trans
    unfold AuxiliaryIngress.auxRawClock
    have H:=AuxiliaryIngress.ingress_mono d hL hW
    have H':=hnTick.trans (AuxiliaryIngress.all_clock_mono d Tp Ts hS)
    omega
  refine ⟨out,?_,M,hM',flag,z,s,hMain,hProj,hFrame,hResult⟩
  rw [←AdaptiveFamilyCompose.auxiliary_specialization order ho seed inc hN,←hmid,←hlast]
  exact hOut
theorem actual_auxiliary_calls (d:ℕ) (p:AuxiliaryIngress.Phase d (Phase d (PivotPhase d) (SamplePhase d))):
    stackCalls (actualAuxiliaryMachine d p)≤callBound d (4+5+(sampleCalls d+1))+1:=
  AuxiliaryIngress.stack_calls (actualSave d) (actualGenerator d) (fun _=>start) _ (actual_generator_calls d) p
theorem actual_auxiliary_raw_clock_poly (d:ℕ):∃M k:ℕ,∀ S0 S,
    S≤AuxiliaryHeader.augmentedBudget (d+2) S0→
    AuxiliaryIngress.auxRawClock d S0 (pivotParkP d S) (sampleParkP d S)≤M*(S0+1)^k:=by
  obtain ⟨M,k,h⟩:=actual_auxiliary_clock_poly d
  refine ⟨M,k,fun S0 S hS=>?_⟩
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0<1+(callBound d (4+5+(sampleCalls d+1))+1)*
    (2*(AuxiliaryIngress.auxInputBound d S0+AuxiliaryIngress.auxRawClock d S0 (pivotParkP d S) (sampleParkP d S)*
      (callBound d (4+5+(sampleCalls d+1))+1))+3))).trans (h S0 S hS)
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
