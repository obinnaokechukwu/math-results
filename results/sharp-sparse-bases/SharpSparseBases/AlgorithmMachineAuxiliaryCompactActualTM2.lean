module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCompactSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
open Turing StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveFamilyCompose AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_compact_auxiliary_tm2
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
    let _raw:=SparseExpand.encodeBinary w qs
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
    let compact:=sourceWire N C sizes qs
    let ell:=Nat.log 2 (auxiliaryWeight (d+2) N C)
    ∃out,auxiliaryProgram order ho seed inc hN=some out ∧
      ∃t≤bootClock d S0+postPrice d S0 S ell w (AuxiliaryIngress.auxRawClock d S0 Tp Ts),∃flag z s final,
        Ticks (TM2.step (mainMachine d)) t (mainInput d compact) ⟨none,flag,final⟩ ∧
        project (mainHostLayout d) final=s ∧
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
  intro sizes qs fr S0 S Tp Ts u w raw O req weights mid last I Ready generate Generated Gtime compact ell
  obtain ⟨n0,hn0,bootOut,hB,hR0,hS0,hL0⟩:=boot_encoded N C sizes qs hTwo hC
  rw [sourceWire_length] at hn0 hS0
  obtain ⟨out,hout,t,ht,flag,z,s,final,hRun,hFinal,hProj,hFrame,hResult⟩:=
    encoded_compact_auxiliary_of_boot order ho hnd seed hR hZ hC hCN hTwo hN inc hndInc hE n0 bootOut hB hR0 hS0 hL0
  exact ⟨out,hout,t,ht.trans (Nat.add_le_add_right hn0 _),flag,z,s,final,hRun,hFinal,hProj,hFrame,hResult⟩
set_option maxHeartbeats 1500000 in
theorem compact_auxiliary_raw_poly (d:ℕ):
    ∃M k:ℕ,∀ S0 S ell w,
      S≤AuxiliaryHeader.augmentedBudget (d+2) S0→
      ell≤AuxiliaryHeader.logBudget (d+2) S0→w≤AuxiliaryHeader.widthBudget d S0→
      bootClock d S0+postPrice d S0 S ell w
        (AuxiliaryIngress.auxRawClock d S0 (pivotParkP d S) (sampleParkP d S))≤M*(S0+1)^k:=by
  obtain ⟨P,p,hp⟩:=bootClock_poly d
  obtain ⟨Q,q,hq⟩:=post_price_poly d
  refine ⟨P+Q,p+q,fun S0 S ell w hS hEll hw=>?_⟩
  have H:bootClock d S0≤P*(S0+1)^(p+q):=(hp S0).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have H':postPrice d S0 S ell w (AuxiliaryIngress.auxRawClock d S0 (pivotParkP d S) (sampleParkP d S))≤Q*(S0+1)^(p+q):=
    (hq S0 S ell w _ hS hEll hw (le_refl _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [Nat.add_mul]
  omega
theorem compact_auxiliary_tape_poly (d:ℕ):
    ∃M k:ℕ,∀ S0 S ell w,
      S≤AuxiliaryHeader.augmentedBudget (d+2) S0→
      ell≤AuxiliaryHeader.logBudget (d+2) S0→w≤AuxiliaryHeader.widthBudget d S0→
      let n:=bootClock d S0+postPrice d S0 S ell w
        (AuxiliaryIngress.auxRawClock d S0 (pivotParkP d S) (sampleParkP d S))
      n*(1+mainCallMax d*(2*(S0+mainCallMax d*n)+3))≤M*(S0+1)^k:=by
  obtain ⟨B,b,hB⟩:=compact_auxiliary_raw_poly d
  have H:SampleGroupAttempt.Poly1 (fun S0=>B*(S0+1)^b*
      (1+mainCallMax d*(2*(S0+mainCallMax d*(B*(S0+1)^b))+3))):=by sample_poly
  obtain ⟨M,k,hM⟩:=H
  refine ⟨M,k,?_⟩
  intro S0 S ell w hS hEll hw n
  have hn:n≤B*(S0+1)^b:=hB S0 S ell w hS hEll hw
  apply (show n*(1+mainCallMax d*(2*(S0+mainCallMax d*n)+3))≤
     B*(S0+1)^b*(1+mainCallMax d*(2*(S0+mainCallMax d*(B*(S0+1)^b))+3)) by gcongr).trans (hM S0)
end SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
