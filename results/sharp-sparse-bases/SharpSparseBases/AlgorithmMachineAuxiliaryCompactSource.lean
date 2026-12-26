module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCompactClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
open Turing StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveFamilyCompose AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource RawArithmeticBudget RawLargeSource
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_compact_auxiliary_of_boot
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N)
    (hTwo:2≤N)
    (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[]) (n0:ℕ) (bootOut:BootBank d→List Bool)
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
    (Ticks (TM2.step (bootMachine d)) n0 (bootInput d compact) ⟨none,none,bootOut⟩)→
    bootOut .raw=compact→bootOut (sizeOwner d)=List.replicate S0 false→bootOut (logOwner d)=List.replicate ell false→
    ∃out,auxiliaryProgram order ho seed inc hN=some out ∧
      ∃t≤n0+postPrice d S0 S ell w (AuxiliaryIngress.auxRawClock d S0 Tp Ts),∃flag z s final,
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
  intro sizes qs fr S0 S Tp Ts u w raw O req weights mid last I Ready generate Generated Gtime compact ell hBoot hRaw hSize hLog
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hCompact:compact.length=S0:=sourceWire_length N C sizes qs
  have hWidth:w=(CompactIngress.widthPoly (d+2)).eval S:=by
    rw [CompactIngress.widthPoly_eval]
    unfold w u
    rw [CompactIngress.weightedWidth_eq,hLen]
  have hS:S=S0+2*(d+1)*ell+6*(d+2):=auxiliary_augmented_length d N C sizes qs
  have hW':S0≤w:=by
    have hS0:S0≤S:=by unfold S AxisCompactWidth.augmentedSize;omega
    have H:=CompactIngress.width_ge_size (d+2) S
    rw [←CompactIngress.widthPoly_eval,←hWidth] at H
    omega
  obtain ⟨hHH,hHQ⟩:=compact_fields_fit N C sizes qs w (by rw [←hCompact] at hW';exact hW')
  obtain ⟨out,hout,n,hn,flag,z,s,hHost,hProj,hFrame,hResult⟩:=
    encoded_canonical_auxiliary_tm2 order ho hnd seed hR hZ hC hCN hTwo hN inc hndInc hE
  obtain ⟨t,ht,final,hPost,hOut⟩:=post_boot N C sizes qs ell w S bootOut hRaw
    (by rw [hCompact];exact hSize) hLog (by rw [hCompact];exact hS) hWidth hHH hHQ n flag s hHost
  have hBoot':Ticks (TM2.step (mainMachine d)) n0 (mainInput d compact) (afterBoot bootOut):=boot_attach compact bootOut n0 hBoot
  refine ⟨out,hout,n0+t,?_,flag,z,s,final,ticks_join hBoot' hPost,hOut,hProj,hFrame,hResult⟩
  rw [hCompact] at ht
  apply Nat.add_le_add_left (ht.trans ?_) n0
  unfold postPrice
  change n≤AuxiliaryIngress.auxRawClock d S0 Tp Ts at hn
  omega
end SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
