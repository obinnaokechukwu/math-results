module
public import WindowTexActualRootCloseOriginClearStampNamedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual initial closing tape preparation at absolute A0.
The B master ruler drives the bounded left excursion and
return; the outer scratch tag is freshly authored, not
inherited from the recursive call. -/
def texActualRootCloseOriginPrepareTableMaterial {a b : Nat} (low high : Fin b→Bool) : Table 38 (2*a) b :=
  let F:=texActualRootLeftMeterFoldBankMaterial (a:=2*a) low high [false,true]
  phaseSpliceTable F.table (texActualRootCloseOriginClearStampTableMaterial (a:=a) low high) F.stop 0

theorem texActualRootCloseOriginPrepareMaterial {a b : Nat}
    (low high : Fin b→Bool) (c : Configuration 2 (2*a) b)
    (N : Nat) (positive : 0<N) (entry : c.state=0) (aHome : c.headA=0)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let F:=texActualRootLeftMeterFoldBankMaterial (a:=2*a) low high [false,true]
    let T:=texActualRootCloseOriginPrepareTableMaterial (a:=a) low high
    let seed:=phaseSpliceOldCfg 28 (F.enter c)
    let paid:=4*N+((6*N+1)+4*N+1)
    let out:=run T seed paid
    let two : 0<2:=by decide
    TexEpochMeasuredBankCut T seed paid 37 ownsA ownsB ∧
    out.headA=0 ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ z,stationarySlotOld two (out.tapeA z)=stationarySlotOld two (c.tapeA z)) ∧
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      stationarySlotPayload two (out.tapeA z)=(if z=0 then (1:Fin 2) else 0)) ∧ paid=14*N+2 :=by
  intro F T seed paid out two
  have span : texActualRootLeftMeterSpanMaterial N [false,true]=3*N:=by
    change 0+N+(N+N)=3*N
    omega
  have clock : texActualRootLeftMeterPaidMaterial N [false,true]=4*N:=by
    change 0+(N+N)+(N+N)=4*N
    omega
  have leftGrant (i : Nat) (hi : i≤texActualRootLeftMeterSpanMaterial N [false,true]) : ownsA (c.headA-Int.ofNat i):=by
    rw [span] at hi
    have bound : Int.ofNat i≤Int.ofNat (3*N):=Int.ofNat_le.mpr hi
    rw [show Int.ofNat (3*N)=3*Int.ofNat N from Int.natCast_mul _ _] at bound
    have nonneg : 0≤Int.ofNat i:=Int.natCast_nonneg i
    rw [aHome]
    exact (grantA _ (by omega) (by omega)).1
  obtain ⟨first,xA,xB,xTapeA,xTapeB⟩:=texActualRootLeftMeterFoldMaterial low high c N positive entry [false,true]
    chart ownsA ownsB leftGrant grantB
  rw [clock] at first xA xB xTapeA xTapeB
  let x:=run F.table (F.enter c) (4*N)
  let d:=phaseSpliceView (0:Fin 2) x
  have leftPose : d.headA=(-3:Int)*Int.ofNat N:=by
    change d.headA=c.headA-Int.ofNat (texActualRootLeftMeterSpanMaterial N [false,true]) at xA
    rw [xA,aHome,span,show Int.ofNat (3*N)=3*Int.ofNat N from Int.natCast_mul _ _]
    omega
  have dB : d.headB=c.headB:=xB
  have dTapeA : d.tapeA=c.tapeA:=xTapeA
  have dTapeB : d.tapeB=c.tapeB:=xTapeB
  obtain ⟨second,yA,yB,yTapeB,yRaw,yTag,_⟩:=
    texActualRootCloseOriginClearStampNamedMaterial low high d N positive rfl leftPose
      (fun i hi=>by rw [dTapeB,dB]; exact chart i hi) ownsA ownsB writesA grantA
      (fun i hi=>by rw [dB]; exact grantB i hi)
  let V:=texActualRootCloseOriginClearStampTableMaterial (a:=a) low high
  let p0:=(6*N+1)+4*N+1
  have cut2 : TexEpochMeasuredBankCut V (phaseSpliceView (0:Fin 28) x) p0 27 ownsA ownsB:=second
  have pos : 0<p0:=by dsimp [p0]; omega
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend F.table V (F.enter c) (4*N) p0 F.stop 0 27 ownsA ownsB first cut2 pos
  let y:=run V (phaseSpliceView (0:Fin 28) x) p0
  have final : out=phaseSpliceNewCfg F.count y:=last
  refine ⟨cut,(congrArg (fun q=>q.headA) final).trans yA,
    (congrArg (fun q=>q.headB) final).trans (yB.trans dB),
    (congrArg (fun q=>q.tapeB) final).trans (yTapeB.trans dTapeB),?_,?_,?_⟩
  · intro z
    rw [final]
    exact (yRaw z).trans (congrArg (stationarySlotOld two) (congrFun dTapeA z))
  · intro z lo hi
    rw [final]
    exact yTag z lo hi
  · change 4*N+((6*N+1)+4*N+1)=14*N+2
    omega

end TwoTapes.Physical.Preparation
