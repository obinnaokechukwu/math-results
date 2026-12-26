module
public import WindowTexActualRootScratchOriginHomeMaterial
public import WindowTexActualRootAStationaryWriterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual root home and paid consumption of its temporary
scratch origin tag. No origin marker is left for a recursive
call to interpret as any of its own tags. -/
def texActualRootScratchOriginHomeConsumeTableMaterial {a b : Nat} : Table 4 (2*a) b :=
  let mark:=fun w : Fin (2*a)=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))
  phaseSpliceTable (signedRulerDriveTable (b:=b) mark .left .stay false)
    (texActualRootAStationaryWriterTableMaterial (b:=b) (texActualRootOriginTagPutMaterial (a:=a) 0)) 1 0

theorem texActualRootScratchOriginHomeConsumeMaterial {a b : Nat}
    (c : Configuration 2 (2*a) b) (entry : c.state=0) (N : Nat)
    (rightOfOrigin : 0≤c.headA) (inside : c.headA≤3*Int.ofNat N)
    (chart : ∀ z,0≤z → z≤3*Int.ofNat N →
      stationarySlotPayload (by decide : 0<2) (c.tapeA z)=(if z=0 then (1:Fin 2) else 0))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,0≤z → z≤3*Int.ofNat N → ownsA z)
    (park : ownsB c.headB) (writeOrigin : writesA 0) :
    let T:=texActualRootScratchOriginHomeConsumeTableMaterial (a:=a) (b:=b)
    let seed:=phaseSpliceOldCfg 2 c
    let paid:=c.headA.toNat+1+1
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 3 ownsA ownsB ∧ out.headA=0 ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (out.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,0≤z → z≤3*Int.ofNat N → stationarySlotPayload (by decide : 0<2) (out.tapeA z)=0) ∧
    paid≤3*N+2 :=by
  intro T seed paid out
  let mark:=fun w : Fin (2*a)=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))
  let U:=signedRulerDriveTable (b:=b) mark .left .stay false
  let V:=texActualRootAStationaryWriterTableMaterial (b:=b) (texActualRootOriginTagPutMaterial (a:=a) 0)
  let p0:=c.headA.toNat+1
  obtain ⟨first,xA,xB,xHeld,bound⟩:=texActualRootScratchOriginHomeMaterial c entry N rightOfOrigin inside chart ownsA ownsB grantA park
  let x:=run U c p0
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=0:=xA
  have dB : d.headB=c.headB:=xB
  have dTapeA : d.tapeA=c.tapeA:=(xHeld p0 (Nat.le_refl _)).1
  have dTapeB : d.tapeB=c.tapeB:=(xHeld p0 (Nat.le_refl _)).2
  have nonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have atA : ownsA d.headA:=by rw [dA]; exact grantA _ (by omega) (by omega)
  have atB : ownsB d.headB:=by rw [dB]; exact park
  have putA : writesA d.headA:=by rw [dA]; exact writeOrigin
  obtain ⟨second,yA,yB,yTapeB,yWritten,_⟩:=
    texActualRootAStationaryWriterMaterial (texActualRootOriginTagPutMaterial (a:=a) 0) d rfl ownsA ownsB writesA atA atB putA
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend U V c p0 1 1 0 1 ownsA ownsB first second (by decide)
  have final : out=phaseSpliceNewCfg 2 (run V d 1):=last
  have finalTape : out.tapeA=overwrite c.tapeA 0 (texActualRootOriginTagPutMaterial 0 (c.tapeA 0)):=by
    have h : out.tapeA=overwrite d.tapeA d.headA (texActualRootOriginTagPutMaterial 0 (d.tapeA d.headA)):=
      (congrArg (fun q=>q.tapeA) final).trans yWritten
    rw [dA,dTapeA] at h
    exact h
  refine ⟨cut,(congrArg (fun q=>q.headA) final).trans (yA.trans dA),
    (congrArg (fun q=>q.headB) final).trans (yB.trans dB),
    (congrArg (fun q=>q.tapeB) final).trans (yTapeB.trans dTapeB),?_,?_,?_⟩
  · intro z
    rw [finalTape]
    by_cases same : z=0
    · subst z
      rw [overwrite,ite_eq_left rfl]
      exact (texActualRootOriginTagPutFieldsMaterial 0 (c.tapeA 0)).2
    · rw [overwrite,ite_eq_right same]
  · intro z lo hi
    rw [finalTape]
    by_cases same : z=0
    · subst z
      rw [overwrite,ite_eq_left rfl]
      exact (texActualRootOriginTagPutFieldsMaterial 0 (c.tapeA 0)).1
    · rw [overwrite,ite_eq_right same,chart z lo hi,ite_eq_right same]
  · change p0+1≤3*N+2
    have h : p0≤3*N+1:=bound
    omega

end TwoTapes.Physical.Preparation
