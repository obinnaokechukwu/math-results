module
public import WindowTexActualRootAClearToOriginMaterial
public import WindowTexActualRootAStampFromOriginMaterial
public import WindowTexActualRootSelectedDeepAReplaceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Only the actual outer Fin2 scratch tag is changed. The
entire original selected raw A word is kept. This is a fresh
epoch-local physical origin marker, not a permanent virtual mark. -/
def texActualRootOriginTagPutMaterial {a : Nat} (bit : Fin 2) (w : Fin (2*a)) : Fin (2*a) :=
  stationarySlotWord bit (stationarySlotOld (by decide : 0<2) w)

theorem texActualRootOriginTagPutFieldsMaterial {a : Nat} (bit : Fin 2) (w : Fin (2*a)) :
    stationarySlotPayload (by decide : 0<2) (texActualRootOriginTagPutMaterial bit w)=bit ∧
    stationarySlotOld (by decide : 0<2) (texActualRootOriginTagPutMaterial bit w)=stationarySlotOld (by decide : 0<2) w :=
  ⟨stationarySlotPayload_word (by decide) _ _,stationarySlotOld_word (by decide) _ _⟩

/-- Entire actual bounded origin-tag author. First erase every
outer scratch tag on the original bounded corridor, return to
the absolute origin via the actual B ruler, pay the unique
origin stamp, return to the left endpoint for the first lane.
No prior scratch uniqueness is assumed; raw A and whole B stay. -/
theorem texActualRootOriginScratchPrepareMaterial {a b : Nat}
    (low high : Fin b→Bool) (c : Configuration 2 (2*a) b)
    (N : Nat) (positive : 0<N) (entry : c.state=0) (leftPose : c.headA=(-3:Int)*Int.ofNat N)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let put0:=texActualRootOriginTagPutMaterial (a:=a) 0
    let put1:=texActualRootOriginTagPutMaterial (a:=a) 1
    let H:=texActualRootAWriteFoldBankMaterial low high put0 3
    let C:=phaseSpliceTable H.table (texActualRootAStationaryWriterTableMaterial (b:=b) put0) H.stop 0
    let F:=texActualRootLeftMeterFoldBankMaterial (a:=2*a) low high [false,true]
    let U:=phaseSpliceTable C F.table (phaseSpliceNewMode H.count 1) (0:Fin 10)
    let W:=texActualRootAStationaryWriterTableMaterial (b:=b) put1
    let V:=phaseSpliceTable W F.table 1 (0:Fin 10)
    let T:=phaseSpliceTable U V (phaseSpliceNewMode (H.count+2) F.stop) (0:Fin 12)
    let c0:=phaseSpliceOldCfg F.count (phaseSpliceOldCfg 2 (H.enter c))
    let seed:=phaseSpliceOldCfg 12 c0
    let paid:=(6*N+1)+4*N+(1+4*N)
    let out:=run T seed paid
    let two : 0<2:=by decide
    TexEpochMeasuredBankCut T seed paid (phaseSpliceNewMode ((H.count+2)+F.count) (phaseSpliceNewMode 2 F.stop)) ownsA ownsB ∧
    out.headA=(-3:Int)*Int.ofNat N ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ z,stationarySlotOld two (out.tapeA z)=stationarySlotOld two (c.tapeA z)) ∧
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      stationarySlotPayload two (out.tapeA z)=(if z=0 then (1:Fin 2) else 0)) ∧
    paid=14*N+2 :=by
  intro put0 put1 H C F U W V T c0 seed paid out two
  obtain ⟨first,xA,xB,xHeldB,xWritten,_⟩:=texActualRootAClearToOriginMaterial low high put0 c N positive entry leftPose chart ownsA ownsB writesA grantA grantB
  let p0:=(6*N+1)+4*N
  let x:=run U c0 p0
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=0:=xA
  have dB : d.headB=c.headB:=xB
  have dHeldB : d.tapeB=c.tapeB:=xHeldB
  let cleared:=texActualRootAWritePrefixMaterial put0 c.tapeA c.headA (6*N+1)
  have dWritten : d.tapeA=cleared:=xWritten
  have dChart (i : Nat) (hi : i<N) : let w:=d.tapeB (d.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N):=by
    rw [dB,dHeldB]
    exact chart i hi
  obtain ⟨second,yA,yB,yHeldB,yWritten⟩:=texActualRootAStampFromOriginMaterial low high put1 d N positive rfl dA dChart
    ownsA ownsB writesA grantA (fun i hi=>by rw [dB]; exact grantB i hi)
  let q0:=1+4*N
  have secondCut : TexEpochMeasuredBankCut V (phaseSpliceView (0:Fin 12) x) q0 (phaseSpliceNewMode 2 F.stop) ownsA ownsB:=second
  have qpos : 0<q0:=by change 0<1+4*N; omega
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend U V c0 p0 q0 (phaseSpliceNewMode (H.count+2) F.stop) (0:Fin 12)
    (phaseSpliceNewMode 2 F.stop) ownsA ownsB first secondCut qpos
  have final : out=phaseSpliceNewCfg ((H.count+2)+F.count) (run V (phaseSpliceView (0:Fin 12) x) q0):=last
  have finalTape : out.tapeA=overwrite cleared 0 (put1 (cleared 0)):=by
    have h : out.tapeA=overwrite d.tapeA 0 (put1 (d.tapeA 0)):=(congrArg (fun q=>q.tapeA) final).trans yWritten
    rw [dWritten] at h
    exact h
  have oldRaw (z : Int) : stationarySlotOld two (cleared z)=stationarySlotOld two (c.tapeA z) :=by
    by_cases inside : c.headA≤z ∧ z<c.headA+Int.ofNat (6*N+1)
    · change stationarySlotOld two (texActualRootAWritePrefixMaterial put0 c.tapeA c.headA (6*N+1) z)=_
      rw [texActualRootAWritePrefixMaterial,ite_eq_left inside]
      exact (texActualRootOriginTagPutFieldsMaterial 0 (c.tapeA z)).2
    · change stationarySlotOld two (texActualRootAWritePrefixMaterial put0 c.tapeA c.headA (6*N+1) z)=_
      rw [texActualRootAWritePrefixMaterial,ite_eq_right inside]
  have cast : Int.ofNat (6*N+1)=6*Int.ofNat N+1 :=by
    rw [show Int.ofNat (6*N+1)=Int.ofNat (6*N)+Int.ofNat 1 from Int.natCast_add _ _,
      show Int.ofNat (6*N)=6*Int.ofNat N from Int.natCast_mul _ _]
    rfl
  have oldTag (z : Int) (lo : (-3:Int)*Int.ofNat N≤z) (hi : z≤3*Int.ofNat N) :
      stationarySlotPayload two (cleared z)=0 :=by
    have inside : c.headA≤z ∧ z<c.headA+Int.ofNat (6*N+1):=by
      rw [leftPose,cast]
      exact ⟨lo,by omega⟩
    change stationarySlotPayload two (texActualRootAWritePrefixMaterial put0 c.tapeA c.headA (6*N+1) z)=_
    rw [texActualRootAWritePrefixMaterial,ite_eq_left inside]
    exact (texActualRootOriginTagPutFieldsMaterial 0 (c.tapeA z)).1
  refine ⟨cut,(congrArg (fun q=>q.headA) final).trans yA,(congrArg (fun q=>q.headB) final).trans (yB.trans dB),
    (congrArg (fun q=>q.tapeB) final).trans (yHeldB.trans dHeldB),?_,?_,?_⟩
  · intro z
    rw [finalTape]
    by_cases same : z=0
    · subst z
      rw [overwrite,ite_eq_left rfl]
      exact (texActualRootOriginTagPutFieldsMaterial 1 (cleared 0)).2.trans (oldRaw 0)
    · rw [overwrite,ite_eq_right same]
      exact oldRaw z
  · intro z lo hi
    rw [finalTape]
    by_cases same : z=0
    · subst z
      simp only [overwrite]
      exact (texActualRootOriginTagPutFieldsMaterial 1 (cleared 0)).1
    · simp only [overwrite,ite_eq_right same]
      exact oldTag z lo hi
  · change (6*N+1)+4*N+(1+4*N)=14*N+2
    omega

end TwoTapes.Physical.Preparation
