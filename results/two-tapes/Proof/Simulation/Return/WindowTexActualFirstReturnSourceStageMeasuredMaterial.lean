module
public import WindowTexActualFirstReturnSourceStageProjectionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual B→A returned-record transfer, with no pre-existing A
endpoint assumption. The true child endpoint source chart controls
each physical row and the paid size. Only the leased A cells may
change; B and every old A field are held. -/
theorem texActualFirstReturnSourceStageMeasuredMaterial {a b p h : Nat}
    (hp : 0<p) (viewA : Fin a≃Fin (2*(p*h)))
    (dataB : Fin b→Fin p) (endB : Fin b→Fin 2)
    (c : Configuration 2 a b) (n : Nat) (positive : 0<n) (entry : c.state=0)
    (source : ∀ i<n,endB (c.tapeB (c.headB+Int.ofNat i))=(if i+1=n then 1 else 0))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualFirstReturnSourceStageTableMaterial hp viewA dataB endB
    let R:=run T c
    (∀ t<n,(R t).state=0) ∧ (R n).state=1 ∧
    (∀ t≤n,(R t).headA=c.headA+Int.ofNat (min t (n-1)) ∧
      (R t).headB=c.headB+Int.ofNat (min t (n-1)) ∧
      ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (R t).tapeB=c.tapeB ∧
      (∀ i<t,stationaryTaggedSlotData hp (viewA ((R t).tapeA (c.headA+Int.ofNat i)))=
        dataB (c.tapeB (c.headB+Int.ofNat i))) ∧
      (∀ i<t,stationaryTaggedSlotLast (viewA ((R t).tapeA (c.headA+Int.ofNat i)))=
        (if i+1=n then 1 else 0)) ∧
      (∀ z,stationaryTaggedSlotOld hp (viewA ((R t).tapeA z))=stationaryTaggedSlotOld hp (viewA (c.tapeA z))) ∧
      (∀ z,(∀ i<t,z≠c.headA+Int.ofNat i) → (R t).tapeA z=c.tapeA z) ∧
      (∀ z,(R t).tapeA z≠c.tapeA z → writesA z)) := by
  intro T R
  let project:=texActualFirstReturnSourceStageProjectMaterial viewA dataB endB
  let P:=stationarySourceDrivenCopy (h:=h) hp (fun w : Fin p=>w)
  let c0:=project c
  have chart (i : Nat) (inside : i<n) :
      stationarySlotPayload (by decide : 0<2) (c0.tapeB (c0.headB+Int.ofNat i))=(if i+1=n then 1 else 0) := by
    change stationarySlotPayload (by decide : 0<2)
      (stationarySlotWord (endB (c.tapeB (c.headB+Int.ofNat i))) (dataB (c.tapeB (c.headB+Int.ofNat i))))=_
    rw [stationarySlotPayload_word,source i inside]
  obtain ⟨early,done,paid⟩:=stationarySourceDrivenCopyRun hp (fun w : Fin p=>w) c0 n positive entry chart
    ownsA ownsB writesA leaseA leaseB
  obtain ⟨replay,heldB⟩:=texActualFirstReturnSourceStageProjectionMaterial hp viewA dataB endB c
  refine ⟨?_,?_,?_⟩
  · intro t ht
    exact (congrArg Configuration.state (replay t)).trans (early t ht)
  · exact (congrArg Configuration.state (replay n)).trans done
  · intro t ht
    have eq : project (R t)=run P c0 t := replay t
    obtain ⟨frame,ownA,ownB,grant⟩:=paid t ht
    have frame' : StationarySourceDrivenCopyFrame hp (fun w : Fin p=>w) n t c0 (project (R t)) := by
      rw [eq]
      exact frame
    have aPose : (R t).headA=(run P c0 t).headA := congrArg Configuration.headA eq
    have bPose : (R t).headB=(run P c0 t).headB := congrArg Configuration.headB eq
    refine ⟨frame'.poseA,frame'.poseB,aPose.symm ▸ ownA,bPose.symm ▸ ownB,heldB t,?_,frame'.edge,frame'.oldA,?_,?_⟩
    · intro i hi
      have data:=frame'.data i hi
      change stationaryTaggedSlotData hp (viewA ((R t).tapeA (c.headA+Int.ofNat i)))=
        stationarySlotOld (by decide : 0<2) (stationarySlotWord (endB (c.tapeB (c.headB+Int.ofNat i)))
          (dataB (c.tapeB (c.headB+Int.ofNat i)))) at data
      rw [stationarySlotOld_word] at data
      exact data
    · intro z outside
      exact viewA.injective (frame'.outside z outside)
    · intro z diff
      apply grant z
      intro same
      have projected : (project (R t)).tapeA z=c0.tapeA z := by rw [eq]; exact same
      exact diff (viewA.injective projected)

end TwoTapes.Physical.Preparation
