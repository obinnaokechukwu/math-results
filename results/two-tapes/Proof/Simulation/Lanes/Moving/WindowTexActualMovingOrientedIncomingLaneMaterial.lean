module
public import WindowTexActualMovingOrientedChildLeftAuthorMaterial
public import WindowTexActualMovingOrientedChildCaptureMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual incoming lane from reached physical W head mark after
the sign reserve read. The true signed two-pair author places
child logical-left (physical high on a negative lane); its actual
producing row enters the literal signed W→A capture. The retained
guide remains on B for the real later child return. All staged
columns are in the child's original increasing absolute order. -/
theorem texActualMovingOrientedIncomingLaneMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (low high : Fin (TexActualSuccessShiftA p a)→Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (W center : Int) (m h : Nat) (mp : 0<m)
    (v : TexActualVirtualRecordMaterial k g)
    (within : 2*m≤h ∧ h≤4*m)
    (atHead : c.headB=W+Int.ofNat h)
    (headValue : texActualOrientedWindowColumnMaterial center m reverse h=v.head lane)
    (wChart : ∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤6*m,ownsB (W+Int.ofNat i))
    (grant : writesB (W+Int.ofNat (if reverse then h+2*m else h-2*m))) :
    let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
      low high (texActualDetectorCaptureMotion (!reverse)) .stay true false
    let author := phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
      (texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane true)
      (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin 2)
    let capture := texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg reverse
      (texEpochSlotOneWindowCap (p:=p) (a:=a))
    let T := phaseSpliceTable author capture (phaseSpliceNewMode 8 (1:Fin 2)) (0:Fin 2)
    let seed := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))
    let paid := 4*m+1+(4*m+1)
    let R := run T seed
    let y := R paid
    let cue := W+Int.ofNat (if reverse then h+2*m else h-2*m)
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 10 (1:Fin 2)) ∧ y.state=phaseSpliceNewMode 10 (1:Fin 2) ∧
    y.headA=c.headA+Int.ofNat (4*m) ∧ y.headB=texActualDetectorCaptureAddress reverse cue (4*m) ∧
    texEpochLaneGuideRead D hg (y.tapeB cue) lane.castSucc=true ∧
    (∀ i≤4*m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      (v.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) ∧
    (∀ z,z≠cue→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro pair author capture T seed paid R y cue
  have move (i : Nat) (hi : i≤2*m) : ownsB (texActualDetectorCaptureAddress (!reverse) c.headB i) := by
    rw [atHead]
    cases reverse
    · change ownsB (W+Int.ofNat h-Int.ofNat i)
      have eq : W+Int.ofNat h-Int.ofNat i=W+Int.ofNat (h-i) := by
        change W+(h:Int)-(i:Int)=W+((h-i:Nat):Int)
        omega
      rw [eq]
      exact leaseB _ (by omega)
    · change ownsB (W+Int.ofNat h+Int.ofNat i)
      have eq : W+Int.ofNat h+Int.ofNat i=W+Int.ofNat (h+i) := by
        change W+(h:Int)+(i:Int)=W+((h+i:Nat):Int)
        omega
      rw [eq]
      exact leaseB _ (by omega)
  have cueEq : texActualDetectorCaptureAddress (!reverse) c.headB (2*m)=cue := by
    rw [atHead]
    exact texActualMovingOrientedChildStartFromHeadMaterial W m h reverse within
  have grant' : writesB (texActualDetectorCaptureAddress (!reverse) c.headB (2*m)) := by rw [cueEq]; exact grant
  obtain ⟨early,mode,aa,bb,ta,marked,outside,other,leftHeld,rawHeld,visits⟩ :=
    texActualMovingOrientedChildLeftAuthorsMaterial D hg lane reverse low high c entry m mp short ownsA ownsB writesB
      (fun i hi=>(leaseA i (by omega)).1) move grant'
  let n := m+m+(m+m)+1
  let start := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c))
  let reached := run author start n
  have measuredA : TexOriginalMeasuredWriteBank author start n reached ownsA ownsB := by
    refine ⟨?_,rfl,visits⟩
    change ∀ t<n,(run author start t).state≠(run author start n).state
    rw [mode]; exact early
  let x := phaseSpliceView (0:Fin 2) reached
  have xA : x.headA=c.headA := aa
  have xB : x.headB=cue := bb.trans cueEq
  have xTape : x.tapeA=c.tapeA := ta
  have current (i : Nat) (hi : i≤6*m) : texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (W+Int.ofNat i))) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)) :=
    (congrArg (fun w=>texActualDetectorRawBLaneWord hp hd hh hr E w lane) (rawHeld _)).trans (wChart i hi)
  have xCap (i : Nat) (hi : i≤4*m) : texEpochSlotOneWindowCap (x.tapeA (x.headA+Int.ofNat i))=decide (i=4*m) := by
    rw [xTape,xA]; exact cap i hi
  have xLease (i : Nat) (hi : i≤4*m) : ownsA (x.headA+Int.ofNat i) ∧ writesA (x.headA+Int.ofNat i) := by rw [xA]; exact leaseA i hi
  obtain ⟨cEarly,cMode,cA,cB,cRaw,cData,cVisit,cProtected,cOther,_⟩ :=
    texActualMovingOrientedChildCaptureMaterial hp hd hh hr hg E lane reverse x rfl W center m h v within headValue xB current
      xCap ownsA ownsB writesA xLease leaseB
  let out := run capture x (4*m+1)
  have outA : out.headA=x.headA+Int.ofNat (4*m) := cA
  have outB : out.headB=texActualDetectorCaptureAddress reverse x.headB (4*m) := cB
  have outRaw : out.tapeB=x.tapeB := cRaw
  have measuredC : TexOriginalMeasuredWriteBank capture x (4*m+1) out ownsA ownsB := by
    refine ⟨?_,rfl,cVisit⟩
    change ∀ t<4*m+1,(run capture x t).state≠(run capture x (4*m+1)).state
    rw [cMode]; intro t ht; rw [cEarly t ht]; decide
  have full := texOriginalMeasuredWriteBankAppend author capture start reached (0:Fin 2) out n (4*m+1)
    (Nat.succ_pos _) ownsA ownsB measuredA measuredC
  rw [mode] at full
  have bill : paid=n+(4*m+1) := by dsimp [paid,n]; omega
  have endExact : y=phaseSpliceNewCfg 10 out := by
    change R paid=_
    rw [bill]
    exact full.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have f := full.first
    rw [show (phaseSpliceNewCfg 10 out).state=phaseSpliceNewMode 10 (1:Fin 2) from congrArg (phaseSpliceNewMode 10) cMode] at f
    intro t ht; exact f t (by rwa [←bill])
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 10) cMode
  · rw [endExact]
    change out.headA=c.headA+Int.ofNat (4*m)
    rw [outA,xA]
  · rw [endExact]
    change out.headB=texActualDetectorCaptureAddress reverse cue (4*m)
    rw [outB,xB]
  · rw [endExact]
    change texEpochLaneGuideRead D hg (out.tapeB cue) lane.castSucc=true
    rw [outRaw,←cueEq]
    exact marked
  · intro i hi; rw [endExact,←xA]; exact cData i hi
  · intro z hz; rw [endExact]
    change out.tapeB z=c.tapeB z
    rw [outRaw]
    exact outside z (by rw [cueEq]; exact hz)
  · intro z j hj; rw [endExact]
    change texEpochLaneGuideRead D hg (out.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j
    rw [outRaw]
    exact other z j hj
  · intro z; rw [endExact]
    change texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)
    rw [outRaw]
    exact leftHeld z
  · intro z; rw [endExact]
    change stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)
    rw [outRaw]
    exact rawHeld z
  · intro z; rw [endExact]; exact (cProtected (4*m+1) z).trans (by rw [xTape])
  · intro j hj z; rw [endExact]; exact (cOther j hj (4*m+1) z).trans (by rw [xTape])
  · intro t ht; exact full.visits t (by rwa [←bill])

end TwoTapes.Physical.Preparation
