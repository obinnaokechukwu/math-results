module
public import WindowTexActualFirstDirectPositiveFourteenMaterial
public import WindowTexActualPositiveHeaderCodeExitElevenMaterial
public import WindowTexActualMeasuredPhaseAppendMaterial
public import WindowTexActualFirstDirectHeaderAndArmPrefixBExteriorMaterial
public import WindowTexActualLateDirectBExteriorPhaseSpliceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original positive first direct record ingress: verified
fourteen-mode parent/arm followed by actual eleven-mode child
header/code1/exit on the same physical word and paid trace. -/
theorem texActualFirstDirectPositiveIngressTwentyFiveMaterialAndPrefixBExterior {p h b r : Nat}
    (hp : 0<p) (hh : 0<h) (hb : 0<(2*(p*(UnitRulerB b)))) (hbHeader : 0<TexChildHeaderAlphabet ((2*(p*(UnitRulerB b))))) (hr : 0<r)
    (home live low high originalLast guide : Fin (r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Bp Bc : Int) (s e : Nat) (sPos : 0<s) (pos : 0<e)
    (atD : c.headB=Bp+Int.ofNat s) (span : c.headB≤Bc-1)
    (homeChart : ∀ z,Bp≤z → z≤c.headB → home (c.tapeB z)=decide (z=Bp))
    (corrected : ∀ i<e,let w := c.tapeB (Bp+Int.ofNat i)
      live w=true ∧ low w=decide (i=0) ∧ high w=decide (i+1=e))
    (header : ∀ i<s,originalLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (rightChart : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB grantA permitCode grantChild : Int → Prop) (park : ownsA c.headA)
    (leaseA : ∀ i<e,ownsA (c.headA+Int.ofNat i) ∧ grantA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<e,ownsB (Bp+Int.ofNat i))
    (corridor : ∀ z,Bp≤z → z≤c.headB → ownsB z)
    (headerLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (rightLease : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z)
    (code : permitCode (Bc-1))
    (childRead : ∀ i≤e,ownsB (Bc+Int.ofNat i))
    (childWrite : ∀ i<e,grantChild (Bc+Int.ofNat i)) :
    let H := texChildHeaderPackedWriter hh
    let donor := fun w : Fin (2*TexOriginalDirectDonorA p h) =>
      texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) w)
    let seek := texOriginalWritebackParkedBLeftTable (a:=2*TexOriginalDirectDonorA p h) home
    let copy := texOriginalCorrectedDonorCopyTable live low high (texOriginalActualAWriteCorrectedDonor hp hh)
    let back := unaryShortTwoRewindTable (fun w=>H.first (donor w)) low
    let author := phaseSpliceTable copy back (1 : Fin 2) (0 : Fin 4)
    let load := phaseSpliceTable seek author (1 : Fin 2) (phaseSpliceOldMode 4 (0 : Fin 2))
    let origin := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c)
    let parent := phaseSpliceTable load (unaryBHeaderExitTable originalLast)
      (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (3 : Fin 4))) (0 : Fin 2)
    let pTime := (s+1)+(e+(e+e))+s
    let pEnd := phaseSpliceNewMode 8 (1 : Fin 2)
    let arm := texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let mark := phaseSpliceTable parent arm pEnd (0:Fin 4)
    let aTime := ((Bc-1)-c.headB).toNat+1+1
    let aEnd := phaseSpliceNewMode 10 (3:Fin 4)
    let rawHead := texActualPositiveHeaderSixMaterial hb (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
    let head := packedBFieldLiftTable rawHead hbHeader
    let readLast := fun w=>(texChildHeaderPackedWriter hb).last (unitRulerOld hbHeader w)
    let op : Table 3 (2*TexOriginalDirectDonorA p h) (TexOriginalSharedFrameB p b):=texParentFirstDirectAuthor hbHeader
    let headCode:=texOriginalFixedGuidePlaneOldTable hr (phaseSpliceTable head op (5:Fin 6) (0:Fin 3))
    let hdr:=phaseSpliceTable headCode (unaryBHeaderExitTable (fun w=>readLast (stationarySlotOld hr w)))
      (phaseSpliceNewMode 6 (2:Fin 3)) (0:Fin 2)
    let hdrSeed : Fin 11 := phaseSpliceOldMode 2 (phaseSpliceOldMode 3 (phaseSpliceOldMode 4 (0:Fin 2)))
    let T := phaseSpliceTable mark hdr aEnd hdrSeed
    let R := run T (phaseSpliceOldCfg 11 (phaseSpliceOldCfg 4 origin))
    let paid := pTime+aTime+(e+(e+e)+2+e)
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 14 (phaseSpliceNewMode 9 (1:Fin 2))) ∧
    y.state=phaseSpliceNewMode 14 (phaseSpliceNewMode 9 (1:Fin 2)) ∧
    y.headA=c.headA ∧ y.headB=Bc+Int.ofNat e ∧
    unitRulerBits (stationarySlotOld hr (y.tapeB (Bc-1)))=texFirstDirectReturnCode ∧
    (∀ z,stationarySlotPayload hr (y.tapeB z)=stationarySlotPayload hr (c.tapeB z)) ∧
    (∀ z,texHeaderBody hb (unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB z)))=
      texHeaderBody hb (unitRulerOld hbHeader (stationarySlotOld hr (c.tapeB z)))) ∧
    (∀ i<e,let w := unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hb).token w=true ∧
      (texChildHeaderPackedWriter hb).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hb).last w=decide (i+1=e)) ∧
    (∀ i<e,let w := donor (y.tapeA (c.headA+Int.ofNat i))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (∀ z,texActualDonorProtectedMaterial hp hh (y.tapeA z)=
      texActualDonorProtectedMaterial hp hh (c.tapeA z)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ z,z<Bc-1 → unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB z))=unitRulerOld hbHeader (stationarySlotOld hr (c.tapeB z)) ∧
      unitRulerBits (stationarySlotOld hr (y.tapeB z))=unitRulerBits (stationarySlotOld hr (c.tapeB z))) ∧
    (∀ t≤paid,∀ w,w<Bc-1 → (R t).tapeB w=c.tapeB w) := by
  intro H donor seek copy back author load origin parent pTime pEnd arm mark aTime aEnd
    rawHead head readLast op headCode hdr hdrSeed T R paid y
  let U:=run mark (phaseSpliceOldCfg 4 origin)
  let p:=pTime+aTime
  let v:=phaseSpliceView (0:Fin 2) (U p)
  have ownBc : ownsB Bc := by
    have w:=childRead 0 (Nat.zero_le _)
    change ownsB (Bc+0) at w
    rw [Int.add_zero] at w
    exact w
  obtain ⟨oldEarly,oldHit,aA,aB,aTapeB,donorChart,protectA,oldVisits⟩ :=
    texActualFirstDirectPositiveFourteenMaterial hp hh hr home live low high originalLast guide c entry Bp Bc
      s e sPos pos atD span homeChart corrected header rightChart ownsA ownsB grantA park leaseA leaseB
      corridor headerLease rightLease ownBc
  have vcA : v.headA=c.headA := aA
  have vcB : v.headB=Bc := aB
  have hChart (i : Nat) (hi : i<e) :
      H.first (donor (v.tapeA (v.headA+Int.ofNat i)))=decide (i=0) ∧
      H.last (donor (v.tapeA (v.headA+Int.ofNat i)))=decide (i+1=e) := by
    rw [vcA]
    exact (donorChart i hi).2
  have hRead (i : Nat) (hi : i<e) : ownsA (v.headA+Int.ofNat i) := by rw [vcA]; exact (leaseA i hi).1
  have hWrite (i : Nat) (hi : i<e) : ownsB (v.headB+Int.ofNat i) ∧ grantChild (v.headB+Int.ofNat i) := by
    rw [vcB]
    exact ⟨childRead i hi.le,childWrite i hi⟩
  have hCorridor (i : Nat) (hi : i≤e) : ownsB (v.headB+Int.ofNat i) := by rw [vcB]; exact childRead i hi
  obtain ⟨hFirst,hMode,hA,hB,heldA,codeHold,guideHold,rawHold,letters,hLeft,hVisits⟩ :=
    texActualPositiveHeaderCodeExitElevenMaterial hb hbHeader hr
      (fun w=>H.first (donor w)) (fun w=>H.last (donor w)) v e pos rfl hChart
      ownsA ownsB grantChild permitCode hRead hWrite (vcA.symm ▸ park) (vcB.symm ▸ ownBc)
      (by rw [vcB]; exact rightLease (Bc-1) span le_rfl)
      (by rw [vcB]; exact code) hCorridor
  let q:=e+(e+e)+2+e
  let Y:=run hdr (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 4 v)))
  have qPos : 0<q := by dsimp [q]; omega
  obtain ⟨first,finish,mode,visits⟩ :=
    texActualMeasuredPhaseAppendMaterial mark hdr (phaseSpliceOldCfg 4 origin) p q qPos aEnd hdrSeed 10
      oldHit oldEarly ownsA ownsB oldVisits hFirst hMode hVisits
  have endEq : y=phaseSpliceNewCfg 14 (Y q) := finish
  have mappedA : (phaseSpliceNewCfg 14 (Y q)).tapeA=v.tapeA := heldA
  refine ⟨first,mode,?_,?_,?_,?_,?_,?_,?_,?_,visits,?_,?_⟩
  · rw [endEq]; exact hA.trans vcA
  · rw [endEq]; exact hB.trans (congrArg (fun z=>z+Int.ofNat e) vcB)
  · rw [endEq,←vcB]; exact codeHold
  · intro w
    rw [endEq]
    exact (guideHold w).trans (congrArg (stationarySlotPayload hr) (congrFun aTapeB w))
  · intro w
    rw [endEq]
    exact (rawHold w).trans (congrArg (fun w=>texHeaderBody hb (unitRulerOld hbHeader (stationarySlotOld hr w))) (congrFun aTapeB w))
  · intro i hi
    rw [endEq,←vcB]
    exact letters i hi
  · intro i hi
    rw [endEq,mappedA]
    exact donorChart i hi
  · intro w
    rw [endEq,mappedA]
    exact protectA w
  · intro w hw
    rw [endEq]
    have h:=hLeft w (by rw [vcB]; exact hw)
    have same : v.tapeB=c.tapeB := aTapeB
    change unitRulerOld hbHeader (stationarySlotOld hr ((Y q).tapeB w))=
      unitRulerOld hbHeader (stationarySlotOld hr (v.tapeB w)) ∧
      unitRulerBits (stationarySlotOld hr ((Y q).tapeB w))=unitRulerBits (stationarySlotOld hr (v.tapeB w)) at h
    rw [same] at h
    exact h

  · obtain ⟨_,pFirst,pAt,_,_,_,_⟩:=
      texOriginalActualLaterDirectDonorAndOriginalParentExit hp hh home live low high c entry Bp s e pos
        atD homeChart corrected ownsA ownsB grantA park leaseA leaseB corridor sPos originalLast header headerLease
    have pHit:(run parent origin pTime).state=pEnd:=congrArg Configuration.state pAt
    have parentEcho:=texActualLatePositiveParentDonorPrefixBEchoMaterial hp hh home live low high originalLast c
    have parentHeld (t:Nat)(_ht:t≤pTime)(w:Int)(_hw:w<Bc-1):(run parent origin t).tapeB w=origin.tapeB w:=
      congrFun (parentEcho t) w
    have armHeld (t:Nat)(_ht:t≤aTime)(w:Int)(_hw:w<Bc-1):
        (run arm (phaseSpliceView (0:Fin 4) (run parent origin pTime)) t).tapeB w=
        (phaseSpliceView (0:Fin 4) (run parent origin pTime)).tapeB w:=
      congrFun (texActualFirstDirectArmWholeBEchoMaterial guide _ t) w
    have markHeld:=texActualLateDirectBExteriorPhaseSpliceMaterial parent arm pEnd (0:Fin 4) origin pTime aTime
      (Bc-1) pHit pFirst parentHeld armHeld
    have bh:Bc-1≤v.headB-1:=by rw [vcB]
    have hHeld:=texActualFirstDirectHeaderElevenPrefixBExteriorMaterial hb hbHeader hr
      (fun w=>H.first (donor w)) (fun w=>H.last (donor w)) v e pos rfl hChart (Bc-1) bh
    have seedEq:phaseSpliceView hdrSeed (U p)=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 4 v)):=rfl
    have hdrHeld:∀ t≤q,∀ w,w<Bc-1 → (run hdr (phaseSpliceView hdrSeed (U p)) t).tapeB w=(phaseSpliceView hdrSeed (U p)).tapeB w:=by
      rw [seedEq]; exact hHeld
    exact texActualLateDirectBExteriorPhaseSpliceMaterial mark hdr aEnd hdrSeed (phaseSpliceOldCfg 4 origin)
      p q (Bc-1) oldHit oldEarly markHeld hdrHeld

end TwoTapes.Physical.Preparation
