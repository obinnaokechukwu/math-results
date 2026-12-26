module
public import WindowTexActualFirstDirectPositiveIngressTwentyFiveMaterialAndPrefixBExterior
public import WindowTexActualPreparedDepositReturnTenMaterial
public import WindowUnaryShortShelfRepack
public import WindowTexShortScaleArithmetic
public import WindowTexActualPositiveChildStartDecoderMaterial
public import WindowTexActualLateDirectChildAuthorPrefixBExteriorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original first positive direct thirty-five-mode bank,
all genuine physical stages and paid visits, actual literal protected
A tuple, child header, record and first-direct opcode. The selected
same physical raw words and original scale relations are retained. -/
theorem texActualFirstDirectPositivePreparedThirtyFiveMaterialAndPrefixBExterior {p h b r : Nat}
    (hp : 0<p) (hh : 0<h) (hb : 0<(2*(p*(UnitRulerB b)))) (hm : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hbHeader : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (home live low high originalLast guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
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
    (childWrite : ∀ i<e,grantChild (Bc+Int.ofNat i))
    (m : Nat) (eScale : e=texShortExponent s) (mScale : m=2^e)
    (lowDecode : (Fin 2 × Fin 2 × Fin 2 × Fin p × Fin h) → Bool)
    (slotLow : ∀ i≤4*m,lowDecode (texActualDonorProtectedMaterial hp hh (c.tapeA (c.headA+Int.ofNat i)))=
      decide (i=0))
    (endChart : ∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4*m then (1 : Fin 2) else 0))
    (writeRecord : Int → Prop)
    (recordA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (recordB : ∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i) ∧ writeRecord ((Bc+Int.ofNat e)+Int.ofNat i))
    (backLease : ∀ i≤e,ownsB ((Bc+Int.ofNat e)-Int.ofNat i)) :
    let hr := texEpochRecordGuidePos hg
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
    let _y := R paid

    let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let depositBody := texOriginalDirectAViewTable view
      (texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hb hm hbHeader)
    let put := fun (w : Fin (TexEpochRecordGuideSize r)) (f : Bool) =>
      stationarySlotWord (if f then (1 : Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
    let lowA := fun w=>lowDecode (texActualDonorProtectedMaterial hp hh w)
    let copyRecord := texOriginalDirectDepositLeftPlane hr depositBody lowA put
    let rewind := texActualCompletedDepositReturnEightMaterial lowA (texEpochRecordLeftRead hg)
      (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
    let startRewind : Fin 8 := phaseSpliceOldMode 4 (phaseSpliceOldMode 2 (0 : Fin 2))
    let prepare := phaseSpliceTable copyRecord rewind (1 : Fin 2) startRewind
    let reachedC := phaseSpliceNewMode 14 (phaseSpliceNewMode 9 (1:Fin 2))
    let startCopy : Fin 10 := phaseSpliceOldMode 8 (0 : Fin 2)
    let finalTable := phaseSpliceTable T prepare reachedC startCopy
    let V := run finalTable (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 11 (phaseSpliceOldCfg 4 origin)))
    let n := 4*m+1
    let tail := n+(n+n+(e+e))
    let stop := paid+tail
    let atPrepared := phaseSpliceNewMode 25 (phaseSpliceNewMode 2 (7 : Fin 8))
    let z := V stop
    (∀ t<stop,(V t).state≠atPrepared) ∧ z.state=atPrepared ∧
    z.headA=c.headA ∧ z.headB=Bc ∧
    texPositiveChildStartInReservedB hb hbHeader (stationarySlotOld hr (z.tapeB Bc))=true ∧
    unitRulerBits (stationarySlotOld hr (z.tapeB (Bc-1)))=texFirstDirectReturnCode ∧
    (∀ i<e,let w := unitRulerOld hbHeader (stationarySlotOld hr (z.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hb).token w=true ∧
      (texChildHeaderPackedWriter hb).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hb).last w=decide (i+1=e)) ∧
    (∀ i≤4*m,
      stationaryTaggedSlotData hp (unitRulerOld hb (unitRulerOld hm (unitRulerOld hbHeader
        (stationarySlotOld hr (z.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))=
      (texActualDonorProtectedMaterial hp hh (c.tapeA (c.headA+Int.ofNat i))).2.2.2.1) ∧
    (∀ w,w<Bc-1 →
      stationarySlotPayload hr (z.tapeB w)=stationarySlotPayload hr (c.tapeB w) ∧
      texHeaderBody hb (unitRulerOld hbHeader (stationarySlotOld hr (z.tapeB w)))=
        texHeaderBody hb (unitRulerOld hbHeader (stationarySlotOld hr (c.tapeB w)))) ∧
    (∀ w,texActualDonorProtectedMaterial hp hh (z.tapeA w)=
      texActualDonorProtectedMaterial hp hh (c.tapeA w)) ∧ e<s ∧ m=2^e ∧
    (∀ t≤stop,ownsA (V t).headA ∧ ownsB (V t).headB) ∧
    (∀ w,w<Bc-1 → unitRulerOld hbHeader (stationarySlotOld hr (z.tapeB w))=unitRulerOld hbHeader (stationarySlotOld hr (c.tapeB w)) ∧
      unitRulerBits (stationarySlotOld hr (z.tapeB w))=unitRulerBits (stationarySlotOld hr (c.tapeB w))) ∧
    (∀ w,w<Bc-1 → z.tapeB w=c.tapeB w) ∧
    (∀ t≤stop,∀ w,w<Bc-1 → (V t).tapeB w=c.tapeB w) := by
  intro hr H donor seek copy back author load origin parent pTime pEnd arm mark aTime aEnd rawHead head readLast
    op headCode hdr hdrSeed T R paid y view depositBody put lowA copyRecord rewind startRewind prepare reachedC startCopy
    finalTable V n tail stop atPrepared z
  obtain ⟨first,Cmode,Ca,Cb,opcode,guideHeld,bodyHeld,headerTrue,donorTrue,keptA,ingressVisits,ingressLeft,ingressPrefix⟩ :=
    texActualFirstDirectPositiveIngressTwentyFiveMaterialAndPrefixBExterior hp hh hb hbHeader hr home live low high originalLast
      guide c entry Bp Bc s e sPos pos atD span homeChart corrected header rightChart ownsA ownsB grantA
      permitCode grantChild park leaseA leaseB corridor headerLease rightLease code childRead childWrite
  let seed := phaseSpliceView (0 : Fin 2) y
  have slotLow' (i : Nat) (cap : i≤4*m) :
      lowA (seed.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    change lowDecode (texActualDonorProtectedMaterial hp hh (y.tapeA (c.headA+Int.ofNat i)))=_
    rw [keptA]
    exact slotLow i cap
  have edge (i : Nat) (cap : i≤4*m) :
      stationarySlotPayload (by decide : 0<2) (seed.tapeA (c.headA+Int.ofNat i))=
        (if i=4*m then (1 : Fin 2) else 0) := by
    have h := congrArg Prod.fst (keptA (c.headA+Int.ofNat i))
    exact h.trans (endChart i cap)
  have exponent (i : Nat) (cap : i<e) :
      let w := seed.tapeA (c.headA+Int.ofNat i)
      H.first (donor w)=decide (i=0) ∧ H.last (donor w)=decide (i+1=e) :=
    (donorTrue i cap).2
  have anchor : (Bc+Int.ofNat e)-Int.ofNat e=Bc := by omega
  obtain ⟨pFirst,pEnd,pA,pB,pTapeA,columns,exterior,recordVisits⟩ :=
    texActualPreparedDepositReturnTenMaterial hp hb hm hbHeader hg seed rfl c.headA
      (Bc+Int.ofNat e) Bc Ca Cb m e pos anchor lowA
      (fun w=>H.first (donor w)) (fun w=>H.last (donor w)) slotLow' edge exponent
      ownsA ownsB writeRecord recordA recordB (fun i cap=>(leaseA i cap).1) backLease
  let U:=run prepare (phaseSpliceOldCfg 8 seed)
  have tailPos : 0<tail := by dsimp [tail,n]; omega
  obtain ⟨allEarly,terminal,allDone,allVisits⟩ :=
    texActualMeasuredPhaseAppendMaterial T prepare (phaseSpliceOldCfg 11 (phaseSpliceOldCfg 4 origin))
      paid tail tailPos reachedC startCopy 9 Cmode first ownsA ownsB ingressVisits pFirst pEnd recordVisits
  have endEq : z=phaseSpliceNewCfg 25 (U tail) := terminal
  have outside (w : Int) (off : ∀ i≤4*m,w≠(Bc+Int.ofNat e)+Int.ofNat i) : z.tapeB w=y.tapeB w := by
    rw [endEq]
    exact exterior w off
  have headerOff (i : Nat) (cap : i<e) : ∀ j≤4*m,Bc+Int.ofNat i≠(Bc+Int.ofNat e)+Int.ofNat j := by
    intro j _
    change Bc+(i:Int)≠Bc+(e:Int)+(j:Int)
    omega
  have leftOff (w : Int) (cap : w<Bc) : ∀ j≤4*m,w≠(Bc+Int.ofNat e)+Int.ofNat j := by
    intro j _
    change w≠Bc+(e:Int)+(j:Int)
    omega
  have ltScale : e<s := by
    rw [eScale]
    unfold texShortExponent texShortScale
    have positive : 0<min s (2+s.log2/5) := Nat.lt_min.mpr ⟨sPos,by omega⟩
    omega
  refine ⟨allEarly,allDone,?_,?_,?_,?_,?_,?_,?_,?_,ltScale,mScale,allVisits,?_,?_,?_⟩
  · rw [endEq]; exact pA
  · rw [endEq]; exact pB
  · have atZero : Bc+Int.ofNat 0=Bc := Int.add_zero _
    have eq := outside (Bc+Int.ofNat 0) (headerOff 0 pos)
    rw [atZero] at eq
    rw [eq]
    have bits := headerTrue 0 pos
    rw [atZero] at bits
    change (texChildHeaderPackedWriter hb).token (unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB Bc))) &&
      (texChildHeaderPackedWriter hb).first (unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB Bc)))=true
    have token : (texChildHeaderPackedWriter hb).token
        (unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB Bc)))=true := bits.1
    have firstBit : (texChildHeaderPackedWriter hb).first
        (unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB Bc)))=true := bits.2.1
    exact (congrArg (fun w : Bool=>w && (texChildHeaderPackedWriter hb).first
      (unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB Bc)))) token).trans
        (congrArg (fun w : Bool=>true && w) firstBit)
  · rw [outside (Bc-1) (leftOff _ (by omega))]
    exact opcode
  · intro i hi
    rw [outside _ (headerOff i hi)]
    exact headerTrue i hi
  · intro i hi
    rw [endEq]
    have data := columns i hi
    rw [texActualDonorProtectedDataMaterial hp hh] at data
    exact data.trans (congrArg (fun w : Fin 2 × Fin 2 × Fin 2 × Fin p × Fin h=>w.2.2.2.1)
      (keptA (c.headA+Int.ofNat i)))
  · intro w hw
    rw [outside w (leftOff w (by omega))]
    exact ⟨guideHeld w,bodyHeld w⟩
  · intro w
    have actualA : (U tail).tapeA=y.tapeA := pTapeA
    rw [endEq]
    change texActualDonorProtectedMaterial hp hh ((U tail).tapeA w)=_
    rw [actualA]
    exact keptA w
  · intro w hw
    rw [outside w (leftOff w (by omega))]
    exact ingressLeft w hw
  · intro w hw
    rw [outside w (leftOff w (by omega))]
    apply (texEpochActualSlotSplit hr).injective
    have wholeOld : stationarySlotOld hr (y.tapeB w)=stationarySlotOld hr (c.tapeB w) := by
      calc
        stationarySlotOld hr (y.tapeB w) = unitRulerPack hbHeader
            (unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB w)))
            (unitRulerBits (stationarySlotOld hr (y.tapeB w))) := (unaryShortBaseRepack hbHeader _).symm
        _ = unitRulerPack hbHeader (unitRulerOld hbHeader (stationarySlotOld hr (c.tapeB w)))
            (unitRulerBits (stationarySlotOld hr (c.tapeB w))) := by rw [(ingressLeft w hw).1,(ingressLeft w hw).2]
        _ = stationarySlotOld hr (c.tapeB w) := unaryShortBaseRepack hbHeader _
    exact Prod.ext wholeOld (guideHeld w)

  · have retHeld:=texActualLateDepositReturnTenPrefixBExteriorMaterial hp hb hm hbHeader hg seed rfl c.headA
      (Bc+Int.ofNat e) Bc Ca Cb m e pos anchor lowA (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
      slotLow' edge exponent
    have seedEq:phaseSpliceView startCopy (R paid)=phaseSpliceOldCfg 8 seed:=rfl
    have tailHeld:∀ t≤tail,∀ w,w<Bc-1 → (run prepare (phaseSpliceView startCopy (R paid)) t).tapeB w=
        (phaseSpliceView startCopy (R paid)).tapeB w:=by
      rw [seedEq]
      intro t ht w hw
      exact retHeld t ht w (by omega)
    exact texActualLateDirectBExteriorPhaseSpliceMaterial T prepare reachedC startCopy (phaseSpliceOldCfg 11 (phaseSpliceOldCfg 4 origin))
      paid tail (Bc-1) Cmode first ingressPrefix tailHeld

end TwoTapes.Physical.Preparation
