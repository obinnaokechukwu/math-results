module
public import WindowTexActualLateDirectPositiveThroughRecordIngressMaterial
public import WindowTexActualPreparedDepositReturnTenMaterial
public import WindowTexActualPreparedDepositReturnTenRecordEndMaterial
public import WindowTexActualPreparedDepositReturnTenRecordLeftMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual late positive 32-mode bank: the reached physical record
origin is the seed for the genuine deposit+return10. The authored
record-left/end and child header are retained on the same paid run.
No future child configuration or guessed old source alias. -/
theorem texActualLateDirectPositiveThirtyTwoMeasuredMaterial {p h b r : Nat}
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
    (m : Nat)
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
    let arm := phaseSpliceTable (texOriginalRetainedSeekParentRight guide)
      (texOriginalLateDirectIngressAuthor hbHeader hr) (1 : Fin 2) (0 : Fin 2)
    let mark := phaseSpliceTable parent arm pEnd (phaseSpliceOldMode 2 (0 : Fin 2))
    let aTime := ((Bc-1)-c.headB).toNat+1+1
    let aEnd := phaseSpliceNewMode 10 (phaseSpliceNewMode 2 (1 : Fin 2))
    let hdr := texActualLatePositiveHeaderEightTableMaterial hb hbHeader hr (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
    let hdrSeed : Fin 8 := phaseSpliceOldMode 2 (phaseSpliceOldMode 4 (0 : Fin 2))
    let T := phaseSpliceTable mark hdr aEnd hdrSeed
    let R := run T (phaseSpliceOldCfg 8 (phaseSpliceOldCfg 4 origin))
    let paid := pTime+aTime+(e+(e+e)+e)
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
    let reachedC := phaseSpliceNewMode 14 (7:Fin 8)
    let startCopy : Fin 10 := phaseSpliceOldMode 8 (0 : Fin 2)
    let finalTable := phaseSpliceTable T prepare reachedC startCopy
    let V := run finalTable (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 8 (phaseSpliceOldCfg 4 origin)))
    let n := 4*m+1
    let tail := n+(n+n+(e+e))
    let stop := paid+tail
    let atPrepared := phaseSpliceNewMode 22 (9:Fin 10)
    let z := V stop
    (∀ t<stop,(V t).state≠atPrepared) ∧ z.state=atPrepared ∧
    z.headA=c.headA ∧ z.headB=Bc ∧
    unitRulerBits (stationarySlotOld hr (z.tapeB (Bc-1)))=texLateDirectReturnCode ∧
    (∀ i<e,let w := unitRulerOld hbHeader (stationarySlotOld hr (z.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hb).token w=true ∧
      (texChildHeaderPackedWriter hb).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hb).last w=decide (i+1=e)) ∧
    (∀ i≤4*m,stationaryTaggedSlotData hp (texHeaderBody hb
      (unitRulerOld hbHeader (stationarySlotOld hr (z.tapeB (Bc+Int.ofNat e+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (c.headA+Int.ofNat i))) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (z.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hb (unitRulerOld hm (unitRulerOld hbHeader
      (stationarySlotOld hr (z.tapeB (Bc+Int.ofNat e+Int.ofNat i))))))=(if i=4*m then (1:Fin 2) else 0)) ∧
    (∀ z',texActualDonorProtectedMaterial hp hh (z.tapeA z')=texActualDonorProtectedMaterial hp hh (c.tapeA z')) ∧
    ∀ t≤stop,ownsA (V t).headA ∧ ownsB (V t).headB := by
  intro hr H donor seek copy back author load origin parent pTime pEnd arm mark aTime aEnd
    hdr hdrSeed T R paid y view depositBody put lowA copyRecord rewind startRewind prepare reachedC startCopy
    finalTable V n tail stop atPrepared z
  obtain ⟨first,Cmode,Ca,Cb,opcode,_,_,headerTrue,donorTrue,keptA,firstVisits⟩ :=
    texActualLateDirectPositiveThroughRecordIngressMaterial hp hh hb hbHeader hr home live low high originalLast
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
    have eq := congrArg Prod.fst (keptA (c.headA+Int.ofNat i))
    exact eq.trans (endChart i cap)
  have exponent (i : Nat) (cap : i<e) :
      let w := seed.tapeA (c.headA+Int.ofNat i)
      H.first (donor w)=decide (i=0) ∧ H.last (donor w)=decide (i+1=e) :=
    (donorTrue i cap).2
  have anchor : Bc+Int.ofNat e-Int.ofNat e=Bc := Int.add_sub_cancel _ _
  obtain ⟨pFirst,pHit,pA,pB,pTapeA,cols,outside,pVisits⟩ :=
    texActualPreparedDepositReturnTenMaterial hp hb hm hbHeader hg seed rfl c.headA (Bc+Int.ofNat e) Bc
      Ca Cb m e pos anchor lowA (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
      slotLow' edge exponent ownsA ownsB writeRecord recordA recordB (fun i cap=>(leaseA i cap).1) backLease
  have left :=
    texActualPreparedDepositReturnTenRecordLeftMaterial hp hb hm hbHeader hg seed rfl c.headA (Bc+Int.ofNat e) Bc
      Ca Cb m e pos anchor lowA (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
      slotLow' edge exponent ownsA ownsB writeRecord recordA recordB (fun i cap=>(leaseA i cap).1) backLease
  have last :=
    texActualPreparedDepositReturnTenRecordEndMaterial hp hb hm hbHeader hg seed rfl c.headA (Bc+Int.ofNat e) Bc
      Ca Cb m e pos anchor lowA (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
      slotLow' edge exponent ownsA ownsB writeRecord recordA recordB (fun i cap=>(leaseA i cap).1) backLease
  have initSeed : phaseSpliceView startCopy y=phaseSpliceOldCfg 8 seed := rfl
  obtain ⟨early,finish,hit,visits⟩ :=
    texActualMeasuredPhaseAppendMaterial T prepare (phaseSpliceOldCfg 8 (phaseSpliceOldCfg 4 origin)) paid tail
      (by dsimp [tail,n]; omega) reachedC startCopy (9:Fin 10) Cmode first ownsA ownsB firstVisits
      (by rw [initSeed]; exact pFirst) (by rw [initSeed]; exact pHit) (by rw [initSeed]; exact pVisits)
  let endLocal := run prepare (phaseSpliceOldCfg 8 seed) tail
  have terminal : z=phaseSpliceNewCfg 22 endLocal :=
    finish.trans (congrArg (fun x=>phaseSpliceNewCfg 22 (run prepare x tail)) initSeed)
  have keepWord (w : Int) (away : ∀ i≤4*m,w≠Bc+Int.ofNat e+Int.ofNat i) : z.tapeB w=y.tapeB w := by
    exact (congrArg (fun x=>x.tapeB w) terminal).trans (outside w away)
  have keepOp : z.tapeB (Bc-1)=y.tapeB (Bc-1) := keepWord _ (by
    intro i hi
    have en : 0≤Int.ofNat e:=Int.natCast_nonneg _
    have ii : 0≤Int.ofNat i:=Int.natCast_nonneg _
    omega)
  refine ⟨early,hit,?_,?_,?_,?_,?_,?_,?_,?_,visits⟩
  · exact (congrArg Configuration.headA terminal).trans pA
  · exact (congrArg Configuration.headB terminal).trans pB
  · rw [keepOp]; exact opcode
  · intro i cap
    have keep : z.tapeB (Bc+Int.ofNat i)=y.tapeB (Bc+Int.ofNat i) := keepWord _ (by
      intro j hj
      have h : Int.ofNat i<Int.ofNat e := Int.ofNat_lt.mpr cap
      have nn : 0≤Int.ofNat j:=Int.natCast_nonneg _
      omega)
    rw [keep]
    exact headerTrue i cap
  · intro i cap
    rw [terminal]
    have held : texActualGuidedDepositDataMaterial hp (seed.tapeA (c.headA+Int.ofNat i))=
        texActualGuidedDepositDataMaterial hp (c.tapeA (c.headA+Int.ofNat i)) := by
      rw [texActualDonorProtectedDataMaterial hp hh,texActualDonorProtectedDataMaterial hp hh]
      exact congrArg (fun t=>t.2.2.2.1) (keptA _)
    exact (cols i cap).trans held
  · intro i cap; rw [terminal]; exact left i cap
  · intro i cap; rw [terminal]; exact last i cap
  · intro z'
    have ent : z.tapeA=seed.tapeA := (congrArg Configuration.tapeA terminal).trans pTapeA
    rw [ent]
    exact keptA z'

end TwoTapes.Physical.Preparation
