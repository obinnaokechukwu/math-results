module
public import WindowTexOriginalActualLaterDirectDonorAndOriginalParentExit
public import WindowTexActualParentDonorExitProtectedVisitsMaterial
public import WindowTexActualLateDirectIngressCodeThreeMaterial
public import WindowTexActualLatePositiveHeaderEightMaterial
public import WindowTexActualMeasuredPhaseAppendMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected late positive inlet, 10+4+8 modes:
pay original parent donor/exit, code3 ingress, then actual positive
header on the very same child. No supplied new child field or future state. -/
theorem texActualLateDirectPositiveThroughRecordIngressMaterial {p h b r : Nat}
    (hp : 0<p) (hh : 0<h) (hb : 0<b) (hbHeader : 0<TexChildHeaderAlphabet b) (hr : 0<r)
    (home live low high originalLast guide : Fin (r*UnitRulerB (TexChildHeaderAlphabet b)) → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (r*UnitRulerB (TexChildHeaderAlphabet b)))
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
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 14 (7:Fin 8)) ∧
    y.state=phaseSpliceNewMode 14 (7:Fin 8) ∧
    y.headA=c.headA ∧ y.headB=Bc+Int.ofNat e ∧
    unitRulerBits (stationarySlotOld hr (y.tapeB (Bc-1)))=texLateDirectReturnCode ∧
    (∀ z,stationarySlotPayload hr (y.tapeB z)=stationarySlotPayload hr (c.tapeB z)) ∧
    (∀ z,texHeaderBody hb (unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB z)))=
      texHeaderBody hb (unitRulerOld hbHeader (stationarySlotOld hr (c.tapeB z)))) ∧
    (∀ i<e,let w := unitRulerOld hbHeader (stationarySlotOld hr (y.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hb).token w=true ∧
      (texChildHeaderPackedWriter hb).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hb).last w=decide (i+1=e)) ∧
    (∀ i<e,let w := donor (y.tapeA (c.headA+Int.ofNat i))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (∀ z,texActualDonorProtectedMaterial hp hh (y.tapeA z)=texActualDonorProtectedMaterial hp hh (c.tapeA z)) ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro H donor seek copy back author load origin parent pTime pEnd arm mark aTime aEnd hdr hdrSeed T R paid y
  let p := run parent origin pTime
  obtain ⟨_,pFirst,pAt,pToken,_,_,_⟩ :=
    texOriginalActualLaterDirectDonorAndOriginalParentExit hp hh home live low high c entry Bp s e pos
      atD homeChart corrected ownsA ownsB grantA park leaseA leaseB corridor sPos originalLast header headerLease
  obtain ⟨protectedA,pVisits⟩ :=
    texActualParentDonorExitProtectedVisitsMaterial hp hh home live low high c entry Bp s e pos
      atD homeChart corrected ownsA ownsB grantA park leaseA leaseB corridor sPos originalLast header headerLease
  let z := phaseSpliceView (0 : Fin 2) p
  have pA : p.headA=c.headA := congrArg Configuration.headA pAt
  have pB : p.headB=c.headB := congrArg Configuration.headB pAt
  have pTapeB : p.tapeB=c.tapeB := congrArg Configuration.tapeB pAt
  have zA : z.headA=c.headA := pA
  have zB : z.headB=c.headB := pB
  have zTapeB : z.tapeB=c.tapeB := pTapeB
  have zChart (w : Int) (lo : c.headB≤w) (hi : w≤Bc-1) :
      guide (z.tapeB w)=decide (w=Bc-1) := by rw [zTapeB]; exact rightChart w lo hi
  have ownBc : ownsB Bc := by
    have h := childRead 0 (Nat.zero_le _)
    change ownsB (Bc+0) at h
    rw [Int.add_zero] at h
    exact h
  obtain ⟨aFirst,aAt,aVisits,aCode,aGuide,aBody,_⟩ :=
    texOriginalLateDirectFromStationaryActuallyAuthorsAndEntersBc hbHeader hr guide z rfl c.headB Bc zB span
      zChart ownsA ownsB permitCode (zA.symm ▸ park) rightLease ownBc code
  let a := run arm (phaseSpliceOldCfg 2 z) aTime
  have aState : a.state=phaseSpliceNewMode 2 (1 : Fin 2) := congrArg Configuration.state aAt
  have aA : a.headA=c.headA := (congrArg Configuration.headA aAt).trans zA
  have aB : a.headB=Bc := congrArg Configuration.headB aAt
  have aTapeA : a.tapeA=p.tapeA := congrArg Configuration.tapeA aAt
  let U := run mark (phaseSpliceOldCfg 4 origin)
  have init : phaseSpliceView (phaseSpliceOldMode 2 (0 : Fin 2)) p=phaseSpliceOldCfg 2 z := rfl
  have pHit : p.state=pEnd := congrArg Configuration.state pAt
  obtain ⟨markFirst,markAt,markHit,markVisits⟩ :=
    texActualMeasuredPhaseAppendMaterial parent arm origin pTime aTime (by dsimp [aTime]; omega)
      pEnd (phaseSpliceOldMode 2 (0:Fin 2)) (phaseSpliceNewMode 2 (1:Fin 2))
      pHit pFirst ownsA ownsB pVisits
      (by rw [init]; exact aFirst) (by rw [init]; exact aState) (by rw [init]; exact aVisits)
  have markFinish : U (pTime+aTime)=phaseSpliceNewCfg 10 a := by
    exact markAt.trans (congrArg (fun x=>phaseSpliceNewCfg 10 (run arm x aTime)) init)
  let v := phaseSpliceView (0 : Fin 2) a
  have chart (i : Nat) (cap : i<e) :
      H.first (donor (v.tapeA (v.headA+Int.ofNat i)))=decide (i=0) ∧
      H.last (donor (v.tapeA (v.headA+Int.ofNat i)))=decide (i+1=e) := by
    change H.first (donor (a.tapeA (a.headA+Int.ofNat i)))=_ ∧ H.last (donor (a.tapeA (a.headA+Int.ofNat i)))=_
    rw [aTapeA,aA]
    exact (pToken i cap).2
  have ownV : ownsA v.headA := aA.symm ▸ park
  have readV (i : Nat) (cap : i≤e) : ownsB (v.headB+Int.ofNat i) := by
    change ownsB (a.headB+Int.ofNat i)
    rw [aB]
    exact childRead i cap
  have grantV (i : Nat) (cap : i<e) : ownsB (v.headB+Int.ofNat i) ∧ grantChild (v.headB+Int.ofNat i) := by
    change ownsB (a.headB+Int.ofNat i) ∧ grantChild (a.headB+Int.ofNat i)
    rw [aB]
    exact ⟨childRead i (Nat.le_of_lt cap),childWrite i cap⟩
  obtain ⟨hFirst,hMode,hA,hB,hTapeA,guideHold,codeHold,rawHold,letters,_outside,hVisits⟩ :=
    texActualLatePositiveHeaderEightMeasuredMaterial hb hbHeader hr (fun w=>H.first (donor w))
      (fun w=>H.last (donor w)) v e pos rfl chart ownsA ownsB grantChild
      (fun i hi=>aA.symm ▸ (leaseA i hi).1) grantV ownV readV
  have hdrInit : phaseSpliceView hdrSeed (U (pTime+aTime))=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 v) := by
    rw [markFinish]
    rfl
  obtain ⟨wholeFirst,wholeAt,wholeHit,wholeVisits⟩ :=
    texActualMeasuredPhaseAppendMaterial mark hdr (phaseSpliceOldCfg 4 origin)
      (pTime+aTime) (e+(e+e)+e) (by omega) aEnd hdrSeed (7:Fin 8)
      markHit markFirst ownsA ownsB markVisits
      (by rw [hdrInit]; exact hFirst) (by rw [hdrInit]; exact hMode) (by rw [hdrInit]; exact hVisits)
  have finish : y=phaseSpliceNewCfg 14
      (run hdr (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 v)) (e+(e+e)+e)) :=
    wholeAt.trans (congrArg (fun x=>phaseSpliceNewCfg 14 (run hdr x (e+(e+e)+e))) hdrInit)
  have Aheld : y.tapeA=p.tapeA := (congrArg Configuration.tapeA finish).trans (hTapeA.trans aTapeA)
  refine ⟨wholeFirst,wholeHit,?_,?_,?_,?_,?_,?_,?_,?_,wholeVisits⟩
  · rw [finish]; exact hA.trans aA
  · rw [finish]; exact hB.trans (congrArg (fun z : Int=>z+Int.ofNat e) aB)
  · rw [finish]; exact (codeHold (Bc-1)).trans aCode
  · intro z; rw [finish]
    exact (guideHold z).trans ((aGuide z).trans (congrArg (stationarySlotPayload hr) (congrFun zTapeB z)))
  · intro z; rw [finish]
    exact (rawHold z).trans (congrArg (texHeaderBody hb)
      ((aBody z).trans (congrArg (fun w=>unitRulerOld hbHeader (stationarySlotOld hr w)) (congrFun zTapeB z))))
  · intro i cap; rw [finish,←aB]; exact letters i cap
  · intro i cap; rw [Aheld]; exact pToken i cap
  · intro z; rw [Aheld]; exact protectedA z

end TwoTapes.Physical.Preparation
