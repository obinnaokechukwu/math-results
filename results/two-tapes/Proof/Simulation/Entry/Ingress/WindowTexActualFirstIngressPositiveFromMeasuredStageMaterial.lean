module
public import WindowTexActualFirstDirectPositiveThirtyFiveNamedMeasuredMaterial
public import WindowTexActualFirstIngressPositiveMeasuredMountMaterial
public import WindowTexActualFirstIngressOtherTerminalExcludedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real positive first-direct ingress. The local input is the exact
physical retag of the measured stage, and the chosen positive bank
is the literal 35-mode table. Its true parent donor/header, code,
deposit-return and all visit facts are derived from that measured
bank; no supplied branch execution or future stop. -/
theorem texActualFirstIngressPositiveFromMeasuredStageMaterial {p h b k r : Nat}
    (hp : 0<p) (hh : 0<h) (hb : 0<(2*(p*(UnitRulerB b)))) (hm : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hbHeader : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (home live low high originalLast guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (2*TexOriginalDirectDonorA p h)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (pickHigh : Fin (2*TexOriginalDirectDonorA p h) → Bool)
    (choice : C.choose=texActualFirstIngressChoiceTableMaterial pickHigh)
    (init : Configuration (texActualR6FirstDirectStageModeCountMaterial k) (2*TexOriginalDirectDonorA p h)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (stagePaid : Nat)
    (earlier : ∀ t<stagePaid,(run C.stage init t).state≠
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (hit : (run C.stage init stagePaid).state=
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (cActual : c=phaseSpliceView (0:Fin 2) (run C.stage init stagePaid)) (Bp Bc : Int) (s e : Nat) (sPos : 0<s) (pos : 0<e)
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
    (backLease : ∀ i≤e,ownsB ((Bc+Int.ofNat e)-Int.ofNat i))
    (positiveTable : C.positive=texActualFirstDirectPositiveThirtyFiveBankMaterial hp hh hb hm hbHeader hg
      home live low high originalLast guide lowDecode)
    (choiceChart : ∀ i<2^e,pickHigh (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=2^e))
    (stageVisits : ∀ t≤stagePaid,ownsA (run C.stage init t).headA ∧ ownsB (run C.stage init t).headB) :
    let hr := texEpochRecordGuidePos hg
    let pTime := (s+1)+(e+(e+e))+s
    let aTime := ((Bc-1)-c.headB).toNat+1+1
    let paid := pTime+aTime+(e+(e+e)+2+e)
    let n := 4*m+1
    let tail := n+(n+n+(e+e))
    let localPaid := paid+tail
    let total:=stagePaid+1+localPaid
    let R:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 init)))
    let out:=R total
    (∀ t<total,(R t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (R t).state≠texActualR6FirstDirectZeroTerminalMaterial k) ∧
    out.state=texActualR6FirstDirectPositiveTerminalMaterial k ∧
    out.headA=c.headA ∧ out.headB=Bc ∧
    texPositiveChildStartInReservedB hb hbHeader (stationarySlotOld hr (out.tapeB Bc))=true ∧
    unitRulerBits (stationarySlotOld hr (out.tapeB (Bc-1)))=texFirstDirectReturnCode ∧
    (∀ i<e,let w:=unitRulerOld hbHeader (stationarySlotOld hr (out.tapeB (Bc+Int.ofNat i)))
      (texChildHeaderPackedWriter hb).token w=true ∧
      (texChildHeaderPackedWriter hb).first w=decide (i=0) ∧
      (texChildHeaderPackedWriter hb).last w=decide (i+1=e)) ∧
    (∀ i≤4*m,stationaryTaggedSlotData hp (unitRulerOld hb (unitRulerOld hm (unitRulerOld hbHeader
      (stationarySlotOld hr (out.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))=
      (texActualDonorProtectedMaterial hp hh (c.tapeA (c.headA+Int.ofNat i))).2.2.2.1) ∧
    (∀ w,texActualDonorProtectedMaterial hp hh (out.tapeA w)=texActualDonorProtectedMaterial hp hh (c.tapeA w)) ∧
    (∀ z,z<Bc-1 → out.tapeB z=c.tapeB z) ∧
    ∀ t≤total,ownsA (R t).headA ∧ ownsB (R t).headB := by
  subst c
  intro hr pTime aTime paid n tail localPaid total R out
  let y:=run C.stage init stagePaid
  let start:=phaseSpliceView (0:Fin 2) y
  let seed:=phaseSpliceView (0:Fin 35) y
  let V:=texActualFirstDirectPositiveThirtyFiveBankMaterial hp hh hb hm hbHeader hg home live low high originalLast guide lowDecode
  let W:=run V seed
  obtain ⟨pFirst,pDone,pA,pB,pToken,pCode,pHeader,pData,_,pAheld,_,_,pVisits,_,pExterior⟩:=
    texActualFirstDirectPositiveThirtyFiveNamedMeasuredMaterial hp hh hb hm hbHeader hg home live low high originalLast guide
      start rfl Bp Bc s e sPos pos atD span homeChart corrected header rightChart
      ownsA ownsB grantA permitCode grantChild park leaseA leaseB corridor headerLease rightLease
      code childRead childWrite m eScale mScale lowDecode slotLow endChart writeRecord recordA recordB backLease
  have same (i : Nat) : run C.positive seed i=W i := by rw [positiveTable]
  have localFirst : ∀ t<localPaid,(run C.positive seed t).state≠phaseSpliceNewMode 25 (phaseSpliceNewMode 2 (7:Fin 8)) := by
    intro t cap
    rw [same]
    exact pFirst t cap
  have localDone : (run C.positive seed localPaid).state=phaseSpliceNewMode 25 (phaseSpliceNewMode 2 (7:Fin 8)) := by
    rw [same]
    exact pDone
  have localVisits : ∀ t≤localPaid,ownsA (run C.positive seed t).headA ∧ ownsB (run C.positive seed t).headB := by
    intro t cap
    rw [same]
    exact pVisits t cap
  have localPos : 0<localPaid := by dsimp [localPaid,paid,pTime,aTime,tail,n]; omega
  obtain ⟨first,done,final,visits⟩:=texActualFirstIngressPositiveMeasuredMountMaterial C pickHigh choice init stagePaid e localPaid
    pos localPos earlier hit choiceChart ownsA ownsB stageVisits localFirst localDone localVisits
  have other:=texActualFirstIngressPositiveOtherTerminalExcludedMaterial C pickHigh choice init stagePaid e pos
    earlier hit choiceChart ownsA ownsB stageVisits
  let q:=texActualR6FirstDirectStageModeCountMaterial k
  have final' : out=phaseSpliceOldCfg 13 (phaseSpliceNewCfg (q+3) (W localPaid)) :=
    final.trans (congrArg (fun x=>phaseSpliceOldCfg 13 (phaseSpliceNewCfg (q+3) x)) (same localPaid))
  refine ⟨fun t cap=>⟨first t cap,other t⟩,done,?_,?_,?_,?_,?_,?_,?_,?_,visits⟩
  · rw [final']; exact pA
  · rw [final']; exact pB
  · rw [final']; exact pToken
  · rw [final']; exact pCode
  · intro i cap
    rw [final']; exact pHeader i cap
  · intro i cap
    rw [final']; exact pData i cap
  · intro z
    rw [final']; exact pAheld z
  · intro z cap
    rw [final']; exact pExterior z cap

end TwoTapes.Physical.Preparation
