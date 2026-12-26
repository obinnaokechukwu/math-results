module
public import WindowTexActualFirstIngressMountedBObsPrefixMaterial
public import WindowTexActualFirstDirectPositivePreparedThirtyFiveMaterialAndPrefixBExterior
public import WindowTexActualFirstIngressPositiveFromMeasuredStageMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual literal first local branch prefix, retaining original parent raw B beneath its temporary outer guide. The stage and exactly chosen physical branch use the real measured source, not an assumed future run. -/
theorem texActualFirstIngressPositiveFromMeasuredStageMaterialPrefixRawB {p h b k r : Nat}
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
    (stageVisits : ∀ t≤stagePaid,ownsA (run C.stage init t).headA ∧ ownsB (run C.stage init t).headB)
    (stageRaw:∀ t≤stagePaid,∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((run C.stage init t).tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (init.tapeB z)) :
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
    let _out:=R total
    ∀ t≤total,∀ z,z<Bc-1 → stationarySlotOld hr ((R t).tapeB z)=stationarySlotOld hr (init.tapeB z) :=by
  subst c
  intro hr pTime aTime paid n tail localPaid total R out
  let y:=run C.stage init stagePaid
  let start:=phaseSpliceView (0:Fin 2) y
  let seed:=phaseSpliceView (0:Fin 35) y
  have measured:=texActualFirstDirectPositivePreparedThirtyFiveMaterialAndPrefixBExterior hp hh hb hm hbHeader hg home live low high originalLast guide
      start rfl Bp Bc s e sPos pos atD span homeChart corrected header rightChart
      ownsA ownsB grantA permitCode grantChild park leaseA leaseB corridor headerLease rightLease
      code childRead childWrite m eScale mScale lowDecode slotLow endChart writeRecord recordA recordB backLease
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pPrefix⟩:=measured
  have branchHeld:0<e → ∀ t≤localPaid,∀ z,z<Bc-1 → stationarySlotOld hr ((run C.positive seed t).tapeB z)=stationarySlotOld hr (y.tapeB z):=by
    intro _ t ht z hz
    rw [positiveTable]
    exact congrArg (stationarySlotOld hr) (pPrefix t ht z hz)
  exact texActualFirstIngressMountedBObsPrefixMaterial C pickHigh choice init stagePaid e localPaid earlier hit choiceChart
    ownsA ownsB stageVisits (stationarySlotOld hr) (Bc-1) (fun t ht z _=>stageRaw t ht z)
    branchHeld (fun impossible=>False.elim ((Nat.ne_of_gt pos) impossible))

end TwoTapes.Physical.Preparation
