module
public import WindowTexActualMovingSuccess49PhysicalPacketMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Generic physical chart transfer across the actual read-only
next decision. The caller supplies the attained measured echoes,
not a fresh state, and the generic alphabet avoids repeated
definitional reduction of the chosen detector codecs. -/
def texActualMovingSuccessContinuationPacketOfReadOnlyDecisionMaterial {q A B k g V:Nat}
    (word:Fin B→Fin k→Fin g×Bool)(datumRead:Fin A→Fin k→Fin g×Bool)
    (navRead:Fin A→Fin V)(shortARead:Fin A→Fin 4)
    (leftRead:Fin B→Bool)(guideRead:Fin B→Fin (k+1)→Bool)(rawGuide:Fin B→Bool)
    (counterLo counterHi counterDigit:Fin B→Bool)(shortBRead:Fin B→Fin 4)
    (capRead:Fin A→Bool)(flagRead:Fin A→Fin 2)
    (mode nextMode:Fin q)(Aj AjNext W Bc B0 ALo:Int)(m u j K:Nat)
    (x:Configuration q A B)
    (readyPacket:TexActualMovingSuccess49PhysicalPacketGenericMaterial word datumRead navRead shortARead leftRead guideRead rawGuide counterLo counterHi counterDigit shortBRead capRead flagRead mode Aj AjNext W Bc B0 ALo m u j K x)
    (out:Configuration q A B)(decisionPaid:Nat)
    (date:decisionPaid=1+(((Bc-1)-(W+Int.ofNat (6*m))).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u)+(((Bc-2)-(W+Int.ofNat (6*m))).toNat+1+1))
    (echoA:out.tapeA=readyPacket.out.tapeA)(echoB:out.tapeB=readyPacket.out.tapeB)
    (state:out.state=nextMode)(poseA:out.headA=AjNext)(poseB:out.headB=W+Int.ofNat (6*m))
    (decisionCap:decisionPaid≤(2*(k+10)+3)*m):
    TexActualMovingSuccessContinuationPacketGenericMaterial word datumRead navRead shortARead leftRead guideRead rawGuide counterLo counterHi counterDigit shortBRead capRead flagRead nextMode Aj AjNext W Bc B0 ALo m u j K x where
    successPaid:=readyPacket.successPaid
    decisionPaid:=decisionPaid
    ready:=readyPacket.out
    out:=out
    successDate:=readyPacket.successDate
    decisionDate:=date
    echoA:=echoA
    echoB:=echoB
    state:=state
    poseA:=poseA
    poseB:=poseB
    successCap:=readyPacket.successCap
    decisionCap:=decisionCap
    capRetired:=by rw [echoA]; exact readyPacket.capRetired
    datum:=by intro z l; rw [echoA]; exact readyPacket.datum z l
    aOff:=by intro z ne dis; rw [echoA]; exact readyPacket.aOff z ne dis
    short:=by intro i hi; rw [echoA]; exact readyPacket.short i hi
    cap:=by intro i hi; rw [echoA]; exact readyPacket.cap i hi
    nav:=by intro z; rw [echoA]; exact readyPacket.nav z
    count:=by rw [echoB]; exact readyPacket.count
    arith:=by intro i hi; rw [echoB]; exact readyPacket.arith i hi
    shortB:=by intro i hi; rw [echoB]; exact readyPacket.shortB i hi
    guide:=by intro z; rw [echoB]; exact readyPacket.guide z
    left:=by intro z lo hi; rw [echoB]; exact readyPacket.left z lo hi
    wall:=by intro z lo hi; rw [echoB]; exact readyPacket.wall z lo hi
    zero:=by intro l z lo hi; rw [echoB]; exact readyPacket.zero l z lo hi
    signs:=by intro l; rw [echoB]; exact readyPacket.signs l
    bOff:=by intro z hz; rw [echoB]; exact readyPacket.bOff z hz
    windowRaw:=by intro l i hi; rw [echoB]; exact readyPacket.windowRaw l i hi

end TwoTapes.Physical.Preparation
