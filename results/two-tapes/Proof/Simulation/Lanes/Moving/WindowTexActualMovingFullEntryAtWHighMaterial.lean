module
public import WindowTexActualFirstReturnTokenBranchesMaterial
public import WindowTexOriginalActualSignBranchMount
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalActualMovingFullEntryTable
public import WindowTexOriginalActualMovingHeaderAndCodeFromWHigh
public import WindowTexActualMovingEntryTailAtHeaderReachedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Generic actual two-terminal phase splice after a measured
physical read. The already attained read state determines its
branch; the chosen measured tail supplies its real paid time.
Both final terminals are excluded on every proper prefix. -/
theorem texActualMeasuredReadTwoTerminalBranchMountMaterial {q n p a b:Nat}
    (read:Table q a b) (pos:Table n a b) (neg:Table p a b)
    (posId negId:Fin q) (different:posId≠negId) (pl:Fin n) (nl:Fin p)
    (c:Configuration q a b) (clock:Nat) (picked:Configuration q a b)
    (actual:run read c clock=picked)
    (prior:∀ t<clock,(run read c t).state≠posId∧(run read c t).state≠negId)
    (sign:Bool) (signRead:picked.state=if sign then negId else posId)
    (paid:Nat) (pp:0<paid) (posOut:Configuration n a b) (negOut:Configuration p a b)
    (ownsA ownsB:Int→Prop)
    (readVisits:∀ t≤clock,ownsA (run read c t).headA∧ownsB (run read c t).headB)
    (posRun:sign=false → TexOriginalMeasuredWriteBank pos (phaseSpliceView pl picked) paid posOut ownsA ownsB)
    (negRun:sign=true → TexOriginalMeasuredWriteBank neg (phaseSpliceView nl picked) paid negOut ownsA ownsB) :
    let first:=phaseSpliceTable read pos posId pl
    let T:=phaseSpliceTable first neg (phaseSpliceOldMode n negId) nl
    let seed:=phaseSpliceOldCfg p (phaseSpliceOldCfg n c)
    let out:=if sign then phaseSpliceNewCfg (q+n) negOut else phaseSpliceOldCfg p (phaseSpliceNewCfg q posOut)
    TexOriginalMeasuredWriteBank T seed (clock+paid) out ownsA ownsB ∧
    (∀ t<clock+paid,(run T seed t).state≠phaseSpliceOldMode p (phaseSpliceNewMode q posOut.state) ∧
      (run T seed t).state≠phaseSpliceNewMode (q+n) negOut.state) :=by
  intro first T seed out
  obtain ⟨after,before,visits⟩:=texOriginalActualSignBranchMount read pos neg posId negId different pl nl c clock picked actual prior sign signRead
    paid pp ownsA ownsB readVisits (fun hz=>(posRun hz).visits) (fun hn=>(negRun hn).visits)
  have endpoints : run T seed (clock+paid)=out := by
    have h : run T seed (clock+paid)=if sign then phaseSpliceNewCfg (q+n) (run neg (phaseSpliceView nl picked) paid)
      else phaseSpliceOldCfg p (phaseSpliceNewCfg q (run pos (phaseSpliceView pl picked) paid)) := after paid le_rfl pp
    change run T seed (clock+paid)=if sign then phaseSpliceNewCfg (q+n) negOut else phaseSpliceOldCfg p (phaseSpliceNewCfg q posOut)
    by_cases yes : sign=true
    · have bank:=negRun yes
      rw [h]
      simp only [ite_eq_left yes]
      exact congrArg (phaseSpliceNewCfg (q+n)) bank.atStop
    · have no : sign=false := Bool.eq_false_iff.mpr yes
      have bank:=posRun no
      rw [h]
      simp only [ite_eq_right yes]
      exact congrArg (fun x=>phaseSpliceOldCfg p (phaseSpliceNewCfg q x)) bank.atStop
  have avoids (t : Nat) (ht : t<clock+paid) :
      (run T seed t).state≠phaseSpliceOldMode p (phaseSpliceNewMode q posOut.state) ∧
      (run T seed t).state≠phaseSpliceNewMode (q+n) negOut.state := by
    by_cases pre : t≤clock
    · have h : run T seed t=phaseSpliceOldCfg p (phaseSpliceOldCfg n (run read c t)) := before t pre
      rw [h]
      have lim := (run read c t).state.isLt
      constructor
      · intro eq
        have v:=congrArg Fin.val eq
        change (run read c t).state.val=q+posOut.state.val at v
        omega
      · intro eq
        have v:=congrArg Fin.val eq
        change (run read c t).state.val=q+n+negOut.state.val at v
        omega
    · let i:=t-clock
      have date : clock+i=t := by dsimp [i]; omega
      have ip : 0<i := by dsimp [i]; omega
      have il : i<paid := by dsimp [i]; omega
      have rebase : run T seed (clock+i)=if sign then phaseSpliceNewCfg (q+n) (run neg (phaseSpliceView nl picked) i)
        else phaseSpliceOldCfg p (phaseSpliceNewCfg q (run pos (phaseSpliceView pl picked) i)) := after i il.le ip
      rw [←date,rebase]
      by_cases yes : sign=true
      · rw [ite_eq_left yes]
        let runNeg:=run neg (phaseSpliceView nl picked) i
        constructor
        · intro eq
          have v:=congrArg Fin.val eq
          change q+n+runNeg.state.val=q+posOut.state.val at v
          have lim:=posOut.state.isLt
          omega
        · intro eq
          have v:=congrArg Fin.val eq
          change q+n+runNeg.state.val=q+n+negOut.state.val at v
          exact (negRun yes).first i il (Fin.ext (Nat.add_left_cancel v))
      · have no : sign=false := Bool.eq_false_iff.mpr yes
        rw [ite_eq_right yes]
        let runPos:=run pos (phaseSpliceView pl picked) i
        constructor
        · intro eq
          have v:=congrArg Fin.val eq
          change q+runPos.state.val=q+posOut.state.val at v
          exact (posRun no).first i il (Fin.ext (Nat.add_left_cancel v))
        · intro eq
          have v:=congrArg Fin.val eq
          change q+runPos.state.val=q+n+negOut.state.val at v
          have lim:=runPos.state.isLt
          omega
  refine ⟨⟨?_,endpoints,visits⟩,avoids⟩
  intro t ht
  have h:=avoids t ht
  change (run T seed t).state≠out.state
  have mode : out=(if sign then phaseSpliceNewCfg (q+n) negOut else phaseSpliceOldCfg p (phaseSpliceNewCfg q posOut)) := rfl
  rw [mode]
  by_cases yes : sign=true
  · rw [ite_eq_left yes]
    exact h.2
  · rw [ite_eq_right yes]
    exact h.1

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact full 26-mode moving-entry local timeline. The already
attained physical header branch chooses its actual measured tail;
both terminal modes map to the literal existing common prepared/zero
entry. This is a deterministic paid physical mount with no added tick. -/
theorem texActualMovingFullEntryMeasuredFromReadTailsMaterial {p a b k g r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (guide:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (slotLow:Fin (TexActualSuccessShiftA p a)→Bool)
    (c:Configuration 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (clock paid:Nat) (pp:0<paid) (zero:Bool)
    (posOut:Configuration 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (negOut:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (ownsA ownsB:Int→Prop) :
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    let seek:=phaseSpliceTable (texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) guide)
      (texOriginalActualMovingCrossToChild (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
      (1:Fin 2) (0:Fin 2)
    let code:=texOriginalActualMovingReturnCodeTable (a:=TexActualSuccessShiftA p a) hr D hg
    let reheader:=texActualMovingReinstallHeaderBranchTableMaterial (a:=TexActualSuccessShiftA p a) hd hr D hg
    let read:=phaseSpliceTable (phaseSpliceTable seek code (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 3))
      reheader (phaseSpliceNewMode 4 (2:Fin 3)) (0:Fin 3)
    let pos:=texOriginalActualMovingEntryTailPositiveTable hp hd hh hr hg D E slotLow H.first
    let neg:=texOriginalActualMovingEntryTailZeroTable hp hd hh hr hg D E slotLow
    let posGate:=phaseSpliceNewMode 7 (1:Fin 3)
    let negGate:=phaseSpliceNewMode 7 (2:Fin 3)
    let picked:=run read c clock
    (∀ t<clock,(run read c t).state≠posGate ∧ (run read c t).state≠negGate) →
    picked.state=(if zero then negGate else posGate) →
    (∀ t≤clock,ownsA (run read c t).headA∧ownsB (run read c t).headB) →
    posOut.state=phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2)) →
    negOut.state=phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2)) →
    (zero=false → TexOriginalMeasuredWriteBank pos (phaseSpliceView (0:Fin 10) picked) paid posOut ownsA ownsB) →
    (zero=true → TexOriginalMeasuredWriteBank neg (phaseSpliceView (0:Fin 6) picked) paid negOut ownsA ownsB) →
    let T:=texOriginalActualMovingFullEntryTable hp hd hh hr hg D E guide slotLow
    let seed:=phaseSpliceOldCfg 6 (phaseSpliceOldCfg 10 c)
    let out:=if zero then phaseSpliceNewCfg 20 negOut else phaseSpliceOldCfg 6 (phaseSpliceNewCfg 10 posOut)
    TexOriginalMeasuredWriteBank T seed (clock+paid) out ownsA ownsB ∧
    (∀ t<clock+paid,(run T seed t).state≠texOriginalActualMovingPositiveEntryStop ∧
      (run T seed t).state≠texOriginalActualMovingZeroEntryStop) ∧
    out.state=(if zero then texOriginalActualMovingZeroEntryStop else texOriginalActualMovingPositiveEntryStop) :=by
  intro H seek code reheader read pos neg posGate negGate picked early mode readVisits pStop nStop posRun negRun T seed out
  have branch:=texActualMeasuredReadTwoTerminalBranchMountMaterial read pos neg posGate negGate (by decide)
    0 0 c clock picked rfl early zero mode paid pp posOut negOut ownsA ownsB readVisits posRun negRun
  have a:phaseSpliceOldMode 6 (phaseSpliceNewMode 10 posOut.state)=texOriginalActualMovingPositiveEntryStop:=by rw [pStop]; rfl
  have b:phaseSpliceNewMode 20 negOut.state=texOriginalActualMovingZeroEntryStop:=by rw [nStop]; rfl
  have measured:TexOriginalMeasuredWriteBank T seed (clock+paid) out ownsA ownsB:=branch.1
  have proper : ∀ t<clock+paid,(run T seed t).state≠texOriginalActualMovingPositiveEntryStop ∧
      (run T seed t).state≠texOriginalActualMovingZeroEntryStop:=by
    intro t ht
    have h:=branch.2 t ht
    rw [a,b] at h
    exact h
  refine ⟨measured,proper,?_⟩
  change (if zero then phaseSpliceNewCfg 20 negOut else phaseSpliceOldCfg 6 (phaseSpliceNewCfg 10 posOut)).state=_
  cases zero
  · exact a
  · exact b

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual full local moving sibling entry, measured on the literal
26-mode table. The actual existing sibling header chooses the
positive/zero tail. The resulting physical columns, independent
recordLeft/End, protected raw words and exact exterior all come
from the same reached read and its actual chosen measured tail. -/
theorem texActualMovingFullEntryAtWHighMaterial {p a b k g r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (guide:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (slotLow:Fin (TexActualSuccessShiftA p a)→Bool)
    (c:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (W Bc:Int) (m blocks e:Nat)
    (atWall:c.headB=W+Int.ofNat (6*m)) (layout:Bc=W+Int.ofNat ((blocks+2)*m))
    (room:c.headB≤Bc-1)
    (guideChart:∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (header:let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀ i<e,let w:=c.tapeB (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (c.tapeB Bc)=false))
    (cap:∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (low:∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB:Int→Prop) (park:ownsA c.headA)
    (corridor:∀ z,c.headB≤z → z≤Bc → ownsB z) (codeGrant:writesB (Bc-1))
    (headerLease:∀ i≤e,ownsB (Bc+Int.ofNat i)) (headerGrant:∀ i<max e 1,writesB (Bc+Int.ofNat i))
    (leaseA:∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (depositLease:∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i)∧writesB (Bc+Int.ofNat e+Int.ofNat i)) :
    let gr:=texEpochRecordGuidePos hg
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr gr
    let seek:=phaseSpliceTable (texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) guide)
      (texOriginalActualMovingCrossToChild (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
      (1:Fin 2) (0:Fin 2)
    let code:=texOriginalActualMovingReturnCodeTable (a:=TexActualSuccessShiftA p a) hr D hg
    let reheader:=texActualMovingReinstallHeaderBranchTableMaterial (a:=TexActualSuccessShiftA p a) hd hr D hg
    let read:=phaseSpliceTable (phaseSpliceTable seek code (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 3))
      reheader (phaseSpliceNewMode 4 (2:Fin 3)) (0:Fin 3)
    let readSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    let d:=((Bc-1)-c.headB).toNat+1+1
    let readPaid:=d+2+max e 1
    let picked:=run read readSeed readPaid
    let n:=4*m+1
    let tailPaid:=n+(n+n)+(if e=0 then 0 else 1+e)
    let paid:=readPaid+tailPaid
    let T:=texOriginalActualMovingFullEntryTable hp hd hh hr hg D E guide slotLow
    let seed:=phaseSpliceOldCfg 6 (phaseSpliceOldCfg 10 readSeed)
    let y:=run T seed paid
    (∀ t<paid,(run T seed t).state≠texOriginalActualMovingPositiveEntryStop∧
      (run T seed t).state≠texOriginalActualMovingZeroEntryStop) ∧
    y.state=(if e=0 then texOriginalActualMovingZeroEntryStop else texOriginalActualMovingPositiveEntryStop) ∧
    y.headA=c.headA ∧ y.headB=Bc ∧ y.tapeA=c.tapeA ∧
    (∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (y.tapeB (Bc+Int.ofNat e+Int.ofNat i))) j=
      texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) j) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (y.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤4*m,∀ j,texEpochLaneGuideRead D hg (y.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j=false) ∧
    (∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (y.tapeB (Bc+Int.ofNat e+Int.ofNat i))))))=if i=4*m then (1:Fin 2) else 0) ∧
    (∀ i≤4*m,let w:=stationarySlotOld gr (y.tapeB (Bc+Int.ofNat e+Int.ofNat i))
      let old:=stationarySlotOld gr (picked.tapeB (Bc+Int.ofNat e+Int.ofNat i))
      unitRulerBits w=unitRulerBits old ∧ unitRulerBits (unitRulerOld hr w)=unitRulerBits (unitRulerOld hr old) ∧
      unitRulerBits (unitRulerOld hh (unitRulerOld hr w))=unitRulerBits (unitRulerOld hh (unitRulerOld hr old))) ∧
    (∀ z,(∀ i≤4*m,z≠Bc+Int.ofNat e+Int.ofNat i) → y.tapeB z=picked.tapeB z) ∧
    (∀ z,z<Bc-1 → picked.tapeB z=c.tapeB z) ∧
    unitRulerBits (stationarySlotOld gr (picked.tapeB (Bc-1)))=(2:Fin 4) ∧
    (∀ i<e,let w:=picked.tapeB (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) ∧
    (e=0 → H.token (picked.tapeB Bc)=false) ∧
    (∀ t≤paid,ownsA (run T seed t).headA∧ownsB (run T seed t).headB) :=by
  intro gr H seek code reheader read readSeed d readPaid picked n tailPaid paid T seed y
  obtain ⟨early,mode,aa,bb,ta,opcode,_,digits,zeroToken,_,outside,readVisits,_⟩:=
    texOriginalActualMovingHeaderAndCodeFromWHigh hd hr D hg guide c entry W Bc m blocks e atWall layout room guideChart header
      ownsA ownsB writesB park corridor codeGrant headerLease headerGrant
  have capNow (i:Nat)(hi:i≤4*m):texEpochSlotOneWindowCap (picked.tapeA (picked.headA+Int.ofNat i))=decide (i=4*m):=by
    rw [aa,ta]; exact cap i hi
  have lowNow (i:Nat)(hi:i≤4*m):slotLow (picked.tapeA (picked.headA+Int.ofNat i))=decide (i=0):=by
    rw [aa,ta]; exact low i hi
  have aLease (i:Nat)(hi:i≤4*m):ownsA (picked.headA+Int.ofNat i):=by rw [aa]; exact leaseA i hi
  have bLease (i:Nat)(hi:i≤4*m):ownsB (picked.headB+Int.ofNat i)∧writesB (picked.headB+Int.ofNat i):=by rw [bb]; exact depositLease i hi
  have tails:=texActualMovingEntryTailAtHeaderReachedMaterial hp hd hh hr hg D E slotLow picked m e Bc H.first
    ownsA ownsB writesB bb capNow lowNow (fun i hi=>(digits i hi).2.1) aLease bLease headerLease
  let pos:=texOriginalActualMovingEntryTailPositiveTable hp hd hh hr hg D E slotLow H.first
  let neg:=texOriginalActualMovingEntryTailZeroTable hp hd hh hr hg D E slotLow
  let pSeed:=phaseSpliceView (0:Fin 10) picked
  let nSeed:=phaseSpliceView (0:Fin 6) picked
  let pStop:=phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))
  let nStop:=phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))
  let pResult:=run pos pSeed tailPaid
  let nResult:=run neg nSeed tailPaid
  let pOut:Configuration 10 (TexActualSuccessShiftA p a) _:=⟨pStop,pResult.tapeA,pResult.tapeB,pResult.headA,pResult.headB⟩
  let nOut:Configuration 6 (TexActualSuccessShiftA p a) _:=⟨nStop,nResult.tapeA,nResult.tapeB,nResult.headA,nResult.headB⟩
  let sign:=decide (e=0)
  have pEqual (ep:0<e):pOut=pResult:=by
    have tail:=tails.1 ep
    have h:pResult.state=pStop:=tail.state
    change (⟨pStop,pResult.tapeA,pResult.tapeB,pResult.headA,pResult.headB⟩:Configuration 10 (TexActualSuccessShiftA p a) _)=pResult
    rw [←h]
  have nEqual (ez:e=0):nOut=nResult:=by
    have tail:=tails.2 ez
    have h:nResult.state=nStop:=tail.state
    change (⟨nStop,nResult.tapeA,nResult.tapeB,nResult.headA,nResult.headB⟩:Configuration 6 (TexActualSuccessShiftA p a) _)=nResult
    rw [←h]
  have posRun (hs:sign=false):TexOriginalMeasuredWriteBank pos pSeed tailPaid pOut ownsA ownsB:=by
    have ne:e≠0:=of_decide_eq_false hs
    have ep:0<e:=Nat.pos_of_ne_zero ne
    have tail:=tails.1 ep
    refine ⟨?_,(pEqual ep).symm,tail.visits⟩
    rw [show pOut.state=pStop from rfl]
    exact tail.first
  have negRun (hs:sign=true):TexOriginalMeasuredWriteBank neg nSeed tailPaid nOut ownsA ownsB:=by
    have ez:e=0:=of_decide_eq_true hs
    have tail:=tails.2 ez
    refine ⟨?_,(nEqual ez).symm,tail.visits⟩
    rw [show nOut.state=nStop from rfl]
    exact tail.first
  have signMode:picked.state=if sign then phaseSpliceNewMode 7 (2:Fin 3) else phaseSpliceNewMode 7 (1:Fin 3):=by
    have pinned:picked.state=phaseSpliceNewMode 7 (if e=0 then (2:Fin 3) else 1):=mode
    rw [pinned]
    by_cases ez:e=0 <;> simp [sign,ez]
  have joined:=texActualMovingFullEntryMeasuredFromReadTailsMaterial hp hd hh hr hg D E guide slotLow readSeed readPaid tailPaid
    (by dsimp [tailPaid,n]; omega) sign pOut nOut ownsA ownsB early signMode readVisits rfl rfl posRun negRun
  have actual:y=if sign then phaseSpliceNewCfg 20 nOut else phaseSpliceOldCfg 6 (phaseSpliceNewCfg 10 pOut):=joined.1.atStop
  have state:y.state=if e=0 then texOriginalActualMovingZeroEntryStop else texOriginalActualMovingPositiveEntryStop:=by
    rw [actual]
    simpa only [sign,decide_eq_true_eq] using joined.2.2
  refine ⟨joined.2.1,state,?_,?_,?_,?_,?_,?_,?_,?_,?_,outside,opcode,digits,zeroToken,joined.1.visits⟩
  all_goals
    by_cases ez:e=0
    · have hs:sign=true:=decide_eq_true ez
      have tail:=tails.2 ez
      have yEq:y=phaseSpliceNewCfg 20 nResult:=by rw [actual,ite_eq_left hs,nEqual ez]
      rw [yEq]
      first
      | exact tail.a.trans aa
      | exact tail.b
      | exact tail.tapeA.trans ta
      | intro i hi j; rw [←bb,←aa,←ta]; exact tail.columns i hi j
      | intro i hi; rw [←bb]; exact tail.recordLeft i hi
      | intro i hi j; rw [←bb]; exact tail.guides i hi j
      | intro i hi; rw [←bb]; exact tail.endMark i hi
      | intro i hi; rw [←bb]; exact tail.raw i hi
      | intro z off; exact tail.off z (fun i hi=>by change z≠picked.headB+Int.ofNat i; rw [bb]; exact off i hi)
    · have ep:0<e:=Nat.pos_of_ne_zero ez
      have hs:sign=false:=decide_eq_false ez
      have tail:=tails.1 ep
      have yEq:y=phaseSpliceOldCfg 6 (phaseSpliceNewCfg 10 pResult):=by rw [actual,ite_eq_right (by intro h; simp [hs] at h),pEqual ep]
      rw [yEq]
      first
      | exact tail.a.trans aa
      | exact tail.b
      | exact tail.tapeA.trans ta
      | intro i hi j; rw [←bb,←aa,←ta]; exact tail.columns i hi j
      | intro i hi; rw [←bb]; exact tail.recordLeft i hi
      | intro i hi j; rw [←bb]; exact tail.guides i hi j
      | intro i hi; rw [←bb]; exact tail.endMark i hi
      | intro i hi; rw [←bb]; exact tail.raw i hi
      | intro z off; exact tail.off z (fun i hi=>by change z≠picked.headB+Int.ofNat i; rw [bb]; exact off i hi)

end TwoTapes.Physical.Preparation
