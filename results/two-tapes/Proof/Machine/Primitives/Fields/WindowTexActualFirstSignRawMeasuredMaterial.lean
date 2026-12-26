module
public import WindowTexActualFirstSignMirrorToWHighMaterial
public import WindowTexOriginalActualSignAuthorRead
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original finite sign route from mirror high through
W-high and reserved lane sign cell. The sign launch is compiled
from the real earlier comparator branch; no runtime counter. -/
def texActualFirstSignRawTableMaterial {a b k r : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (negative : Bool)
    (lo hi : Fin a → Bool) (j : Nat) :
    Table (6+(8+(j+2))+3) a (TexEpochRecordGuideSize r*b) :=
  let cross:=texOriginalActualRetainedLeaveLocalWLeft (a:=a) (b:=TexEpochRecordGuideSize r*b)
  let leftSeek:=taggedSeekTable (b:=TexEpochRecordGuideSize r*b) .b .reverse (fun _ : Fin a=>false) (texEpochRecordLeftRead (b:=b) hg)
  let mirror:=phaseSpliceTable (phaseSpliceTable cross leftSeek (1:Fin 2) (0:Fin 2))
    (texOriginalActualRetainedEdgeRewindTable (a:=a) (b:=TexEpochRecordGuideSize r*b) (fun w=>texEpochLaneGuideRead (b:=b) D hg w (Fin.last k)) true)
    (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
  let pair:=signedRulerSweepPair (b:=TexEpochRecordGuideSize r*b) lo hi .right .stay true false
  let inlet:=phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalSignReserveFixedWalk (a:=a) (b:=TexEpochRecordGuideSize r*b) j)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (j+2))
  let route:=phaseSpliceTable mirror inlet (phaseSpliceNewMode 4 (1:Fin 2)) (0:Fin (8+(j+2)))
  let put:=texOriginalActualSignPutRows (a:=a) (b:=b) D hg
  let launch : Fin 3 := if negative then 1 else 0
  phaseSpliceTable route put (phaseSpliceNewMode 6 (phaseSpliceNewMode 8 (Fin.last (j+1)))) launch

/-- On one physical actual sign route, at its true attained
mirror and W guides, pay the original measured banks and one
real sign author. All data and logical lanes remain held;
only the reserved last-guide sign field is actually changed. -/
theorem texActualFirstSignRawMeasuredMaterial {a b k r : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (negative : Bool)
    (lo hi : Fin a → Bool) (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m j : Nat) (mp : 0<m) (fromMirror : W+Int.ofNat (6*m)<c.headB)
    (localChart : ∀ z,W≤z  →  z<c.headB  →  texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (wHigh : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (guide : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB writesB : Int → Prop) (aLease : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ z,W≤z  →  z≤c.headB  →  ownsB z)
    (signLease : ∀ i≤2*m+j+1,ownsB (W+Int.ofNat (6*m)+Int.ofNat i))
    (grant : writesB (W+Int.ofNat (8*m+1+j))) :
    let T:=texActualFirstSignRawTableMaterial D hg negative lo hi j
    let seed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (8+(j+2)) (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let d:=1+((c.headB-1)-W).toNat+1+(6*m+1)
    let e:=m+m+(m+m)+(j+1)
    let paid:=d+e+1
    let y:=run T seed paid
    let stop:=phaseSpliceNewMode (6+(8+(j+2))) (2:Fin 3)
    let S:=W+Int.ofNat (8*m+1+j)
    TexEpochMeasuredBankCut T seed paid stop ownsA ownsB ∧
    y.headA=c.headA ∧ y.headB=S ∧ y.tapeA=c.tapeA ∧
    texEpochLaneGuideRead D hg (y.tapeB S) (Fin.last k)=negative ∧
    (∀ z,z≠S  →  y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ i,i≠Fin.last k  →  texEpochLaneGuideRead D hg (y.tapeB z) i=texEpochLaneGuideRead D hg (c.tapeB z) i) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro T seed d e paid y stop S
  let cross:=texOriginalActualRetainedLeaveLocalWLeft (a:=a) (b:=TexEpochRecordGuideSize r*b)
  let leftSeek:=taggedSeekTable (b:=TexEpochRecordGuideSize r*b) .b .reverse (fun _ : Fin a=>false) (texEpochRecordLeftRead (b:=b) hg)
  let mirror:=phaseSpliceTable (phaseSpliceTable cross leftSeek (1:Fin 2) (0:Fin 2))
    (texOriginalActualRetainedEdgeRewindTable (a:=a) (b:=TexEpochRecordGuideSize r*b) (fun w=>texEpochLaneGuideRead (b:=b) D hg w (Fin.last k)) true)
    (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
  let pair:=signedRulerSweepPair (b:=TexEpochRecordGuideSize r*b) lo hi .right .stay true false
  let inlet:=phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalSignReserveFixedWalk (a:=a) (b:=TexEpochRecordGuideSize r*b) j)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (j+2))
  let route:=phaseSpliceTable mirror inlet (phaseSpliceNewMode 4 (1:Fin 2)) (0:Fin (8+(j+2)))
  let routeSeed:=phaseSpliceOldCfg (8+(j+2)) (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
  let put:=texOriginalActualSignPutRows (a:=a) (b:=b) D hg
  let launch : Fin 3:=if negative then 1 else 0
  have park : ownsA c.headA := by simpa using aLease 0 mp
  have first:=texActualFirstSignMirrorToWHighMeasuredMaterial D hg c entry W m fromMirror localChart wHigh ownsA ownsB park bLease
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b):=⟨0,c.tapeA,c.tapeB,c.headA,W+Int.ofNat (6*m)⟩
  have next:=texOriginalActualSignReserveInlet lo hi x rfl W m j mp rfl guide ownsA ownsB aLease signLease
  have routeRun : ReadOnlyBankRun route routeSeed (d+e) (phaseSpliceNewMode 6 (phaseSpliceNewMode 8 (Fin.last (j+1)))) c.headA S ownsA ownsB :=
    readOnlyBankAppend mirror inlet (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) d e
      (phaseSpliceNewMode 4 (1:Fin 2)) 0 (phaseSpliceNewMode 8 (Fin.last (j+1)))
      c.headA (W+Int.ofNat (6*m)) c.headA S ownsA ownsB first next (by dsimp [e]; omega)
  let x2:=phaseSpliceView launch (run route routeSeed (d+e))
  have pose : x2=⟨launch,c.tapeA,c.tapeB,c.headA,S⟩ := congrArg (phaseSpliceView launch) routeRun.2.1
  have live : x2.state=0∨x2.state=1 := by
    rw [pose]
    cases negative
    · exact Or.inl rfl
    · exact Or.inr rfl
  have oa : ownsA x2.headA := by rw [pose]; exact park
  have ob : ownsB x2.headB := (routeRun.2.2 _ le_rfl).2
  have write : writesB x2.headB := by rw [pose]; exact grant
  obtain ⟨hit,atA,atB,sameA,sign,exterior,other,leftHeld,rawHeld,visits,_⟩:=
    texOriginalActualSignPutPaid D hg x2 live W m j (by rw [pose]) ownsA ownsB writesB oa ob write
  have cut1 : TexEpochMeasuredBankCut route routeSeed (d+e)
      (phaseSpliceNewMode 6 (phaseSpliceNewMode 8 (Fin.last (j+1)))) ownsA ownsB :=
    ⟨routeRun.1,congrArg Configuration.state routeRun.2.1,routeRun.2.2⟩
  have cut2 : TexEpochMeasuredBankCut put x2 1 2 ownsA ownsB := by
    refine ⟨?_,hit,visits⟩
    intro t ht bad
    have eq : t=0 := by omega
    subst t
    rcases live with h|h
    · exact (by decide : (0:Fin 3)≠2) (h.symm.trans bad)
    · exact (by decide : (1:Fin 3)≠2) (h.symm.trans bad)
  obtain ⟨whole,finish⟩:=texEpochMeasuredBankAppend route put routeSeed (d+e) 1
    (phaseSpliceNewMode 6 (phaseSpliceNewMode 8 (Fin.last (j+1)))) launch 2 ownsA ownsB cut1 cut2 (by decide)
  have final : y=phaseSpliceNewCfg (6+(8+(j+2))) (run put x2 1) := finish
  have xA : x2.tapeA=c.tapeA := by rw [pose]
  have xB : x2.tapeB=c.tapeB := by rw [pose]
  refine ⟨whole,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [final]
    exact atA.trans (by rw [pose])
  · rw [final]
    exact atB
  · rw [final]
    exact sameA.trans xA
  · rw [final]
    have sEq : decide (x2.state=1)=negative := by
      rw [pose]
      cases negative
      · rfl
      · rfl
    exact sign.trans sEq
  · intro z hz
    rw [final]
    exact (exterior z hz).trans (congrFun xB z)
  · intro z i hiI
    rw [final]
    exact (other z i hiI).trans (congrArg (fun f=>texEpochLaneGuideRead D hg (f z) i) xB)
  · intro z
    rw [final]
    exact (leftHeld z).trans (congrArg (fun f=>texEpochRecordLeftRead hg (f z)) xB)
  · intro z
    rw [final]
    exact (rawHeld z).trans (congrArg (fun f=>stationarySlotOld (texEpochRecordGuidePos hg) (f z)) xB)

end TwoTapes.Physical.Preparation
