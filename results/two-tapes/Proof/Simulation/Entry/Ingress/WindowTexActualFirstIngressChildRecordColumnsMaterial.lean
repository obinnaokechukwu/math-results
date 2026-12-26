module
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexActualDonorProtectedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual original shared-window lane read and selected full
I1 column observer use the same finite record E and literal
two-strip header body. No field alias or logical record is assumed. -/
theorem texActualSelectedColumnMatchesSharedWindowMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) (j : Fin k) :
    texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j=
      texActualSelectedRecordColumnMaterial hp hd hr hg E w j :=rfl

/-- The genuine first-direct stage reads the parent's physically
marked center in each lane and deposits the measured selected
radius into the real child record. Starting with the original
parent I1 raw chart, its center is forced to 2L by the actual
parent mark. The actual staged A data (the genuine view data,
equivalently native protected donor tuple) and real B deposit
then give the exact child I1 raw logical column at radius m.
This uses only the measured source/deposit word equations and
original parent chart; no child I1/execution is a hypothesis. -/
theorem texActualFirstIngressChildRecordColumnsMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (logical : TexActualVirtualRecordMaterial k g)
    (L m s e : Nat) (Bp Bc : Int) (center : Fin k→Nat)
    (parent child : Int→Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (donorData : Nat→Fin p)
    (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (parentColumns : ∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (parent (Bp+Int.ofNat s+Int.ofNat i)) j =
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L)))
    (marked : ∀ j i,i≤4*L →
      (texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (parent ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (stage : ∀ j i,i<4*m+1 →
      E (donorData i) j=texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg)
          (parent ((Bp+Int.ofNat s)+Int.ofNat (center j-2*m+i)))) j)
    (deposit : ∀ i≤4*m,
      stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
        (stationarySlotOld (texEpochRecordGuidePos hg) (child ((Bc+Int.ofNat e)+Int.ofNat i))))))=donorData i) :
    (∀ j,center j=2*L) ∧
    ∀ i<4*m+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (child (Bc+Int.ofNat e+Int.ofNat i)) j =
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m)) := by
  have centerEq (j : Fin k) : center j=2*L := by
    have bound : center j≤4*L := by have h:=right j; omega
    have f:=parentColumns (center j) (Nat.lt_succ_of_le bound) j
    have mEq:=marked j (center j) bound
    let w:=parent (Bp+Int.ofNat s+Int.ofNat (center j))
    change (texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2=
      decide (center j=center j) at mEq
    have raw:=texActualSelectedColumnMatchesSharedWindowMaterial hp hd hh hr hg E w j
    rw [raw,f] at mEq
    change decide (center j=2*L)=decide (center j=center j) at mEq
    exact of_decide_eq_true (mEq.trans (decide_eq_true rfl))
  refine ⟨centerEq,?_⟩
  intro i hi j
  let idx:=center j-2*m+i
  have cap : idx<4*L+1 := by
    have h:=right j
    have hleft:=left j
    dsimp [idx]
    omega
  have coord : logical.head j+Int.ofNat idx-Int.ofNat (2*L)=
      logical.head j+Int.ofNat i-Int.ofNat (2*m) := by
    dsimp [idx]
    simp only [Int.ofNat_sub (left j)]
    rw [centerEq j]
    omega
  have markIff : idx=2*L ↔ i=2*m := by
    have hleft:=left j
    rw [centerEq j] at hleft
    dsimp [idx]
    rw [centerEq j]
    omega
  have mark : decide (idx=2*L)=decide (i=2*m) := by
    by_cases yes:i=2*m
    · rw [decide_eq_true (markIff.mpr yes),decide_eq_true yes]
    · have no : idx≠2*L :=fun eq=>yes (markIff.mp eq)
      rw [decide_eq_false no,decide_eq_false yes]
  let w:=child (Bc+Int.ofNat e+Int.ofNat i)
  have shared:=texActualSelectedColumnMatchesSharedWindowMaterial hp hd hh hr hg E w j
  have copied : texActualSelectedRecordColumnMaterial hp hd hr hg E w j=E (donorData i) j := by
    rw [←shared]
    unfold texSharedWindowLaneWord
    exact congrArg (fun z=>E z j) (deposit i (by omega))
  have staged:=stage j i hi
  let parentWord:=parent (Bp+Int.ofNat s+Int.ofNat idx)
  have sharedSource:=texActualSelectedColumnMatchesSharedWindowMaterial hp hd hh hr hg E parentWord j
  have stagedRead : E (donorData i) j=texActualSelectedRecordColumnMaterial hp hd hr hg E parentWord j :=
    staged.trans sharedSource
  have observed:=parentColumns idx cap j
  change texActualSelectedRecordColumnMaterial hp hd hr hg E w j=_
  rw [copied,stagedRead,observed,coord,mark]

end TwoTapes.Physical.Preparation
