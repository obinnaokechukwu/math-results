module
public import WindowPhysicalUnitRulerCodec
public import WindowUnaryStationarySlotPayloadCodec
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The saved caller is the previous inner reserved return digit,
not the lane-guide digit of the actual full B word. -/
def texActualLaneGuideCallerCode {r b : Nat} (gr : 0<r)
    (y : Fin (r*UnitRulerB b)) : Fin 4 :=
  unitRulerBits (stationarySlotOld gr y)

/-- Literal original caller map. Code 0 is reserved for the outer
epoch; the local core rejects it until that outer row is installed. -/
def texActualThreeReturnResume {q : Nat}
    (first moving late reject : Fin q) (code : Fin 4) : Fin q :=
  if code=1 then first else if code=2 then moving else if code=3 then late else reject

/-- New material construction of the exact local three-code core
dispatch rows in Appendix A. This is not a recovered historical
module. The same fixed raw A and B words are returned in each of the
three overridden modes. The outer epoch will intercept code 0. -/
def texActualLaneGuideThreeReturnRows {q a b r : Nat}
    (gr : 0<r) (T : Table q a (r*UnitRulerB b))
    (prepared childEntry returned peek first moving late reject : Fin q)
    (isPositiveStart : Fin (UnitRulerB b)→Bool) :
    Table q a (r*UnitRulerB b) :=
  fun mode x y =>
    if mode=prepared then
      ⟨if isPositiveStart (stationarySlotOld gr y) then childEntry else reject,x,y,.stay,.stay⟩
    else if mode=returned then ⟨peek,x,y,.stay,.left⟩
    else if mode=peek then
      ⟨texActualThreeReturnResume first moving late reject (texActualLaneGuideCallerCode gr y),
        x,y,.stay,.right⟩
    else T mode x y

theorem texActualLaneGuideThreeReturnPreparedRow {q a b r : Nat}
    (gr : 0<r) (T : Table q a (r*UnitRulerB b))
    (prepared childEntry returned peek first moving late reject : Fin q)
    (check : Fin (UnitRulerB b)→Bool) (x : Fin a) (y : Fin (r*UnitRulerB b))
    (token : check (stationarySlotOld gr y)=true) :
    texActualLaneGuideThreeReturnRows gr T prepared childEntry returned peek first moving late reject check
      prepared x y=⟨childEntry,x,y,.stay,.stay⟩ := by
  simp [texActualLaneGuideThreeReturnRows,token]

theorem texActualLaneGuideThreeReturnReturnedRow {q a b r : Nat}
    (gr : 0<r) (T : Table q a (r*UnitRulerB b))
    (prepared childEntry returned peek first moving late reject : Fin q)
    (check : Fin (UnitRulerB b)→Bool) (retNe : returned≠prepared)
    (x : Fin a) (y : Fin (r*UnitRulerB b)) :
    texActualLaneGuideThreeReturnRows gr T prepared childEntry returned peek first moving late reject check
      returned x y=⟨peek,x,y,.stay,.left⟩ := by
  simp [texActualLaneGuideThreeReturnRows,retNe]

theorem texActualLaneGuideThreeReturnPeekRow {q a b r : Nat}
    (gr : 0<r) (T : Table q a (r*UnitRulerB b))
    (prepared childEntry returned peek first moving late reject : Fin q)
    (check : Fin (UnitRulerB b)→Bool) (peekNe : peek≠prepared) (peekRet : peek≠returned)
    (x : Fin a) (y : Fin (r*UnitRulerB b)) :
    texActualLaneGuideThreeReturnRows gr T prepared childEntry returned peek first moving late reject check
      peek x y=⟨texActualThreeReturnResume first moving late reject (texActualLaneGuideCallerCode gr y),
        x,y,.stay,.right⟩ := by
  simp [texActualLaneGuideThreeReturnRows,peekNe,peekRet]

theorem texActualLaneGuideThreeReturnOtherRow {q a b r : Nat}
    (gr : 0<r) (T : Table q a (r*UnitRulerB b))
    (prepared childEntry returned peek first moving late reject : Fin q)
    (check : Fin (UnitRulerB b)→Bool) (i : Fin q) (x : Fin a) (y : Fin (r*UnitRulerB b))
    (p : i≠prepared) (t : i≠returned) (h : i≠peek) :
    texActualLaneGuideThreeReturnRows gr T prepared childEntry returned peek first moving late reject check
      i x y=T i x y := by
  simp only [texActualLaneGuideThreeReturnRows,p,t,h,ite_false]

theorem texActualThreeReturnResumeCodes {q : Nat} (first moving late reject : Fin q) :
    texActualThreeReturnResume first moving late reject 0=reject ∧
    texActualThreeReturnResume first moving late reject 1=first ∧
    texActualThreeReturnResume first moving late reject 2=moving ∧
    texActualThreeReturnResume first moving late reject 3=late := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Two literal paid physical ticks of this very table. No assumed
callback row, reached post-configuration, saved-code tape rewrite,
or arbitrary replacement trace is used. The return code is read in
the original reserved field below the actual lane digit; both full
tapes are unchanged, including the caller code and all outer guides. -/
theorem texActualLaneGuideThreeReturnTwoTicks {q a b r : Nat}
    (gr : 0<r) (T : Table q a (r*UnitRulerB b))
    (prepared childEntry returned peek first moving late reject : Fin q)
    (check : Fin (UnitRulerB b)→Bool)
    (retNe : returned≠prepared) (peekNe : peek≠prepared) (peekRet : peek≠returned)
    (c : Configuration q a (r*UnitRulerB b)) (atReturn : c.state=returned)
    (ownsA ownsB : Int→Prop)
    (ownA : ownsA c.headA) (ownB : ownsB c.headB) (ownCode : ownsB (c.headB-1)) :
    let S := texActualLaneGuideThreeReturnRows gr T prepared childEntry returned peek first moving late reject check
    let R := run S c
    let saved := texActualLaneGuideCallerCode gr (c.tapeB (c.headB-1))
    R 1=⟨peek,c.tapeA,c.tapeB,c.headA,c.headB-1⟩ ∧
    R 2=⟨texActualThreeReturnResume first moving late reject saved,c.tapeA,c.tapeB,c.headA,c.headB⟩ ∧
    texActualLaneGuideCallerCode gr ((R 1).tapeB (R 1).headB)=saved ∧
    (∀ t≤2,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro S R saved
  have hold {n : Nat} (f : Int→Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases same:i=z <;> simp [overwrite,same]
  have firstStep : R 1=⟨peek,c.tapeA,c.tapeB,c.headA,c.headB-1⟩ := by
    change step S c=_
    unfold step
    dsimp only
    have row : S c.state (c.tapeA c.headA) (c.tapeB c.headB)=
        ⟨peek,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩ := by
      rw [atReturn]
      exact texActualLaneGuideThreeReturnReturnedRow gr T prepared childEntry returned peek
        first moving late reject check retNe _ _
    rw [row]
    change (⟨peek,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+(-1)⟩ :
        Configuration q a (r*UnitRulerB b))=_
    rw [hold,hold,Int.add_zero]
    have left : c.headB+(-1)=c.headB-1 := by omega
    rw [left]
  have secondStep : R 2=⟨texActualThreeReturnResume first moving late reject saved,
      c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    change step S (R 1)=_
    rw [firstStep]
    let middle : Configuration q a (r*UnitRulerB b) :=
      ⟨peek,c.tapeA,c.tapeB,c.headA,c.headB-1⟩
    have row : S middle.state (middle.tapeA middle.headA) (middle.tapeB middle.headB)=
        ⟨texActualThreeReturnResume first moving late reject saved,
          c.tapeA c.headA,c.tapeB (c.headB-1),.stay,.right⟩ := by
      exact texActualLaneGuideThreeReturnPeekRow gr T prepared childEntry returned peek
        first moving late reject check peekNe peekRet _ _
    change step S middle=_
    unfold step
    dsimp only
    rw [row]
    change (⟨texActualThreeReturnResume first moving late reject saved,
      overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB (c.headB-1) (c.tapeB (c.headB-1)),c.headA+0,c.headB-1+1⟩ :
        Configuration q a (r*UnitRulerB b))=_
    have right : c.headB-1+1=c.headB := by omega
    rw [hold,hold,Int.add_zero,right]
  refine ⟨firstStep,secondStep,?_,?_⟩
  · rw [firstStep]
  · intro t ht
    have cases : t=0∨t=1∨t=2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact ⟨ownA,ownB⟩
    · rw [firstStep]
      exact ⟨ownA,ownCode⟩
    · rw [secondStep]
      exact ⟨ownA,ownB⟩

end TwoTapes.Physical.Preparation
