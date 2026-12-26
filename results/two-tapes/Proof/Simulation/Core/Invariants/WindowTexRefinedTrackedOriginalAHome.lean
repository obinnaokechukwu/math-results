module
public import WindowGeneralTaggedSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Separately named actual original two-control reverse A home,
using the exact tracked generic tagged seek. This is not an assertion
that unavailable historical parked-A source bytes are equal. The
physical tagged seek is independently specified and measured from the
actual allocated origin chart. -/
def texRefinedTrackedOriginalAHomeTable {a b : Nat} (home : Fin a→Bool) : Table 2 a b :=
  taggedSeekTable .a .reverse home (fun _=>false)

theorem texRefinedTrackedOriginalAHomeLiveRow {a b : Nat}
    (home : Fin a→Bool) (x : Fin a) (y : Fin b) :
    texRefinedTrackedOriginalAHomeTable home (0:Fin 2) x y=
      ⟨if home x then 1 else 0,x,y,if home x then .stay else .left,.stay⟩ := by
  unfold texRefinedTrackedOriginalAHomeTable taggedSeekTable
  rw [ite_eq_left rfl]
  by_cases h:home x=true
  · simp [seekSees,h]
  · have no:home x=false:=by cases e:home x <;> simp_all
    simp [seekSees,no,SeekSide.aMotion,SeekSide.bMotion,CopyDirection.motion]

theorem texRefinedTrackedOriginalAHomeTerminalRow {a b : Nat}
    (home : Fin a→Bool) (x : Fin a) (y : Fin b) :
    texRefinedTrackedOriginalAHomeTable home (1:Fin 2) x y=⟨1,x,y,.stay,.stay⟩ := by
  unfold texRefinedTrackedOriginalAHomeTable taggedSeekTable
  rw [ite_eq_right (by decide : (1:Fin 2)≠0)]

/-- Actual original reverse seek on the genuine physical allocated
frame. Exactly len ticks, including the A1 confirmation; every raw
word is read-only and B stays parked. -/
theorem texRefinedTrackedOriginalAHomeMeasured {a b : Nat}
    (home : Fin a→Bool) (c : Configuration 2 a b) (len : Nat) (lp : 0<len)
    (entry : c.state=0) (A1 : Int) (atEnd:c.headA=A1+Int.ofNat (len-1))
    (chart : ∀ i<len,home (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int→Prop) (park : ownsB c.headB)
    (lease : ∀ i<len,ownsA (A1+Int.ofNat i)) :
    let R:=run (texRefinedTrackedOriginalAHomeTable home) c
    (∀t<len,(R t).state≠1) ∧ (R len).state=1 ∧
    (R len).headA=A1 ∧ (R len).headB=c.headB ∧
    (R len).tapeA=c.tapeA ∧ (R len).tapeB=c.tapeB ∧
    (∀ t≤len,ownsA (R t).headA∧ownsB (R t).headB) := by
  intro R
  have addr (i : Nat) (hi:i<len) : SeekSide.aColumn .a .reverse c.headA i=A1+Int.ofNat (len-1-i) := by
    rw [atEnd]
    change A1+Int.ofNat (len-1)-Int.ofNat i=A1+Int.ofNat (len-1-i)
    simp only [Int.ofNat_eq_natCast]
    omega
  have markers (i : Nat) (hi:i<len) :
      seekSees .a home (fun _ : Fin b=>false)
        (c.tapeA (SeekSide.aColumn .a .reverse c.headA i))
        (c.tapeB (SeekSide.bColumn .a .reverse c.headB i))=decide (i+1=len) := by
    change home (c.tapeA (SeekSide.aColumn .a .reverse c.headA i))=_
    rw [addr i hi,chart _ (by omega)]
    by_cases last : i+1=len
    · have zero : len-1-i=0 := by omega
      simp [zero,last]
    · have nonzero : len-1-i≠0 := by omega
      simp [nonzero,last]
  have aLease (i : Nat) (hi:i<len) : ownsA (SeekSide.aColumn .a .reverse c.headA i) := by
    rw [addr i hi]
    exact lease _ (by omega)
  obtain ⟨trace,first,done⟩ :=
    runTaggedSeek .a .reverse home (fun _ : Fin b=>false) c len lp entry markers ownsA ownsB
      aLease (fun _ _=>park)
  obtain ⟨_,atA,atB,tapeA,tapeB,_,_⟩:=trace len le_rfl
  have pose : (R len).headA=A1 := by
    change (run (taggedSeekTable .a .reverse home (fun _ : Fin b=>false)) c len).headA=_
    rw [atA,min_eq_right (by omega),addr (len-1) (by omega),Nat.sub_self]
    exact Int.add_zero _
  refine ⟨?_,done,pose,atB,tapeA,tapeB,?_⟩
  · intro t ht
    change (run (taggedSeekTable .a .reverse home (fun _ : Fin b=>false)) c t).state≠1
    rw [first t ht]
    decide
  · intro t ht
    exact ⟨(trace t ht).2.2.2.2.2.1,(trace t ht).2.2.2.2.2.2⟩

end TwoTapes.Physical.Preparation
