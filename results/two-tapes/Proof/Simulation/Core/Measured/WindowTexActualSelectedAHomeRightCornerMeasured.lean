module
public import WindowTexRefinedTrackedOriginalAHome
public import WindowTexRefinedActualPostAllocatorRightCorner
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal actual A-home then right-corner bank. Its finite width
is 2+3, with the true existing handoff and no added state or tick. -/
def texActualSelectedAHomeRightCornerBank {a b : Nat}
    (home : Fin a→Bool) (high : Fin b→Bool) : Table (2+3) a b :=
  phaseSpliceTable (texRefinedTrackedOriginalAHomeTable home)
    (texRefinedActualPostAllocatorRightCornerTable high) (1:Fin 2) (0:Fin 3)

private theorem texActualSelectedAHomeRowEcho {a b : Nat}
    (home : Fin a→Bool) (q : Fin 2) (x : Fin a) (y : Fin b) :
    let row:=texRefinedTrackedOriginalAHomeTable home q x y
    row.writeA=x ∧ row.writeB=y := by
  intro row
  by_cases zero : q=0
  · subst q
    have h : row=⟨if home x then 1 else 0,x,y,if home x then .stay else .left,.stay⟩ :=
      texRefinedTrackedOriginalAHomeLiveRow home x y
    rw [h]
    exact ⟨rfl,rfl⟩
  · have one : q=1 := by
      apply Fin.ext
      have bound:=q.isLt
      have ne : q.val≠0 := fun h=>zero (Fin.ext h)
      omega
    subst q
    have h : row=⟨1,x,y,.stay,.stay⟩ := texRefinedTrackedOriginalAHomeTerminalRow home x y
    rw [h]
    exact ⟨rfl,rfl⟩

private theorem texActualSelectedCornerRowEcho {a b : Nat}
    (high : Fin b→Bool) (q : Fin 3) (x : Fin a) (y : Fin b) :
    let row:=texRefinedActualPostAllocatorRightCornerTable high q x y
    row.writeA=x ∧ row.writeB=y := by
  dsimp only [texRefinedActualPostAllocatorRightCornerTable]
  split
  · exact ⟨rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl⟩

private theorem texActualSelectedHomeCornerRowEcho {a b : Nat}
    (home : Fin a→Bool) (high : Fin b→Bool) (q : Fin (2+3)) (x : Fin a) (y : Fin b) :
    let row:=texActualSelectedAHomeRightCornerBank home high q x y
    row.writeA=x ∧ row.writeB=y := by
  dsimp only [texActualSelectedAHomeRightCornerBank,phaseSpliceTable]
  split
  · rename_i within
    split
    · exact texActualSelectedCornerRowEcho high 0 x y
    · exact texActualSelectedAHomeRowEcho home ⟨q.val,within⟩ x y
  · rename_i outside
    exact texActualSelectedCornerRowEcho high ⟨q.val-2,by have h:=q.isLt; omega⟩ x y

private theorem texActualSelectedHomeCornerEchoWord {a : Nat} (t : Int→Fin a) (z : Int) :
    overwrite t z (t z)=t := by
  funext w
  by_cases eq : w=z <;> simp [overwrite,eq]

/-- Actual two-phase local suffix: exact A-home confirmation and
the true parity-dependent B short-high seek plus right move. The
two original measured banks are concatenated on their actual first
handoff. Every row is a raw echo, every paid prefix is physically
owned and the result is the true corner. -/
theorem texActualSelectedAHomeRightCornerMeasured {a b : Nat}
    (home : Fin a→Bool) (high : Fin b→Bool)
    (c : Configuration 2 a b) (entry : c.state=0)
    (len m K : Nat) (lp : 0<len) (mp : 0<m)
    (A1 B0 Bc : Int)
    (atA : c.headA=A1+Int.ofNat (len-1))
    (atB : c.headB=texSlotKNavAnchor B0 m K)
    (align : B0+Int.ofNat (m-1)=Bc-2)
    (aChart : ∀ i<len,home (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (bChart : ∀ i<m,high (c.tapeB (B0+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (aLease : ∀ i<len,ownsA (A1+Int.ofNat i))
    (bGrant : ∀ z,B0≤z→z≤Bc-1 → ownsB z) :
    let T:=texActualSelectedAHomeRightCornerBank home high
    let cornerPaid:=(if K%2=0 then 1 else m)+1
    let paid:=len+cornerPaid
    let seed:=phaseSpliceOldCfg 3 c
    ReadOnlyBankRun T seed paid (phaseSpliceNewMode 2 (2:Fin 3)) A1 (Bc-1) ownsA ownsB ∧
    (∀ t,(run T seed t).tapeA=c.tapeA ∧ (run T seed t).tapeB=c.tapeB) := by
  intro T cornerPaid paid seed
  have bPark : ownsB c.headB := by
    rw [atB]
    unfold texSlotKNavAnchor
    split
    · apply bGrant
      · have nonneg : 0≤Int.ofNat (m-1) := Int.natCast_nonneg _
        omega
      · omega
    · apply bGrant
      · exact le_rfl
      · have nonneg : 0≤Int.ofNat (m-1) := Int.natCast_nonneg _
        omega
  obtain ⟨aEarly,aMode,aEnd,bEnd,aWord,bWord,aVisits⟩ :=
    texRefinedTrackedOriginalAHomeMeasured home c len lp entry A1 atA aChart ownsA ownsB bPark aLease
  let homeTable:=texRefinedTrackedOriginalAHomeTable (b:=b) home
  let cornerTable:=texRefinedActualPostAllocatorRightCornerTable (a:=a) high
  have first : ReadOnlyBankRun homeTable c len 1 A1 c.headB ownsA ownsB := by
    refine ⟨aEarly,?_,aVisits⟩
    have exactCfg (x : Configuration 2 a b) : x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
    calc
      run homeTable c len=⟨(run homeTable c len).state,(run homeTable c len).tapeA,(run homeTable c len).tapeB,(run homeTable c len).headA,(run homeTable c len).headB⟩ := exactCfg _
      _=⟨1,c.tapeA,c.tapeB,A1,c.headB⟩ := by
        have e0 : (run homeTable c len).state=1 := aMode
        have e1 : (run homeTable c len).tapeA=c.tapeA := aWord
        have e2 : (run homeTable c len).tapeB=c.tapeB := bWord
        have e3 : (run homeTable c len).headA=A1 := aEnd
        have e4 : (run homeTable c len).headB=c.headB := bEnd
        rw [e0,e1,e2,e3,e4]
  let next : Configuration 3 a b:=⟨0,c.tapeA,c.tapeB,A1,c.headB⟩
  have aPark : ownsA A1 := by
    have h := aLease 0 lp
    change ownsA (A1+0) at h
    rwa [Int.add_zero] at h
  obtain ⟨_,bEarly,bMode,atCornerA,atCornerB,heldA,heldB,bVisits⟩ :=
    texRefinedActualPostAllocatorRightCorner high next rfl m K mp B0 Bc atB align bChart ownsA ownsB aPark bGrant
  have second : ReadOnlyBankRun cornerTable next cornerPaid 2 A1 (Bc-1) ownsA ownsB := by
    refine ⟨bEarly,?_,bVisits⟩
    have exactCfg (x : Configuration 3 a b) : x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
    calc
      run cornerTable next cornerPaid=⟨(run cornerTable next cornerPaid).state,(run cornerTable next cornerPaid).tapeA,(run cornerTable next cornerPaid).tapeB,
        (run cornerTable next cornerPaid).headA,(run cornerTable next cornerPaid).headB⟩ := exactCfg _
      _=⟨2,next.tapeA,next.tapeB,A1,Bc-1⟩ := by
        have e0 : (run cornerTable next cornerPaid).state=2 := bMode
        have e1 : (run cornerTable next cornerPaid).tapeA=next.tapeA := heldA
        have e2 : (run cornerTable next cornerPaid).tapeB=next.tapeB := heldB
        have e3 : (run cornerTable next cornerPaid).headA=A1 := atCornerA
        have e4 : (run cornerTable next cornerPaid).headB=Bc-1 := atCornerB
        rw [e0,e1,e2,e3,e4]
  refine ⟨readOnlyBankAppend homeTable cornerTable c len cornerPaid 1 0 2 A1 c.headB A1 (Bc-1) ownsA ownsB first second (Nat.succ_pos _),?_⟩
  intro t
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    let x:=run T seed t
    let row:=T x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have h : row.writeA=x.tapeA x.headA ∧ row.writeB=x.tapeB x.headB :=
      texActualSelectedHomeCornerRowEcho home high x.state (x.tapeA x.headA) (x.tapeB x.headB)
    change overwrite x.tapeA x.headA row.writeA=c.tapeA ∧ overwrite x.tapeB x.headB row.writeB=c.tapeB
    rw [h.1,h.2,texActualSelectedHomeCornerEchoWord,texActualSelectedHomeCornerEchoWord]
    exact ih

end TwoTapes.Physical.Preparation
