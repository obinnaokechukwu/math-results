module

public import WindowGeneralOrientedCopyMotion

@[expose] public section

namespace TwoTapes.Physical.Preparation

inductive SeekSide
  | a | b
  deriving DecidableEq

def SeekSide.aColumn (side : SeekSide) (dir : CopyDirection) (A : Int) (i : Nat) : Int :=
  match side with
  | .a => dir.column A i
  | .b => A

def SeekSide.bColumn (side : SeekSide) (dir : CopyDirection) (B : Int) (i : Nat) : Int :=
  match side with
  | .a => B
  | .b => dir.column B i

def SeekSide.aMotion (side : SeekSide) (dir : CopyDirection) : Motion :=
  match side with
  | .a => dir.motion
  | .b => .stay

def SeekSide.bMotion (side : SeekSide) (dir : CopyDirection) : Motion :=
  match side with
  | .a => .stay
  | .b => dir.motion

def seekSees {a b : Nat} (side : SeekSide) (stopA : Fin a → Bool) (stopB : Fin b → Bool)
    (x : Fin a) (y : Fin b) : Bool :=
  match side with
  | .a => stopA x
  | .b => stopB y

/-- Alphabet- and length-independent read-only search. The parked
head never moves. The final non-moving tick verifies the actual mark. -/
def taggedSeekTable {a b : Nat} (side : SeekSide) (dir : CopyDirection)
    (stopA : Fin a → Bool) (stopB : Fin b → Bool) : Table 2 a b := fun q x y =>
  if q=0 then
    if seekSees side stopA stopB x y=true then ⟨1,x,y,.stay,.stay⟩
    else ⟨0,x,y,side.aMotion dir,side.bMotion dir⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- An arbitrary-length routed scan, including the n=1 case. Exactly
n−1 physical moves and one real confirmation tick; no sentinel.
Both tapes and the parked head remain unchanged through every tick. -/
theorem runTaggedSeek {a b : Nat} (side : SeekSide) (dir : CopyDirection)
    (stopA : Fin a → Bool) (stopB : Fin b → Bool) (c : Configuration 2 a b)
    (n : Nat) (positive : 0<n) (entry : c.state=0)
    (markers : ∀ i : Nat, i<n →
      seekSees side stopA stopB
        (c.tapeA (side.aColumn dir c.headA i))
        (c.tapeB (side.bColumn dir c.headB i))=decide (i+1=n))
    (ownsA ownsB : Int → Prop)
    (aGrant : ∀ i : Nat, i<n → ownsA (side.aColumn dir c.headA i))
    (bGrant : ∀ i : Nat, i<n → ownsB (side.bColumn dir c.headB i)) :
    let r := run (taggedSeekTable side dir stopA stopB) c
    (∀ t : Nat, t≤n →
      let x := r t
      x.state=(if t=n then 1 else 0) ∧
      x.headA=side.aColumn dir c.headA (min t (n-1)) ∧
      x.headB=side.bColumn dir c.headB (min t (n-1)) ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB) ∧
    (∀ t : Nat, t<n → (r t).state=0) ∧ (r n).state=1 := by
  intro r
  let T : Table 2 a b := taggedSeekTable side dir stopA stopB
  let aAt := side.aColumn dir c.headA
  let bAt := side.bColumn dir c.headB
  have hA0 : aAt 0=c.headA := by
    cases side with
    | a => exact dir.columnZero c.headA
    | b => rfl
  have hB0 : bAt 0=c.headB := by
    cases side with
    | a => rfl
    | b => exact dir.columnZero c.headB
  have aAdvance (i : Nat) : aAt i+(side.aMotion dir).delta=aAt (i+1) := by
    cases side with
    | a => exact dir.nextColumn c.headA i
    | b => change c.headA+0=c.headA; exact Int.add_zero _
  have bAdvance (i : Nat) : bAt i+(side.bMotion dir).delta=bAt (i+1) := by
    cases side with
    | a => change c.headB+0=c.headB; exact Int.add_zero _
    | b => exact dir.nextColumn c.headB i
  have hold {d : Nat} (tape : Int → Fin d) (z : Int) :
      overwrite tape z (tape z)=tape := by
    funext p
    by_cases here : p=z
    · subst p; simp [overwrite]
    · simp [overwrite,here]
  let footprint (t : Nat) : Prop :=
    let x := r t
    x.state=(if t=n then 1 else 0) ∧
    x.headA=aAt (min t (n-1)) ∧ x.headB=bAt (min t (n-1)) ∧
    x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB
  have orbit : ∀ t : Nat, t≤n → footprint t := by
    intro t cap
    induction t with
    | zero =>
      have base : r 0=c := rfl
      have k : min 0 (n-1)=0 := Nat.zero_min _
      have q : c.state=(if (0 : Nat)=n then 1 else 0) := by
        rw [ite_eq_right (Nat.ne_of_lt positive)]
        exact entry
      dsimp only [footprint]
      rw [base,k,hA0,hB0]
      have oa : ownsA c.headA := by rw [← hA0]; exact aGrant 0 positive
      have ob : ownsB c.headB := by rw [← hB0]; exact bGrant 0 positive
      exact ⟨q,rfl,rfl,rfl,rfl,oa,ob⟩
    | succ t ih =>
      have ht : t<n := by omega
      have visible : min t (n-1)=t := Nat.min_eq_left (by omega)
      let x := r t
      obtain ⟨mode,headA,headB,tapeA,tapeB,_,_⟩ := ih (Nat.le_of_lt ht)
      have live : x.state=0 := by
        have q : x.state=(if t=n then 1 else 0) := mode
        rw [ite_eq_right (Nat.ne_of_lt ht)] at q
        exact q
      have hxA : x.headA=aAt t := by
        have old : x.headA=aAt (min t (n-1)) := headA
        rw [visible] at old
        exact old
      have hxB : x.headB=bAt t := by
        have old : x.headB=bAt (min t (n-1)) := headB
        rw [visible] at old
        exact old
      have hTA : x.tapeA=c.tapeA := tapeA
      have hTB : x.tapeB=c.tapeB := tapeB
      have mark : seekSees side stopA stopB (x.tapeA x.headA) (x.tapeB x.headB)=decide (t+1=n) := by
        rw [hxA,hxB,hTA,hTB]
        exact markers t ht
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          (⟨(if t+1=n then 1 else 0),x.tapeA x.headA,x.tapeB x.headB,
            (if t+1=n then .stay else side.aMotion dir),
            (if t+1=n then .stay else side.bMotion dir)⟩ : Instruction 2 a b) := by
        change taggedSeekTable side dir stopA stopB x.state (x.tapeA x.headA) (x.tapeB x.headB)=_
        unfold taggedSeekTable
        rw [ite_eq_left live]
        by_cases last : t+1=n
        · have hit : seekSees side stopA stopB (x.tapeA x.headA) (x.tapeB x.headB)=true :=
            mark.trans (by simp [last])
          rw [ite_eq_left hit]
          simp only [ite_eq_left last]
        · have clear : seekSees side stopA stopB (x.tapeA x.headA) (x.tapeB x.headB)=false :=
            mark.trans (by simp [last])
          have miss : seekSees side stopA stopB (x.tapeA x.headA) (x.tapeB x.headB)≠true := by
            rw [clear]
            decide
          rw [ite_eq_right miss]
          simp only [ite_eq_right last]
      have aNext : x.headA+(if t+1=n then Motion.stay else side.aMotion dir).delta=
          aAt (min (t+1) (n-1)) := by
        by_cases last : t+1=n
        · have equal : n-1=t := by omega
          rw [hxA,ite_eq_left last,show Motion.stay.delta=0 from rfl,Int.add_zero,equal,
            Nat.min_eq_right (show t≤t+1 by omega)]
        · rw [hxA,ite_eq_right last,Nat.min_eq_left (show t+1≤n-1 by omega)]
          exact aAdvance t
      have bNext : x.headB+(if t+1=n then Motion.stay else side.bMotion dir).delta=
          bAt (min (t+1) (n-1)) := by
        by_cases last : t+1=n
        · have equal : n-1=t := by omega
          rw [hxB,ite_eq_left last,show Motion.stay.delta=0 from rfl,Int.add_zero,equal,
            Nat.min_eq_right (show t≤t+1 by omega)]
        · rw [hxB,ite_eq_right last,Nat.min_eq_left (show t+1≤n-1 by omega)]
          exact bAdvance t
      have next : r (t+1)=⟨(if t+1=n then 1 else 0),x.tapeA,x.tapeB,
          aAt (min (t+1) (n-1)),bAt (min (t+1) (n-1))⟩ := by
        change step T x=_
        unfold step
        dsimp only
        rw [row]
        change (⟨(if t+1=n then 1 else 0),overwrite x.tapeA x.headA (x.tapeA x.headA),
          overwrite x.tapeB x.headB (x.tapeB x.headB),
          x.headA+(if t+1=n then Motion.stay else side.aMotion dir).delta,
          x.headB+(if t+1=n then Motion.stay else side.bMotion dir).delta⟩ :
            Configuration 2 a b)=_
        rw [hold,hold,aNext,bNext]
      dsimp only [footprint]
      rw [next]
      have watched : min (t+1) (n-1)<n := by
        have w : min (t+1) (n-1)≤n-1 := Nat.min_le_right _ _
        omega
      exact ⟨rfl,rfl,rfl,hTA,hTB,aGrant _ watched,bGrant _ watched⟩
  refine ⟨orbit,?_,?_⟩
  · intro t ht
    have q := (orbit t (Nat.le_of_lt ht)).1
    rw [ite_eq_right (Nat.ne_of_lt ht)] at q
    exact q
  · have q := (orbit n (Nat.le_refl _)).1
    rw [ite_eq_left rfl] at q
    exact q

end TwoTapes.Physical.Preparation
