module

public import WindowGeneralOrientedCopyMotion

public section

namespace TwoTapes.Physical.Preparation

/-- One physical tick extends the certified prefix by one. The
controller sees only the two actual symbols and its finite mode. -/
theorem orientedCopyExtend {a b p h : Nat} (codec : CopyCodec a b p h)
    (dest source : CopyDirection) (n t : Nat) (c x : Configuration 3 a b)
    (ht : t<n) (live : x.state=0)
    (ends : OrientedCopyEndpoints codec dest source n c)
    (data : OrientedCopyFrame codec dest source n t c x) :
    let y := step (orientedCopyTable codec dest source) x
    y.state=(if t+1=n then 1 else 0) ∧
    OrientedCopyFrame codec dest source n (t+1) c y := by
  intro y
  let A := dest.column c.headA t
  let B := source.column c.headB t
  let u := x.tapeA A
  let w := c.tapeB B
  have cap : t≤n-1 := by omega
  have posA : x.headA=A := by
    have head := data.headA
    rw [Nat.min_eq_left cap] at head
    exact head
  have posB : x.headB=B := by
    have head := data.headB
    rw [Nat.min_eq_left cap] at head
    exact head
  have fromB : x.tapeB B=w := congrFun data.holdB B
  have markA : codec.lastA u=decide (t+1=n) := (data.tags A).trans (ends.1 t ht)
  have markB : codec.lastB w=decide (t+1=n) := ends.2 t ht
  have join : codec.lastA u=codec.lastB w := markA.trans markB.symm
  have row : orientedCopyTable codec dest source x.state (x.tapeA x.headA) (x.tapeB x.headB)=
      (⟨(if t+1=n then 1 else 0), codec.putA u (codec.payloadB w),w,
        (if t+1=n then .stay else dest.motion),(if t+1=n then .stay else source.motion)⟩ :
          Instruction 3 a b) := by
    unfold orientedCopyTable
    rw [ite_eq_left live,posA,posB,fromB]
    change (if codec.lastA u=codec.lastB w then _ else _)=_
    rw [ite_eq_left join]
    by_cases last : t+1=n
    · have yes : codec.lastB w=true := markB.trans (by simp [last])
      simp only [ite_eq_left yes,ite_eq_left last,u]
    · have no : codec.lastB w≠true := by
        have bit : codec.lastB w=false := markB.trans (by simp [last])
        rw [bit]
        decide
      simp only [ite_eq_right no,ite_eq_right last,u]
  have headShift (d : CopyDirection) (root : Int) :
      d.column root t+(if t+1=n then Motion.stay else d.motion).delta=
        d.column root (min (t+1) (n-1)) := by
    by_cases last : t+1=n
    · have first : n-1=t := by omega
      rw [ite_eq_left last,show Motion.stay.delta=0 from rfl,Int.add_zero,first,
        Nat.min_eq_right (show t≤t+1 by omega)]
    · have free : t+1≤n-1 := by omega
      rw [ite_eq_right last,Nat.min_eq_left free]
      exact d.nextColumn root t
  let paint := codec.putA u (codec.payloadB w)
  let B' := overwrite x.tapeB B w
  let A' := overwrite x.tapeA A paint
  have fixedB : B'=x.tapeB := by
    funext z
    by_cases here : z=B
    · subst z; simp [B',overwrite,fromB]
    · simp [B',overwrite,here]
  have pose : y=⟨(if t+1=n then 1 else 0),A',x.tapeB,
      dest.column c.headA (min (t+1) (n-1)),source.column c.headB (min (t+1) (n-1))⟩ := by
    change step (orientedCopyTable codec dest source) x=_
    unfold step
    dsimp only
    rw [row]
    change (⟨(if t+1=n then 1 else 0),overwrite x.tapeA x.headA paint,overwrite x.tapeB x.headB w,
      x.headA+(if t+1=n then Motion.stay else dest.motion).delta,
      x.headB+(if t+1=n then Motion.stay else source.motion).delta⟩ : Configuration 3 a b)=_
    rw [posA,posB,headShift dest c.headA,headShift source c.headB]
    change (⟨(if t+1=n then 1 else 0),A',B',_,_⟩ : Configuration 3 a b)=_
    rw [fixedB]
  have writtenHere : A' A=paint := by simp [A',overwrite]
  have writtenAway (z : Int) (off : z≠A) : A' z=x.tapeA z := by simp [A',overwrite,off]
  rw [pose]
  dsimp only
  refine ⟨rfl,⟨rfl,rfl,data.holdB,?_,?_,?_,?_⟩⟩
  · intro i hi
    by_cases newest : i=t
    · subst i
      change codec.payloadA (A' A)=codec.payloadB w
      rw [writtenHere]
      exact codec.putPayload u (codec.payloadB w)
    · have distinct : dest.column c.headA i≠A := fun he => newest (dest.columnInjective c.headA he)
      change codec.payloadA (A' (dest.column c.headA i))=_
      rw [writtenAway _ distinct]
      exact data.written i (by omega)
  · intro z
    by_cases here : z=A
    · subst z
      change codec.protectedA (A' A)=_
      rw [writtenHere]
      exact (codec.putProtected u (codec.payloadB w)).trans (data.heldA A)
    · change codec.protectedA (A' z)=_
      rw [writtenAway z here]
      exact data.heldA z
  · intro z
    by_cases here : z=A
    · subst z
      change codec.lastA (A' A)=_
      rw [writtenHere]
      exact (codec.putLast u (codec.payloadB w)).trans (data.tags A)
    · change codec.lastA (A' z)=_
      rw [writtenAway z here]
      exact data.tags z
  · intro z off
    exact (writtenAway z (off t (by omega))).trans (data.exterior z (fun i hi => off i (by omega)))

end TwoTapes.Physical.Preparation
