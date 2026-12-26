module

public import WindowUnaryRulerDoubleCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

def rulerBackOffset (length t : Nat) : Nat := length-1-t

private theorem rulerBackMove (A : Int) (h t : Nat) :
    A+Int.ofNat (rulerBackOffset h t)+
      (if rulerBackOffset h t=0 then Motion.stay else Motion.left).delta =
      A+Int.ofNat (rulerBackOffset h (t+1)) := by
  by_cases stop : rulerBackOffset h t=0
  · have next : rulerBackOffset h (t+1)=0 := by
      unfold rulerBackOffset at stop ⊢
      omega
    rw [ite_eq_left stop,stop,next,show Motion.stay.delta=0 from rfl,Int.add_zero]
  · have sum : rulerBackOffset h (t+1)+1=rulerBackOffset h t := by
      unfold rulerBackOffset at stop ⊢
      omega
    have step : Int.ofNat (rulerBackOffset h t)=Int.ofNat (rulerBackOffset h (t+1))+1 := by
      rw [← sum]
      exact Int.natCast_add _ 1
    rw [ite_eq_right stop,step]
    change A+(Int.ofNat (rulerBackOffset h (t+1))+1)+(-1)=_
    omega

private theorem rulerBackInert {a : Nat} (tape : Int → Fin a) (z : Int) :
    overwrite tape z (tape z)=tape := by
  funext x
  by_cases here : x=z
  · subst x; simp [overwrite]
  · simp [overwrite,here]

/-- Joint final rewind from the true far endpoints. The source
parks at its real low cell; the target uses the low field just
authored by the first pass. One final actual read confirms both. -/
theorem rulerDoubleJointBack {a b p : Nat} (D : RulerDoubleCodec a b p)
    (h : Nat) (x : Configuration 6 a b) (A B : Int)
    (positive : 0<h) (entry : x.state=4)
    (atA : x.headA=A+Int.ofNat (h-1)) (atB : x.headB=B+Int.ofNat (2*h-1))
    (lowA : ∀ i : Nat, i<h → D.lowA (x.tapeA (A+Int.ofNat i))=decide (i=0))
    (lowB : ∀ i : Nat, i<2*h → D.lowB (x.tapeB (B+Int.ofNat i))=decide (i=0)) :
    ∀ t : Nat, t≤2*h →
      run (rulerDoubleTable D) x t=
      ⟨(if t=2*h then 5 else 4),x.tapeA,x.tapeB,
        A+Int.ofNat (rulerBackOffset h t),B+Int.ofNat (rulerBackOffset (2*h) t)⟩ := by
  intro t cap
  let T : Table 6 a b := rulerDoubleTable D
  let r := run T x
  induction t with
  | zero =>
    have h0 : (0 : Nat)≠2*h := by omega
    have pose : x=⟨4,x.tapeA,x.tapeB,A+Int.ofNat (h-1),B+Int.ofNat (2*h-1)⟩ := by
      rcases x with ⟨k,a,b,u,v⟩
      change u=_ at atA
      change v=_ at atB
      change k=4 at entry
      rw [atA,atB,entry]
    have runZero : run (rulerDoubleTable D) x 0=x := rfl
    simpa only [runZero,rulerBackOffset,Nat.sub_zero,ite_eq_right h0] using pose
  | succ t ih =>
    have still : t<2*h := by omega
    let jA := rulerBackOffset h t
    let jB := rulerBackOffset (2*h) t
    let pA := A+Int.ofNat jA
    let pB := B+Int.ofNat jB
    let u := x.tapeA pA
    let v := x.tapeB pB
    let da := if jA=0 then Motion.stay else Motion.left
    let db := if jB=0 then Motion.stay else Motion.left
    have withinA : jA<h := by dsimp only [jA,rulerBackOffset]; omega
    have withinB : jB<2*h := by dsimp only [jB,rulerBackOffset]; omega
    have markA : D.lowA u=decide (jA=0) := lowA jA withinA
    have markB : D.lowB v=decide (jB=0) := lowB jB withinB
    have pred : r t=⟨4,x.tapeA,x.tapeB,pA,pB⟩ := by
      have q : t≠2*h := Nat.ne_of_lt still
      have hit := ih (Nat.le_of_lt still)
      simpa only [ite_eq_right q] using hit
    have row : T (4 : Fin 6) u v=⟨(if t+1=2*h then 5 else 4),u,v,da,db⟩ := by
      change rulerDoubleTable D 4 u v=_
      unfold rulerDoubleTable
      change (if D.lowA u=true ∧ D.lowB v=true then _ else _)=_
      by_cases finish : t+1=2*h
      · have aEnd : jA=0 := by dsimp only [jA,rulerBackOffset]; omega
        have bEnd : jB=0 := by dsimp only [jB,rulerBackOffset]; omega
        have aYes : D.lowA u=true := markA.trans (by simp [aEnd])
        have bYes : D.lowB v=true := markB.trans (by simp [bEnd])
        simp only [ite_eq_left (And.intro aYes bYes),ite_eq_left finish,da,db,ite_eq_left aEnd,ite_eq_left bEnd]
      · have bRun : jB≠0 := by dsimp only [jB,rulerBackOffset]; omega
        have bNo : D.lowB v≠true := by
          have bit : D.lowB v=false := markB.trans (by simp [bRun])
          rw [bit]; decide
        have no : ¬(D.lowA u=true ∧ D.lowB v=true) := fun both => bNo both.2
        rw [ite_eq_right no]
        by_cases aEnd : jA=0
        · have aYes : D.lowA u=true := markA.trans (by simp [aEnd])
          simp only [ite_eq_right finish,ite_eq_left aYes,ite_eq_right bNo,da,db,
            ite_eq_left aEnd,ite_eq_right bRun]
        · have aNo : D.lowA u≠true := by
            have bit : D.lowA u=false := markA.trans (by simp [aEnd])
            rw [bit]; decide
          simp only [ite_eq_right finish,ite_eq_right aNo,ite_eq_right bNo,da,db,
            ite_eq_right aEnd,ite_eq_right bRun]
    change step T (r t)=_
    rw [pred]
    unfold step
    dsimp only
    change (let actual := T 4 u v
      (⟨actual.state,overwrite x.tapeA pA actual.writeA,overwrite x.tapeB pB actual.writeB,
        pA+actual.moveA.delta,pB+actual.moveB.delta⟩ : Configuration 6 a b))=_
    dsimp only
    rw [row]
    change (⟨(if t+1=2*h then 5 else 4),overwrite x.tapeA pA u,
      overwrite x.tapeB pB v,pA+da.delta,pB+db.delta⟩ : Configuration 6 a b)=_
    have movedA : pA+da.delta=A+Int.ofNat (rulerBackOffset h (t+1)) := rulerBackMove A h t
    have movedB : pB+db.delta=B+Int.ofNat (rulerBackOffset (2*h) (t+1)) := rulerBackMove B (2*h) t
    have stayA : overwrite x.tapeA pA u=x.tapeA := rulerBackInert _ _
    have stayB : overwrite x.tapeB pB v=x.tapeB := rulerBackInert _ _
    rw [movedA,movedB,stayA,stayB]

/-- Middle rewind: hold the target at the first cell of the
second stream, and recognize the source's actual low mark. -/
theorem rulerDoubleMiddleBack {a b p : Nat} (D : RulerDoubleCodec a b p)
    (h : Nat) (x : Configuration 6 a b) (A : Int)
    (positive : 0<h) (entry : x.state=2)
    (atA : x.headA=A+Int.ofNat (h-1))
    (lowA : ∀ i : Nat, i<h → D.lowA (x.tapeA (A+Int.ofNat i))=decide (i=0)) :
    ∀ t : Nat, t≤h →
      run (rulerDoubleTable D) x t=
      ⟨(if t=h then 3 else 2),x.tapeA,x.tapeB,
        A+Int.ofNat (rulerBackOffset h t),x.headB⟩ := by
  intro t cap
  let T : Table 6 a b := rulerDoubleTable D
  let r := run T x
  induction t with
  | zero =>
    have h0 : (0 : Nat)≠h := Nat.ne_of_lt positive
    have pose : x=⟨2,x.tapeA,x.tapeB,A+Int.ofNat (h-1),x.headB⟩ := by
      rcases x with ⟨k,a,b,u,v⟩
      change u=_ at atA
      change k=2 at entry
      rw [atA,entry]
    have runZero : run (rulerDoubleTable D) x 0=x := rfl
    simpa only [runZero,rulerBackOffset,Nat.sub_zero,ite_eq_right h0] using pose
  | succ t ih =>
    have still : t<h := by omega
    let j := rulerBackOffset h t
    let pA := A+Int.ofNat j
    let u := x.tapeA pA
    let v := x.tapeB x.headB
    let da := if j=0 then Motion.stay else Motion.left
    have within : j<h := by dsimp only [j,rulerBackOffset]; omega
    have mark : D.lowA u=decide (j=0) := lowA j within
    have pred : r t=⟨2,x.tapeA,x.tapeB,pA,x.headB⟩ := by
      have hit := ih (Nat.le_of_lt still)
      simpa only [ite_eq_right (Nat.ne_of_lt still)] using hit
    have row : T (2 : Fin 6) u v=⟨(if t+1=h then 3 else 2),u,v,da,.stay⟩ := by
      change rulerDoubleTable D 2 u v=_
      unfold rulerDoubleTable
      change (if D.lowA u=true then _ else _)=_
      by_cases finish : t+1=h
      · have done : j=0 := by dsimp only [j,rulerBackOffset]; omega
        have yes : D.lowA u=true := mark.trans (by simp [done])
        simp only [ite_eq_left yes,ite_eq_left finish,da,ite_eq_left done]
      · have go : j≠0 := by dsimp only [j,rulerBackOffset]; omega
        have no : D.lowA u≠true := by
          have bit : D.lowA u=false := mark.trans (by simp [go])
          rw [bit]; decide
        simp only [ite_eq_right no,ite_eq_right finish,da,ite_eq_right go]
    change step T (r t)=_
    rw [pred]
    unfold step
    dsimp only
    change (let actual := T 2 u v
      (⟨actual.state,overwrite x.tapeA pA actual.writeA,overwrite x.tapeB x.headB actual.writeB,
        pA+actual.moveA.delta,x.headB+actual.moveB.delta⟩ : Configuration 6 a b))=_
    dsimp only
    rw [row]
    change (⟨(if t+1=h then 3 else 2),overwrite x.tapeA pA u,
      overwrite x.tapeB x.headB v,pA+da.delta,x.headB+0⟩ : Configuration 6 a b)=_
    have moved : pA+da.delta=A+Int.ofNat (rulerBackOffset h (t+1)) := rulerBackMove A h t
    have stayA : overwrite x.tapeA pA u=x.tapeA := rulerBackInert _ _
    have stayB : overwrite x.tapeB x.headB v=x.tapeB := rulerBackInert _ _
    rw [moved,stayA,stayB,Int.add_zero]

end TwoTapes.Physical.Preparation
