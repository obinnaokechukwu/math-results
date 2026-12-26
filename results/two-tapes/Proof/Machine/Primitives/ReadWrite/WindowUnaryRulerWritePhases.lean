module

public import WindowUnaryRulerStream
public import WindowUnaryRulerBack

public section

namespace TwoTapes.Physical.Preparation

/-- First stream, one physical bridge tick, measured source rewind,
and second stream in the same actual run. Nothing past completion
of the second write has yet been substituted for a physical step. -/
theorem rulerDoubleWritePhases {a b p : Nat} (D : RulerDoubleCodec a b p)
    (h : Nat) (c : Configuration 6 a b) (positive : 0<h)
    (entry : c.state=0) (source : rulerSourceCertified D h c) :
    let r := run (rulerDoubleTable D) c
    let first := r h
    let again := r (2*h+1)
    (∀ t : Nat, t≤h → RulerStreamFrame D false h t c (r t)) ∧
    (∀ j : Nat, j≤h → r (h+1+j)=
      ⟨(if j=h then 3 else 2),first.tapeA,first.tapeB,
        c.headA+Int.ofNat (rulerBackOffset h j),c.headB+Int.ofNat h⟩) ∧
    again.headA=c.headA ∧ again.headB=c.headB+Int.ofNat h ∧
    again.tapeA=c.tapeA ∧ again.tapeB=first.tapeB ∧
    (∀ t : Nat, t≤h →
      RulerStreamFrame D true h t again (r (2*h+1+t))) := by
  intro r first again
  let T : Table 6 a b := rulerDoubleTable D
  let half := c.headB+Int.ofNat h
  have realFirst (t : Nat) (ht : t≤h) : RulerStreamFrame D false h t c (r t) :=
    rulerDoubleStream D false h c positive entry source t ht
  have complete := realFirst h (Nat.le_refl _)
  have stateOne : first.state=1 := by
    have q := complete.mode
    rw [ite_eq_left (Eq.refl h)] at q
    exact q
  have firstA : first.headA=c.headA+Int.ofNat (h-1) := by
    have pos := complete.atA
    rw [Nat.min_eq_right (by omega : h-1≤h)] at pos
    exact pos
  have firstB : first.headB=c.headB+Int.ofNat (h-1) := by
    have pos := complete.atB
    rw [Nat.min_eq_right (by omega : h-1≤h)] at pos
    exact pos
  have cast : Int.ofNat (h-1)+1=Int.ofNat h := by
    have n : h-1+1=h := Nat.sub_add_cancel (by omega)
    have eq : Int.ofNat (h-1+1)=Int.ofNat (h-1)+1 := Int.natCast_add _ 1
    rw [n] at eq
    exact eq.symm
  have hold {z : Nat} (tape : Int → Fin z) (pos : Int) : overwrite tape pos (tape pos)=tape := by
    funext p
    by_cases e : p=pos
    · subst p; simp [overwrite]
    · simp [overwrite,e]
  let bridge : Configuration 6 a b :=
    ⟨2,first.tapeA,first.tapeB,c.headA+Int.ofNat (h-1),half⟩
  have gap : r (h+1)=bridge := by
    have row : T first.state (first.tapeA first.headA) (first.tapeB first.headB)=
        ⟨2,first.tapeA first.headA,first.tapeB first.headB,.stay,.right⟩ := by
      rw [stateOne]
      rfl
    have land : first.headB+Motion.right.delta=half := by
      rw [firstB]
      change c.headB+Int.ofNat (h-1)+1=c.headB+Int.ofNat h
      rw [Int.add_assoc,cast]
    change step T first=_
    unfold step
    dsimp only
    rw [row]
    change (⟨2,overwrite first.tapeA first.headA (first.tapeA first.headA),
      overwrite first.tapeB first.headB (first.tapeB first.headB),
      first.headA+Motion.stay.delta,first.headB+Motion.right.delta⟩ : Configuration 6 a b)=_
    rw [land,firstA]
    simp only [hold,show Motion.stay.delta=0 from rfl,Int.add_zero]; rfl
  have append (x : Configuration 6 a b) (i j : Nat) :
      run T x (i+j)=run T (run T x i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (run T x (i+j))=step T (run T (run T x i) j)
      rw [ih]
  have bridgeLow (j : Nat) (small : j<h) :
      D.lowA (bridge.tapeA (c.headA+Int.ofNat j))=decide (j=0) := by
    change D.lowA (first.tapeA (c.headA+Int.ofNat j))=_
    rw [complete.keepA]
    exact source.1 j small
  have middle (j : Nat) (hj : j≤h) : r (h+1+j)=
      ⟨(if j=h then 3 else 2),first.tapeA,first.tapeB,c.headA+Int.ofNat (rulerBackOffset h j),half⟩ :=
    (append c (h+1) j).trans
      ((congrArg (fun x : Configuration 6 a b => run T x j) gap).trans
        (rulerDoubleMiddleBack D h bridge c.headA positive rfl rfl bridgeLow j hj))
  have arrival : again=⟨3,c.tapeA,first.tapeB,c.headA,half⟩ := by
    have clk : 2*h+1=h+1+h := by omega
    have hit := (congrArg r clk).trans (middle h (Nat.le_refl _))
    change again=(⟨(if h=h then 3 else 2),first.tapeA,first.tapeB,
      c.headA+Int.ofNat (rulerBackOffset h h),half⟩ : Configuration 6 a b) at hit
    have zero : rulerBackOffset h h=0 := by unfold rulerBackOffset; omega
    have kept : first.tapeA=c.tapeA := complete.keepA
    simpa only [ite_eq_left (Eq.refl h),ite_true,kept,zero,show Int.ofNat 0=0 from rfl,Int.add_zero] using hit
  have mode : again.state=3 := congrArg (fun x : Configuration 6 a b => x.state) arrival
  have againA : again.headA=c.headA := by
    have observation := congrArg (fun x : Configuration 6 a b => x.headA) arrival
    exact observation
  have againB : again.headB=half := by
    have observation := congrArg (fun x : Configuration 6 a b => x.headB) arrival
    exact observation
  have rawA : again.tapeA=c.tapeA := by
    have observation := congrArg (fun x : Configuration 6 a b => x.tapeA) arrival
    exact observation
  have rawB : again.tapeB=first.tapeB := by
    have observation := congrArg (fun x : Configuration 6 a b => x.tapeB) arrival
    exact observation
  have againMarked : rulerSourceCertified D h again := by
    constructor
    · intro j hj
      rw [againA,rawA]
      exact source.1 j hj
    · intro j hj
      rw [againA,rawA]
      exact source.2 j hj
  refine ⟨realFirst,middle,againA,againB,rawA,rawB,?_⟩
  intro t ht
  have exactRun : r (2*h+1+t)=run T again t := append c (2*h+1) t
  rw [exactRun]
  exact rulerDoubleStream D true h again positive mode againMarked t ht

end TwoTapes.Physical.Preparation
