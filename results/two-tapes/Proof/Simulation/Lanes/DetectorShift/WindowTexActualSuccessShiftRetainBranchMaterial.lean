module
public import WindowTexActualMovingSlotCapFactorMaterial
public import WindowTexActualDetectorActualBSharedRecordMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Copy the actual retained suffix from the current W through
the disjoint active-slot stage. The true W-high controls the
stop, not the near cap. At W-high only, the A cap decides
whether the retained suffix fills the complete stage (a=0)
or one actual right step reaches the next append cell. The
existing last paid row now chooses terminal 1 or 2 respectively;
no extra physical tick or write has been inserted. -/
def texActualSuccessShiftRetainBranchRows {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (wall : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool) :
    Table 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  fun q x y=>if q=0 then
    let word := texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) y) lane
    ⟨if wall y then (if texEpochSlotOneWindowCap x then 1 else 2) else 0,texEpochIncomingSlotPut hp E lane x word,y,
      if wall y && texEpochSlotOneWindowCap x then .stay else .right,
      if wall y then .stay else .right⟩
  else ⟨q,x,y,.stay,.stay⟩

private def texActualSuccessShiftRetainBranchPaint {a : Nat} (put : Nat→Fin a→Fin a) (initial : Int→Fin a) (base : Int) :
    Nat→Int→Fin a
  | 0=>initial
  | t+1=>overwrite (texActualSuccessShiftRetainBranchPaint put initial base t) (base+Int.ofNat t) (put t (initial (base+Int.ofNat t)))

private theorem texActualSuccessShiftRetainBranchOutside {a : Nat} (put : Nat→Fin a→Fin a) (initial : Int→Fin a)
    (base z : Int) (t : Nat) (away : ∀ i<t,z≠base+Int.ofNat i) :
    texActualSuccessShiftRetainBranchPaint put initial base t z=initial z := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [texActualSuccessShiftRetainBranchPaint,overwrite,ite_eq_right (away t (Nat.lt_succ_self t))]
    exact ih (fun i hi=>away i (by omega))

private theorem texActualSuccessShiftRetainBranchInside {a : Nat} (put : Nat→Fin a→Fin a) (initial : Int→Fin a)
    (base : Int) (t i : Nat) (hi : i<t) :
    texActualSuccessShiftRetainBranchPaint put initial base t (base+Int.ofNat i)=put i (initial (base+Int.ofNat i)) := by
  induction t with
  | zero=>omega
  | succ t ih=>
    by_cases eq : i=t
    · subst i
      simp [texActualSuccessShiftRetainBranchPaint,overwrite]
    · have ne : base+Int.ofNat i≠base+Int.ofNat t := by
        change base+(i:Int)≠base+(t:Int)
        omega
      rw [texActualSuccessShiftRetainBranchPaint,overwrite,ite_eq_right ne]
      exact ih (by omega)

theorem texActualSuccessShiftRetainBranchMeasured {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (wall : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (c : Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (m used : Nat) (mp : 0<m) (fit : used≤m)
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=0∨i=6*m))
    (wallChart : ∀ i≤6*m-used,wall (c.tapeB (c.headB+Int.ofNat i))=decide (i=6*m-used))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤6*m-used,ownsB (c.headB+Int.ofNat i)) :
    let T := texActualSuccessShiftRetainBranchRows hp hd hh hr hg E lane wall
    let R := run T c
    let span := 6*m-used
    let paid := span+1
    let y := R paid
    (∀ t<paid,(R t).state=0) ∧ y.state=(if used=0 then 1 else 2) ∧
    y.headA=c.headA+Int.ofNat (span+(if used=0 then 0 else 1)) ∧
    y.headB=c.headB+Int.ofNat span ∧ y.tapeB=c.tapeB ∧
    (∀ i≤span,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) lane) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,texEpochIncomingSlotProtected hp ((R t).tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ t≤paid,∀ j,j≠lane→∀ z,texEpochIncomingSlotDatum hp E ((R t).tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ t≤paid,∀ z,¬writesA z→(R t).tapeA z=c.tapeA z) := by
  intro T R span paid y
  have spanPos : 0<span := by dsimp [span]; omega
  have maxSpan : span≤6*m := Nat.sub_le _ _
  have capLast : (span=0∨span=6*m)↔used=0 := by dsimp [span] at *; omega
  let word := fun i=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) lane
  let put := fun (i : Nat) (w : Fin (TexActualSuccessShiftA p a))=>texEpochIncomingSlotPut hp E lane w (word i)
  let paint := texActualSuccessShiftRetainBranchPaint put c.tapeA c.headA
  have echo {d : Nat} (tape : Int→Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have actual (t : Nat) (ht : t≤span) :
      R t=⟨0,paint t,c.tapeB,c.headA+Int.ofNat t,c.headB+Int.ofNat t⟩ := by
    induction t with
    | zero =>
      change c=⟨0,c.tapeA,c.tapeB,c.headA+0,c.headB+0⟩
      simp only [Int.add_zero,←entry]
    | succ t ih =>
      have before : t<span := by omega
      have frame := ih before.le
      have fresh : paint t (c.headA+Int.ofNat t)=c.tapeA (c.headA+Int.ofNat t) :=
        texActualSuccessShiftRetainBranchOutside put c.tapeA c.headA _ t (fun i hi eq=>by
          change c.headA+(t:Int)=c.headA+(i:Int) at eq
          omega)
      have notWall : wall (c.tapeB (c.headB+Int.ofNat t))=false :=
        (wallChart t before.le).trans (decide_eq_false (Nat.ne_of_lt before))
      change step T (R t)=_
      rw [frame]
      unfold step
      dsimp only [T,texActualSuccessShiftRetainBranchRows]
      rw [ite_eq_left rfl,fresh,notWall,echo]
      simp [paint,texActualSuccessShiftRetainBranchPaint,put,word,Motion.delta,Int.add_assoc]
  have endExact : y=⟨if used=0 then 1 else 2,paint paid,c.tapeB,c.headA+Int.ofNat (span+(if used=0 then 0 else 1)),c.headB+Int.ofNat span⟩ := by
    have fresh : paint span (c.headA+Int.ofNat span)=c.tapeA (c.headA+Int.ofNat span) :=
      texActualSuccessShiftRetainBranchOutside put c.tapeA c.headA _ span (fun i hi eq=>by
        change c.headA+(span:Int)=c.headA+(i:Int) at eq
        omega)
    have capNow : texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat span))=decide (used=0) :=
      (cap span maxSpan).trans (decide_eq_decide.mpr capLast)
    have hitWall : wall (c.tapeB (c.headB+Int.ofNat span))=true :=
      (wallChart span le_rfl).trans (decide_eq_true_eq.mpr rfl)
    change step T (R span)=_
    rw [actual span le_rfl]
    unfold step
    dsimp only [T,texActualSuccessShiftRetainBranchRows]
    rw [ite_eq_left rfl,fresh,hitWall,capNow,echo]
    by_cases empty : used=0 <;>
      simp [empty,paint,texActualSuccessShiftRetainBranchPaint,put,word,paid,Motion.delta,Int.add_assoc]
  have readFrame (t : Nat) (ht : t≤paid) : (R t).tapeA=paint t := by
    by_cases before : t≤span
    · rw [actual t before]
    · have eq : t=paid := by dsimp [paid] at *; omega
      rw [eq,show R paid=y from rfl,endExact]
  refine ⟨?_,congrArg Configuration.state endExact,congrArg Configuration.headA endExact,
     congrArg Configuration.headB endExact,(by rw [endExact]),?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [actual t (by dsimp [paid] at ht; omega)]
  · intro i hi
    rw [endExact]
    change texEpochIncomingSlotDatum hp E (paint paid (c.headA+Int.ofNat i)) lane=_
    rw [show paint paid (c.headA+Int.ofNat i)=put i (c.tapeA (c.headA+Int.ofNat i)) from
      texActualSuccessShiftRetainBranchInside put c.tapeA c.headA paid i (by dsimp [paid]; omega)]
    exact ((texEpochIncomingSlotPutFields hp E lane _ _).2 lane).trans (ite_eq_left rfl)
  · intro t ht
    by_cases before : t≤span
    · rw [actual t before]
      exact ⟨(leaseA t (before.trans maxSpan)).1,leaseB t before⟩
    · have eq : t=paid := by dsimp [paid] at *; omega
      rw [eq,show R paid=y from rfl,endExact]
      have bound : span+(if used=0 then 0 else 1)≤6*m := by dsimp [span]; split <;> omega
      exact ⟨(leaseA _ bound).1,leaseB span le_rfl⟩
  · intro t ht z
    rw [readFrame t ht]
    by_cases cell : ∃ i<t,z=c.headA+Int.ofNat i
    · obtain ⟨i,hi,eq⟩ := cell
      rw [eq,show paint t (c.headA+Int.ofNat i)=put i (c.tapeA (c.headA+Int.ofNat i)) from
        texActualSuccessShiftRetainBranchInside put c.tapeA c.headA t i hi]
      exact (texEpochIncomingSlotPutFields hp E lane _ _).1
    · have held : paint t z=c.tapeA z :=
        texActualSuccessShiftRetainBranchOutside put c.tapeA c.headA z t (fun i hi eq=>cell ⟨i,hi,eq⟩)
      rw [held]
  · intro t ht j hj z
    rw [readFrame t ht]
    by_cases cell : ∃ i<t,z=c.headA+Int.ofNat i
    · obtain ⟨i,hi,eq⟩ := cell
      rw [eq,show paint t (c.headA+Int.ofNat i)=put i (c.tapeA (c.headA+Int.ofNat i)) from
        texActualSuccessShiftRetainBranchInside put c.tapeA c.headA t i hi]
      exact ((texEpochIncomingSlotPutFields hp E lane _ _).2 j).trans (ite_eq_right hj)
    · have held : paint t z=c.tapeA z :=
        texActualSuccessShiftRetainBranchOutside put c.tapeA c.headA z t (fun i hi eq=>cell ⟨i,hi,eq⟩)
      rw [held]
  · intro t ht z no
    rw [readFrame t ht]
    apply texActualSuccessShiftRetainBranchOutside
    intro i hi eq
    exact no (eq.symm ▸ (leaseA i (by dsimp [paid,span] at *; omega)).2)

end TwoTapes.Physical.Preparation
