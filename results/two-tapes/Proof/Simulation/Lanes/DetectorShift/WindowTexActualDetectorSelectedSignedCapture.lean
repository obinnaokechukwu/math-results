module
public import WindowTexActualEpochIncomingSlotLens
public import WindowTexActualDetectorRepaintCustodyCore
public import WindowTexActualEpochRecordLeftGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact raw stationary record shape read by the current R6 field decoder. This is the literal triple-ruler/header carrier inferred from the original read expression; no old missing module or allocator identity is assumed. -/
abbrev TexActualDetectorRawB (p b : Nat) := UnitRulerB (TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))

def texActualDetectorRawBLaneWord {p b k g : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (y : Fin (TexActualDetectorRawB p b)) (j : Fin k) : Fin g × Bool :=
  E (stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y)))) j

def texActualDetectorCaptureMotion (reverse : Bool) : Motion := if reverse then .left else .right

def texActualDetectorCaptureAddress (reverse : Bool) (z : Int) (i : Nat) : Int := if reverse then z-Int.ofNat i else z+Int.ofNat i

/-- Actual selected full-tuple signed B→A capture using any
genuinely authored physical cap observer. In particular active
saved-strip read uses its real current short end, while full
window staging uses the existing external inclusive cap. -/
def texActualDetectorSignedCaptureTable {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (reverse : Bool) (capRead : Fin ((2*TexOriginalDirectDonorA p h))→Bool) :
    Table 2 ((2*TexOriginalDirectDonorA p h)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b) :=
  fun q x y=>
    if q=0 then
      let v:=texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) y) lane
      let stop:=capRead x
      ⟨if stop then 1 else 0,texEpochIncomingSlotPut hp E lane x v,y,
        if stop then .stay else .right,if stop then .stay else texActualDetectorCaptureMotion reverse⟩
    else ⟨q,x,y,.stay,.stay⟩

private def texActualDetectorSignedCapturePaint {a : Nat} (put : Nat→Fin a→Fin a) (initial : Int→Fin a) (base : Int) :
    Nat→Int→Fin a
  | 0 => initial
  | t+1 => overwrite (texActualDetectorSignedCapturePaint put initial base t) (base+Int.ofNat t)
      (put t (initial (base+Int.ofNat t)))

private theorem texActualDetectorSignedCapturePaintOutside {a : Nat} (put : Nat→Fin a→Fin a) (initial : Int→Fin a)
    (base z : Int) (t : Nat) (away : ∀ i<t,z≠base+Int.ofNat i) :
    texActualDetectorSignedCapturePaint put initial base t z=initial z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [texActualDetectorSignedCapturePaint,overwrite,ite_eq_right (away t (Nat.lt_succ_self t))]
    exact ih (fun i hi=>away i (Nat.lt_trans hi (Nat.lt_succ_self _)))

private theorem texActualDetectorSignedCapturePaintInside {a : Nat} (put : Nat→Fin a→Fin a) (initial : Int→Fin a)
    (base : Int) (t i : Nat) (hi : i<t) :
    texActualDetectorSignedCapturePaint put initial base t (base+Int.ofNat i)=put i (initial (base+Int.ofNat i)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : i=t
    · subst i
      simp [texActualDetectorSignedCapturePaint,overwrite]
    · have ne : base+Int.ofNat i≠base+Int.ofNat t := by
        change base+(i:Int)≠base+(t:Int)
        omega
      rw [texActualDetectorSignedCapturePaint,overwrite,ite_eq_right ne]
      exact ih (by omega)

/-- Actual initial inclusive window capture from the true trailing
edge of the returned stationary record, through the exactly
measured slot-1 cap. All physical visits, the complete ordered
logical tuple including its mark, and every old A/other-lane
observer are paid and preserved at every prefix. -/
theorem texActualDetectorSelectedSignedCapture {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (reverse : Bool) (capRead : Fin ((2*TexOriginalDirectDonorA p h))→Bool)
    (c : Configuration 2 ((2*TexOriginalDirectDonorA p h)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (span : Nat) (entry : c.state=0)
    (cap : ∀ i≤span,capRead (c.tapeA (c.headA+Int.ofNat i))=decide (i=span))
    (ownsA ownsB writes : Int→Prop)
    (leaseA : ∀ i≤span,ownsA (c.headA+Int.ofNat i) ∧ writes (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤span,ownsB (texActualDetectorCaptureAddress reverse c.headB i)) :
    let T:=texActualDetectorSignedCaptureTable (h:=h) hp hd hh hr E lane hg reverse capRead
    let paid:=span+1
    let R:=run T c
    let y:=R paid
    (∀ t<paid,(R t).state=0) ∧ y.state=1 ∧
    y.headA=c.headA+Int.ofNat (span) ∧ y.headB=texActualDetectorCaptureAddress reverse c.headB (span) ∧
    y.tapeB=c.tapeB ∧
    (∀ i≤span,texEpochIncomingSlotDatum
      (h:=h) hp E
      (y.tapeA (c.headA+Int.ofNat i)) lane=
      texActualDetectorRawBLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (texActualDetectorCaptureAddress reverse c.headB i))) lane) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t z,texEpochIncomingSlotProtected hp ((R t).tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ t z,texEpochIncomingSlotDatum hp E ((R t).tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ t≤paid,∀ z,¬writes z→(R t).tapeA z=c.tapeA z) := by
  intro T paid R y
  let addr:=texActualDetectorCaptureAddress reverse c.headB
  let val:=fun i=>texActualDetectorRawBLaneWord hp hd hh hr E
    (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (addr i))) lane
  let put:=fun i (w : Fin ((2*TexOriginalDirectDonorA p h)))=>texEpochIncomingSlotPut hp E lane w (val i)
  let paint:=texActualDetectorSignedCapturePaint put c.tapeA c.headA
  have echo {q : Nat} (w : Int→Fin q) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have zeroB : addr 0=c.headB := by cases reverse <;> simp [addr,texActualDetectorCaptureAddress]
  have nextB (i : Nat) : addr i+(texActualDetectorCaptureMotion reverse).delta=addr (i+1) := by
    cases reverse
    · change c.headB+Int.ofNat i+1=c.headB+Int.ofNat (i+1)
      change c.headB+(i:Int)+1=c.headB+((i+1:Nat):Int)
      omega
    · change c.headB-(i:Int)-1=c.headB-((i+1:Nat):Int)
      omega
  have frame (t : Nat) (ht : t≤paid) :
      R t=⟨if t=paid then 1 else 0,paint t,c.tapeB,c.headA+Int.ofNat (min t (span)),addr (min t (span))⟩ := by
    induction t with
    | zero =>
      have nz : (0:Nat)≠paid := by dsimp [paid]; omega
      simp only [ite_eq_right nz,Nat.zero_min,zeroB]
      have hA0 : c.headA+Int.ofNat (0:Nat)=c.headA := by
        change c.headA+0=c.headA
        exact Int.add_zero _
      rw [show R 0=c from rfl,show paint 0=c.tapeA from rfl,hA0,←entry]
    | succ t ih =>
      have before : t<paid := by omega
      have bound : t≤span := by dsimp [paid] at before; omega
      have prior:=ih before.le
      rw [ite_eq_right (Nat.ne_of_lt before),Nat.min_eq_left bound] at prior
      have fresh : paint t (c.headA+Int.ofNat t)=c.tapeA (c.headA+Int.ofNat t) :=
        texActualDetectorSignedCapturePaintOutside put c.tapeA c.headA _ t (fun i hi eq=>by
          change c.headA+(t:Int)=c.headA+(i:Int) at eq
          omega)
      have edge:=cap t bound
      change step T (R t)=_
      rw [prior]
      unfold step T texActualDetectorSignedCaptureTable
      dsimp only
      rw [fresh,edge,ite_eq_left rfl]
      dsimp only
      rw [echo]
      by_cases final : t=span
      · simp [final,paint,texActualDetectorSignedCapturePaint,put,val,addr,Motion.delta]
        rfl
      · have ne : t+1≠paid := by dsimp [paid]; omega
        have mn : min (t+1) (span)=t+1 := by omega
        simp [ne,mn,final,paint,texActualDetectorSignedCapturePaint,put,val,Motion.delta]
        constructor
        · omega
        · change addr t+(texActualDetectorCaptureMotion reverse).delta=addr (t+1)
          exact nextB t
  have final:=frame paid (Nat.le_refl _)
  rw [ite_eq_left rfl,Nat.min_eq_right (by dsimp [paid]; omega)] at final
  have safe : TexRepaintRowCustody (texEpochIncomingSlotProtected hp) T := by
    intro q x w
    unfold T texActualDetectorSignedCaptureTable
    split
    · exact ⟨(texEpochIncomingSlotPutFields hp E lane x _).1,rfl⟩
    · exact ⟨rfl,rfl⟩
  have tapeHeld : y.tapeB=c.tapeB := by
    change (R paid).tapeB=c.tapeB
    rw [final]
  refine ⟨?_,congrArg Configuration.state final,congrArg Configuration.headA final,
    congrArg Configuration.headB final,tapeHeld,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [frame t ht.le,ite_eq_right (Nat.ne_of_lt ht)]
  · intro i hi
    change texEpochIncomingSlotDatum hp E ((R paid).tapeA (c.headA+Int.ofNat i)) lane=_
    rw [final]
    change texEpochIncomingSlotDatum hp E (paint paid (c.headA+Int.ofNat i)) lane=_
    rw [show paint paid (c.headA+Int.ofNat i)=put i (c.tapeA (c.headA+Int.ofNat i)) from
      texActualDetectorSignedCapturePaintInside put c.tapeA c.headA paid i (by dsimp [paid]; omega)]
    exact ((texEpochIncomingSlotPutFields hp E lane _ _).2 lane).trans (ite_eq_left rfl)
  · intro t ht
    rw [frame t ht]
    exact ⟨(leaseA _ (Nat.min_le_right _ _)).1,leaseB _ (Nat.min_le_right _ _)⟩
  · intro t z
    exact (texRepaintRunAllPrefixCustody _ T safe c t).1 z
  · intro j ne
    have other : TexRepaintRowCustody (fun w=>texEpochIncomingSlotDatum hp E w j) T := by
      intro q x w
      unfold T texActualDetectorSignedCaptureTable
      split
      · exact ⟨((texEpochIncomingSlotPutFields hp E lane x _).2 j).trans (ite_eq_right ne),rfl⟩
      · exact ⟨rfl,rfl⟩
    intro t z
    exact (texRepaintRunAllPrefixCustody _ T other c t).1 z
  · intro t ht z no
    rw [frame t ht]
    exact texActualDetectorSignedCapturePaintOutside put c.tapeA c.headA z t (fun i hi eq=>
      no (eq.symm ▸ (leaseA i (by dsimp [paid] at ht; omega)).2))


end TwoTapes.Physical.Preparation
