module
public import WindowTexActualDetectorActualBSharedRecordMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- After the actual all-lane pass, read updated outgoing glyphs
from sign-oriented W into the current active slot's first m
selected tuple cells. The actual recovered saved prefix decides
which cells receive data. Its validity is retained, never replaced
by a logical head mark. B advances only on a valid cell. -/
def texOriginalActualWindowShiftEmitRows {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (high : Fin (2*TexOriginalDirectDonorA p h)→Bool) :
    Table 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  fun q x y=>if q=0 then
    let valid := (texEpochIncomingSlotDatum hp E x lane).2
    let glyph := (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) y) lane).1
    ⟨if high x then 1 else 0,
      if valid then texEpochIncomingSlotPut hp E lane x (glyph,true) else x,y,
      if high x then .stay else .right,if valid then .right else .stay⟩
  else ⟨q,x,y,.stay,.stay⟩

private def texOriginalShiftEmitPaint {a : Nat} (put : Nat→Fin a→Fin a) (initial : Int→Fin a) (base : Int) :
    Nat→Int→Fin a
  | 0=>initial
  | t+1=>overwrite (texOriginalShiftEmitPaint put initial base t) (base+Int.ofNat t) (put t (initial (base+Int.ofNat t)))

private theorem texOriginalShiftEmitPaintOutside {a : Nat} (put : Nat→Fin a→Fin a) (initial : Int→Fin a)
    (base z : Int) (t : Nat) (away : ∀ i<t,z≠base+Int.ofNat i) :
    texOriginalShiftEmitPaint put initial base t z=initial z := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [texOriginalShiftEmitPaint,overwrite,ite_eq_right (away t (Nat.lt_succ_self t))]
    exact ih (fun i hi=>away i (by omega))

private theorem texOriginalShiftEmitPaintInside {a : Nat} (put : Nat→Fin a→Fin a) (initial : Int→Fin a)
    (base : Int) (t i : Nat) (hi : i<t) :
    texOriginalShiftEmitPaint put initial base t (base+Int.ofNat i)=put i (initial (base+Int.ofNat i)) := by
  induction t with
  | zero=>omega
  | succ t ih=>
    by_cases same : i=t
    · subst i
      simp [texOriginalShiftEmitPaint,overwrite]
    · have ne : base+Int.ofNat i≠base+Int.ofNat t := by
        intro eq
        change base+(i:Int)=base+(t:Int) at eq
        apply same
        omega
      rw [texOriginalShiftEmitPaint,overwrite,ite_eq_right ne]
      exact ih (by omega)

/-- All actual m short cells visited, selected prefix receives the
true current updated W glyphs, empty prefix leaves B unmoved.
The reached B position is the first retained W column, with raw
W/data/head marks unchanged. Protected A, all other lanes and
exterior are physical row consequences. -/
theorem texOriginalActualWindowShiftEmits {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (high : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (m used : Nat) (mp : 0<m) (fit : used≤m)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i);
      (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ high w=decide (i+1=m))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤used,ownsB (c.headB+Int.ofNat i)) :
    let T := texOriginalActualWindowShiftEmitRows hp hd hh hr hg E lane high
    let R := run T c
    let y := R m
    (∀ t<m,(R t).state=0) ∧ y.state=1 ∧ y.headA=c.headA+Int.ofNat (m-1) ∧ y.headB=c.headB+Int.ofNat used ∧ y.tapeB=c.tapeB ∧
    (∀ i<used,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) lane).1,true)) ∧
    (∀ i<m,(texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane).2=decide (i<used)) ∧
       (∀ t≤m,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤m,∀ z,texEpochIncomingSlotProtected hp ((R t).tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ t≤m,∀ j,j≠lane→∀ z,texEpochIncomingSlotDatum hp E ((R t).tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ t≤m,∀ z,¬writesA z→(R t).tapeA z=c.tapeA z) := by
  intro T R y
  let glyph := fun i=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) lane).1
  let put := fun i (w : Fin (2*TexOriginalDirectDonorA p h))=>if i<used then texEpochIncomingSlotPut hp E lane w (glyph i,true) else w
  let paint := texOriginalShiftEmitPaint put c.tapeA c.headA
  have echo {d : Nat} (tape : Int→Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have actual (t : Nat) (ht : t≤m) :
      R t=⟨if t=m then 1 else 0,paint t,c.tapeB,c.headA+Int.ofNat (min t (m-1)),c.headB+Int.ofNat (min t used)⟩ := by
    induction t with
    | zero =>
      rw [ite_eq_right (Nat.ne_of_lt mp),Nat.zero_min,Nat.zero_min]
      change c=⟨0,c.tapeA,c.tapeB,c.headA+0,c.headB+0⟩
      simp only [Int.add_zero,←entry]
    | succ t ih =>
      have inside : t<m := by omega
      have frame := ih (by omega)
      rw [ite_eq_right (Nat.ne_of_lt inside),Nat.min_eq_left (by omega : t≤m-1)] at frame
      have fresh : paint t (c.headA+Int.ofNat t)=c.tapeA (c.headA+Int.ofNat t) :=
        texOriginalShiftEmitPaintOutside put c.tapeA c.headA _ t (fun i hi eq=>by
          change c.headA+(t:Int)=c.headA+(i:Int) at eq
          omega)
      have ⟨valid,cap⟩ := chart t inside
      change step T (R t)=_
      rw [frame]
      unfold step
      dsimp only [T,texOriginalActualWindowShiftEmitRows]
      rw [ite_eq_left rfl,fresh,valid,cap,echo]
      have paintNext : paint (t+1)=overwrite (paint t) (c.headA+Int.ofNat t)
          (put t (c.tapeA (c.headA+Int.ofNat t))) := rfl
      have headNextA : c.headA+Int.ofNat t+1=c.headA+Int.ofNat (t+1) := by
        change c.headA+(t:Int)+1=c.headA+((t+1:Nat):Int)
        omega
      have headNextB : c.headB+Int.ofNat t+1=c.headB+Int.ofNat (t+1) := by
        change c.headB+(t:Int)+1=c.headB+((t+1:Nat):Int)
        omega
      by_cases deposit : t<used
      · have bmin : min t used=t := Nat.min_eq_left (by omega)
        have bn : min (t+1) used=t+1 := Nat.min_eq_left (by omega)
        have hv : decide (t<used)=true := decide_eq_true_eq.mpr deposit
        have upd : put t (c.tapeA (c.headA+Int.ofNat t))=
            texEpochIncomingSlotPut hp E lane (c.tapeA (c.headA+Int.ofNat t)) (glyph t,true) := ite_eq_left deposit
        rw [hv,bmin,bn]
        by_cases stop : t+1=m
        · have hs : decide (t+1=m)=true := decide_eq_true_eq.mpr stop
          have an : min (t+1) (m-1)=t := by omega
          rw [hs,ite_eq_left stop,an]
          change (⟨1,overwrite (paint t) (c.headA+Int.ofNat t)
              (texEpochIncomingSlotPut hp E lane (c.tapeA (c.headA+Int.ofNat t)) (glyph t,true)),
              c.tapeB,c.headA+Int.ofNat t+0,c.headB+Int.ofNat t+1⟩ :
              Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) =
            ⟨1,paint (t+1),c.tapeB,c.headA+Int.ofNat t,c.headB+Int.ofNat (t+1)⟩
          rw [←upd,←paintNext,Int.add_zero,headNextB]
        · have hs : decide (t+1=m)=false := decide_eq_false_iff_not.mpr stop
          have an : min (t+1) (m-1)=t+1 := Nat.min_eq_left (by omega)
          rw [hs,ite_eq_right stop,an]
          change (⟨0,overwrite (paint t) (c.headA+Int.ofNat t)
              (texEpochIncomingSlotPut hp E lane (c.tapeA (c.headA+Int.ofNat t)) (glyph t,true)),
              c.tapeB,c.headA+Int.ofNat t+1,c.headB+Int.ofNat t+1⟩ :
              Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) =
            ⟨0,paint (t+1),c.tapeB,c.headA+Int.ofNat (t+1),c.headB+Int.ofNat (t+1)⟩
          rw [←upd,←paintNext,headNextA,headNextB]
      · have bmin : min t used=used := Nat.min_eq_right (by omega)
        have bn : min (t+1) used=used := Nat.min_eq_right (by omega)
        have hv : decide (t<used)=false := decide_eq_false_iff_not.mpr deposit
        have upd : put t (c.tapeA (c.headA+Int.ofNat t))=c.tapeA (c.headA+Int.ofNat t) := ite_eq_right deposit
        rw [hv,bmin,bn]
        by_cases stop : t+1=m
        · have hs : decide (t+1=m)=true := decide_eq_true_eq.mpr stop
          have an : min (t+1) (m-1)=t := by omega
          rw [hs,ite_eq_left stop,an]
          change (⟨1,overwrite (paint t) (c.headA+Int.ofNat t) (c.tapeA (c.headA+Int.ofNat t)),
              c.tapeB,c.headA+Int.ofNat t+0,c.headB+Int.ofNat used+0⟩ :
              Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) =
            ⟨1,paint (t+1),c.tapeB,c.headA+Int.ofNat t,c.headB+Int.ofNat used⟩
          rw [←upd,←paintNext]
          simp only [Int.add_zero]
        · have hs : decide (t+1=m)=false := decide_eq_false_iff_not.mpr stop
          have an : min (t+1) (m-1)=t+1 := Nat.min_eq_left (by omega)
          rw [hs,ite_eq_right stop,an]
          change (⟨0,overwrite (paint t) (c.headA+Int.ofNat t) (c.tapeA (c.headA+Int.ofNat t)),
              c.tapeB,c.headA+Int.ofNat t+1,c.headB+Int.ofNat used+0⟩ :
              Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) =
            ⟨0,paint (t+1),c.tapeB,c.headA+Int.ofNat (t+1),c.headB+Int.ofNat used⟩
          rw [←upd,←paintNext,headNextA,Int.add_zero]
  have finalExact := actual m le_rfl
  rw [ite_eq_left rfl,Nat.min_eq_right (Nat.sub_le _ _),Nat.min_eq_right fit] at finalExact
  have endExact : y=⟨1,paint m,c.tapeB,c.headA+Int.ofNat (m-1),c.headB+Int.ofNat used⟩ := finalExact
  have fields (i : Nat) (hi : i<used) :
      texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=(glyph i,true) := by
    rw [endExact]
    change texEpochIncomingSlotDatum hp E (paint m (c.headA+Int.ofNat i)) lane=(glyph i,true)
    rw [show paint m (c.headA+Int.ofNat i)=put i (c.tapeA (c.headA+Int.ofNat i)) from
      texOriginalShiftEmitPaintInside put c.tapeA c.headA m i (by omega)]
    dsimp [put]
    rw [ite_eq_left hi]
    exact ((texEpochIncomingSlotPutFields hp E lane _ _).2 lane).trans (ite_eq_left rfl)
  refine ⟨?_,congrArg Configuration.state endExact,congrArg Configuration.headA endExact,congrArg Configuration.headB endExact,
    (by rw [endExact]),fields,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [actual t ht.le,ite_eq_right (Nat.ne_of_lt ht)]
  · intro i hi
    by_cases valid : i<used
    · rw [fields i valid,show decide (i<used)=true from decide_eq_true_eq.mpr valid]
    · rw [endExact]
      change (texEpochIncomingSlotDatum hp E (paint m (c.headA+Int.ofNat i)) lane).2=_
      rw [show paint m (c.headA+Int.ofNat i)=put i (c.tapeA (c.headA+Int.ofNat i)) from
        texOriginalShiftEmitPaintInside put c.tapeA c.headA m i hi]
      dsimp [put]
      rw [ite_eq_right valid]
      exact (chart i hi).1
  · intro t ht
    rw [actual t ht]
    exact ⟨(leaseA _ ((Nat.min_le_right _ _).trans_lt (Nat.sub_lt mp (by decide)))).1,leaseB _ (Nat.min_le_right _ _)⟩
  · intro t ht z
    rw [actual t ht]
    change texEpochIncomingSlotProtected hp (paint t z)=texEpochIncomingSlotProtected hp (c.tapeA z)
    by_cases inside : ∃ i<t,z=c.headA+Int.ofNat i
    · obtain ⟨i,hi,eq⟩ := inside
      rw [eq,show paint t (c.headA+Int.ofNat i)=put i (c.tapeA (c.headA+Int.ofNat i)) from
        texOriginalShiftEmitPaintInside put c.tapeA c.headA t i hi]
      dsimp [put]
      by_cases valid : i<used
      · rw [ite_eq_left valid]; exact (texEpochIncomingSlotPutFields hp E lane _ _).1
      · rw [ite_eq_right valid]
    · have unchanged : paint t z=c.tapeA z :=
        texOriginalShiftEmitPaintOutside put c.tapeA c.headA z t (fun i hi eq=>inside ⟨i,hi,eq⟩)
      rw [unchanged]
  · intro t ht j hj z
    rw [actual t ht]
    change texEpochIncomingSlotDatum hp E (paint t z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j
    by_cases inside : ∃ i<t,z=c.headA+Int.ofNat i
    · obtain ⟨i,hi,eq⟩ := inside
      rw [eq,show paint t (c.headA+Int.ofNat i)=put i (c.tapeA (c.headA+Int.ofNat i)) from
        texOriginalShiftEmitPaintInside put c.tapeA c.headA t i hi]
      dsimp [put]
      by_cases valid : i<used
      · rw [ite_eq_left valid]; exact ((texEpochIncomingSlotPutFields hp E lane _ _).2 j).trans (ite_eq_right hj)
      · rw [ite_eq_right valid]
    · have unchanged : paint t z=c.tapeA z :=
        texOriginalShiftEmitPaintOutside put c.tapeA c.headA z t (fun i hi eq=>inside ⟨i,hi,eq⟩)
      rw [unchanged]
  · intro t ht z no
    rw [actual t ht]
    change paint t z=c.tapeA z
    apply texOriginalShiftEmitPaintOutside
    intro i hi eq
    exact no (eq.symm ▸ (leaseA i (by omega)).2)

end TwoTapes.Physical.Preparation
