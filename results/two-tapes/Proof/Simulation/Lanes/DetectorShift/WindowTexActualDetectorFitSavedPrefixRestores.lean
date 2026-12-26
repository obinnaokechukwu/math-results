module
public import WindowTexActualDetectorSelectedSignedCapture
public import WindowTexOriginalActualWindowFitPrefixWalk
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Restore the actual saved incoming prefix through the current
repainted A short stripe after the child returned. The old active
slot payload is not a source: every m-cell datum, including the
real valid bit, is read from the physically retained saved B band.
The short guides are independently retained by their actual
protected observer; A is then genuinely rewound to its low. -/
theorem texActualDetectorFitSavedPrefixRestores {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high : Fin ((2*TexOriginalDirectDonorA p h))→Bool)
    (lowFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→low x=low y)
    (highFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→high x=high y)
    (c : Configuration 2 ((2*TexOriginalDirectDonorA p h)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (m used : Nat) (mp : 0<m) (_fit : used≤m) (entry : c.state=0)
    (ruler : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (saved : ∀ i<m,(texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) lane).2=decide (i<used))
    (ownsA ownsB writesA : Int→Prop) (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (c.headB+Int.ofNat i)) :
    let capture := texActualDetectorSignedCaptureTable (h:=h) hp hd hh hr E lane hg false high
    let rewind := signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexActualDetectorRawB p b) low .left .stay false
    let T := phaseSpliceTable capture rewind (1:Fin 2) (0:Fin 2)
    let R := run T (phaseSpliceOldCfg 2 c)
    let out := R (m+m)
    (∀ t<m+m,(R t).state≠phaseSpliceNewMode 2 (1:Fin 2)) ∧ out.state=phaseSpliceNewMode 2 (1:Fin 2) ∧
    out.headA=c.headA ∧ out.headB=c.headB+Int.ofNat (m-1) ∧ out.tapeB=c.tapeB ∧
    (∀ i<m,let w:=out.tapeA (c.headA+Int.ofNat i)
      (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ high w=decide (i+1=m) ∧ low w=decide (i=0)) ∧
    (∀ i<m,texEpochIncomingSlotDatum hp E (out.tapeA (c.headA+Int.ofNat i)) lane=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) lane) ∧
    (∀ z,texEpochIncomingSlotProtected hp (out.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (out.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ t≤m+m,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro capture rewind T R out
  have time : m-1+1=m := by omega
  have cap (i : Nat) (hi : i≤m-1) : high (c.tapeA (c.headA+Int.ofNat i))=decide (i=m-1) := by
    exact ((ruler i (by omega)).2).trans (decide_eq_decide.mpr (by omega))
  obtain ⟨early,hit,aEnd,bEnd,heldB,copied,visits,heldProtected,other,_⟩ :=
    texActualDetectorSelectedSignedCapture hp hd hh hr E lane hg false high c (m-1) entry cap ownsA ownsB writesA
      (fun i hi=>leaseA i (by omega)) (fun i hi=>leaseB i (by omega))
  rw [time] at early hit aEnd bEnd heldB copied visits
  let x := phaseSpliceView (0:Fin 2) (run capture c m)
  have xA : x.headA=c.headA+Int.ofNat (m-1) := aEnd
  have xB : x.headB=c.headB+Int.ofNat (m-1) := bEnd
  have lowNow (i : Nat) (hi : i<m) : low (x.tapeA (c.headA+Int.ofNat i))=decide (i=0) :=
    (lowFactors _ _ (heldProtected m _)).trans (ruler i hi).1
  have addr (i : Nat) (hi : i<m) : signedRulerAddress x.headA .left i=c.headA+Int.ofNat (m-1-i) := by
    rw [xA]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    change c.headA+((m-1:Nat):Int)+(-(i:Int))=c.headA+((m-1-i:Nat):Int)
    omega
  have sees (i : Nat) (hi : i<m) : low (x.tapeA (signedRulerAddress x.headA .left i))=decide (i+1=m) := by
    rw [addr i hi]
    exact (lowNow _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  obtain ⟨rwEarly,rwDone,rwVisit⟩ := signedRulerDriveRun low .left .stay false x m mp rfl sees ownsA ownsB
    (fun i hi=>by rw [addr i hi]; exact (leaseA _ (by omega)).1)
    (fun i _=>by rw [xB]; simpa [signedRulerAddress,Motion.delta] using leaseB (m-1) (by omega))
  have rewindRead : ReadOnlyBankRun rewind x m 1 c.headA (c.headB+Int.ofNat (m-1)) ownsA ownsB := by
    refine ⟨?_,?_,rwVisit⟩
    · intro t ht
      rw [rwEarly t ht]
      change (0:Fin 2)≠1
      decide
    rw [rwDone,addr _ (by omega),xB]
    simp [signedRulerAddress,Motion.delta]
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst capture rewind (1:Fin 2) (0:Fin 2) c m hit
    (fun t ht=>by rw [early t ht]; decide)
  have preR (t : Nat) (ht : t≤m) : R t=phaseSpliceOldCfg 2 (run capture c t) := pre t ht
  have postR (i : Nat) : R (m+(i+1))=phaseSpliceNewCfg 2 (run rewind x (i+1)) := post i
  have last := postR (m-1)
  rw [time] at last
  have endExact : out=⟨phaseSpliceNewMode 2 (1:Fin 2),(run capture c m).tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (m-1)⟩ := by
    change R (m+m)=_
    rw [last,rewindRead.2.1]
    have raw : x.tapeB=c.tapeB := heldB
    rw [raw]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    by_cases before : t≤m
    · rw [preR t before] at eq
      have v := congrArg Fin.val eq
      change (run capture c t).state.val=3 at v
      have bound := (run capture c t).state.isLt
      omega
    · have split : t=m+((t-m-1)+1) := by omega
      rw [split,postR (t-m-1)] at eq
      have v := congrArg Fin.val eq
      change 2+(run rewind x (t-m-1+1)).state.val=3 at v
      have state : (run rewind x (t-m-1+1)).state=1 := by apply Fin.ext; omega
      exact rewindRead.1 _ (by omega) state
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · intro i hi
    rw [endExact]
    exact ⟨(congrArg Prod.snd (copied i (by omega))).trans (saved i hi),
      (highFactors _ _ (heldProtected m _)).trans (ruler i hi).2,(lowFactors _ _ (heldProtected m _)).trans (ruler i hi).1⟩
  · intro i hi
    rw [endExact]; exact copied i (by omega)
  · intro z
    rw [endExact]; exact heldProtected m z
  · intro j hj z
    rw [endExact]; exact other j hj m z
  · intro t ht
    by_cases before : t≤m
    · rw [preR t before]; exact visits t before
    · have split : t=m+((t-m-1)+1) := by omega
      rw [split,postR (t-m-1)]
      exact rewindRead.2.2 _ (by omega)

end TwoTapes.Physical.Preparation
