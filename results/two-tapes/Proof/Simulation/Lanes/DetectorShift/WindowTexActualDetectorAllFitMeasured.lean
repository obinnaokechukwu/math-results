module
public import WindowTexActualDetectorFitPrefixStep
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual fixed all-lane test has a single cumulative paid run.
Every lane is scanned from the genuinely reached previous output;
saved prefixes, the physical window and every other raw field
are retained as specified, with no intervening shift. -/
theorem texActualDetectorAllFitMeasured {p hRaw b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high : Fin ((2*TexOriginalDirectDonorA p hRaw))→Bool)
    (lowFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→low x=low y)
    (highFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→high x=high y)
    (Aj W : Int) (m : Nat) (used head : Fin k→Nat)
    (mp : 0<m) (usedCap : ∀ j,used j≤m) (headCap : ∀ j,head j≤6*m)
    (base : Configuration 90 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (entry : base.state=0) (atA : base.headA=Aj) (atB : base.headB=W+Int.ofNat (6*m))
    (ruler : ∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (saved : ∀ j i,i<m→(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).2=decide (i<used j))
    (wall : ∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (wallChart : ∀ i≤6*m,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat i))=decide (i=0))
    (mark : ∀ j i,i≤6*m→(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat i))) j).2=decide (i=head j))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (Aj+Int.ofNat i) ∧ writesA (Aj+Int.ofNat i))
    (leaseB : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→ ownsB z)
    (grant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let T:=texActualDetectorAllFitTable hk hp hd hh hr hg D E low high
    let cost:=fun l : Fin k=>texOriginalActualFitLanePaid m (used l)
    let paid:=texActualLaneClockMaterial cost k
    let R:=run T (texActualFixedLanePrefixSeedMaterial base (k-1))
    let y:=R paid
    let failed:=texOriginalActualFitPrefixFailed m used head k
    y.state=(if failed then texActualDetectorAllFitFailStop k else texActualDetectorAllFitPassStop k) ∧
    (∀ t<paid,(R t).state≠texActualDetectorAllFitFailStop k∧(R t).state≠texActualDetectorAllFitPassStop k) ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ paid≤k*(40*m) ∧
    (failed=true ↔ ∃ j : Fin k,¬(2*m+used j≤head j∧head j≤4*m+used j)) ∧
    TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base k
      (phaseSpliceView (texOriginalActualFitStickyLaunch failed) y) := by
  intro T cost paid R y failed
  let banks:=fun j : Fin k=>texOriginalActualFitStickyLane (texActualDetectorFitLaneTable hp hd hh hr hg D E j low high)
  let start:=texOriginalActualFitStickyStart banks cost base
  have causal : ∀ n≤k,TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base n (start n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact texActualDetectorFitPrefixInitial hp hd hh hr hg D E Aj W m used head base entry atA atB
    | succ n ih =>
      intro nl
      have h:n<k := by omega
      let j : Fin k:=⟨n,h⟩
      have old:=ih (by omega)
      obtain ⟨_,_,_,_,next⟩:=texActualDetectorFitPrefixStep hp hd hh hr hg D E low high lowFactors highFactors
        Aj W m used head mp j (usedCap j) (headCap j) base (start n) old ruler savedLeft (saved j)
        wall wallChart left (mark j) ownsA ownsB writesA writesB leaseA leaseB grant
      change TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base (n+1)
        (texOriginalActualFitStickyStart banks cost base (n+1))
      rw [texOriginalActualFitStickyStart,dite_eq_left h]
      exact next
  have each := fun j : Fin k=>texActualDetectorFitPrefixStep hp hd hh hr hg D E low high lowFactors highFactors
        Aj W m used head mp j (usedCap j) (headCap j) base (start j.val) (causal j.val j.isLt.le)
        ruler savedLeft (saved j) wall wallChart left (mark j) ownsA ownsB writesA writesB leaseA leaseB grant
  have measured : ∀ j : Fin k,
      let x:=start j.val
      let Q:=run (banks j) x
      ((Q (cost j)).state=texOriginalActualFitFailed∨(Q (cost j)).state=texOriginalActualFitPassed) ∧
      (∀ t<cost j,(Q t).state≠texOriginalActualFitFailed∧(Q t).state≠texOriginalActualFitPassed) ∧
      (∀ t≤cost j,ownsA (Q t).headA∧ownsB (Q t).headB) := by
    intro j x Q
    obtain ⟨last,early,visits,_,_⟩:=each j
    refine ⟨?_,early,visits⟩
    by_cases fail:texOriginalActualFitPrefixFailed m used head (j.val+1)=true
    · exact Or.inl (last.trans (by rw [fail]; rfl))
    · have no:=Bool.eq_false_iff.mpr fail
      exact Or.inr (last.trans (by rw [no]; rfl))
  have pos : ∀ j,0<cost j := by intro j; dsimp [cost,texOriginalActualFitLanePaid]; omega
  have lastLt:k-1<k := by omega
  let last : Fin k:=⟨k-1,lastLt⟩
  have n:k-1+1=k := by omega
  obtain ⟨pose,_,early,visits⟩:=texOriginalActualFitStickyPrefixMeasured banks cost pos base ownsA ownsB measured (k-1) lastLt
  let out:=run (banks last) (start last.val) (cost last)
  have exactPose : y=phaseSpliceNewCfg (90*(k-1)) out := by
    change run T (texActualFixedLanePrefixSeedMaterial base (k-1)) (texActualLaneClockMaterial cost k)=_
    have clockEq : texActualLaneClockMaterial cost k=texActualLaneClockMaterial cost (k-1+1) :=
      congrArg (texActualLaneClockMaterial cost) n.symm
    rw [clockEq]
    exact pose
  obtain ⟨lastMode,_,_,_,lastChart⟩:=each last
  have mode : out.state=if failed then texOriginalActualFitFailed else texOriginalActualFitPassed := by
    have localMode : out.state=(if texOriginalActualFitPrefixFailed m used head (k-1+1) then
        texOriginalActualFitFailed else texOriginalActualFitPassed) := lastMode
    rw [n] at localMode
    exact localMode
  have f : decide (out.state=texOriginalActualFitFailed)=failed := by rw [mode]; cases failed <;> decide
  have bound : ∀ n≤k,texActualLaneClockMaterial cost n≤n*(40*m) := by
    intro n
    induction n with
    | zero => intro _; change 0≤0*(40*m); exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have lt:n<k := by omega
      have localCap:cost ⟨n,lt⟩≤40*m := (each ⟨n,lt⟩).2.2.2.1
      have old:=ih (by omega)
      rw [texActualLaneClockMaterial,dite_eq_left lt,Nat.succ_mul]
      omega
  refine ⟨?_,?_,?_,bound k le_rfl,?_,?_⟩
  · rw [exactPose]
    change phaseSpliceNewMode (90*(k-1)) out.state=_
    rw [mode]
    cases failed <;> rfl
  · intro t ht
    exact early t (by rw [n]; exact ht)
  · intro t ht
    exact visits t (by rw [n]; exact ht)
  · change texOriginalActualFitPrefixFailed m used head k=true ↔ _
    rw [texOriginalActualFitPrefixFailedRead]
    constructor
    · rintro ⟨j,_,bad⟩; exact ⟨j,bad⟩
    · rintro ⟨j,bad⟩; exact ⟨j,j.isLt,bad⟩
  · rw [exactPose]
    change TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base k
      (phaseSpliceView (texOriginalActualFitStickyLaunch failed) out)
    have localChart : TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base (k-1+1)
        (phaseSpliceView (texOriginalActualFitStickyLaunch (decide (out.state=texOriginalActualFitFailed))) out) := lastChart
    rw [n] at localChart
    rw [f] at localChart
    exact localChart

end TwoTapes.Physical.Preparation
