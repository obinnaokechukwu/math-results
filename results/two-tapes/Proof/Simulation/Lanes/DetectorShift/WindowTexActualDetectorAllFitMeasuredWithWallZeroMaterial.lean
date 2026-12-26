module
public import WindowTexActualDetectorFitPrefixStep
public import WindowTexActualDetectorFitLaneMeasuredWithWallZeroMaterial
public import WindowTexActualDetectorFitPrefixChart
import Lean.Elab.Tactic.Omega
public import WindowTexActualDetectorAllFitMeasured

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual next lane consumes the physically unchanged saved band,
short ruler and signed window. It cannot shift any window. The next
sticky launch is selected by the real attained local terminal. -/
theorem texActualDetectorFitPrefixStepWithWallZeroMaterial {p hRaw b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high : Fin ((2*TexOriginalDirectDonorA p hRaw))→Bool)
    (lowFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→low x=low y)
    (highFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→high x=high y)
    (Aj W : Int) (m : Nat) (used head : Fin k→Nat)
    (mp : 0<m) (j : Fin k) (usedCap : used j≤m) (headCap : head j≤6*m)
    (base x : Configuration 90 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (chart : TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base j.val x)
    (priorZero:∀ l:Fin k,l.val<j.val → texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat (6*m))) l.castSucc=false)
    (ruler : ∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (saved : ∀ i<m,(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).2=decide (i<used j))
    (wall : ∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (wallChart : ∀ i≤6*m,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat i))=decide (i=0))
    (mark : ∀ i≤6*m,(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat i))) j).2=decide (i=head j))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (Aj+Int.ofNat i) ∧ writesA (Aj+Int.ofNat i))
    (leaseB : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→ ownsB z)
    (grant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let bank:=texOriginalActualFitStickyLane (texActualDetectorFitLaneTable hp hd hh hr hg D E j low high)
    let paid:=texOriginalActualFitLanePaid m (used j)
    let R:=run bank x
    let y:=R paid
    let failed:=texOriginalActualFitPrefixFailed m used head (j.val+1)
    y.state=(if failed then texOriginalActualFitFailed else texOriginalActualFitPassed) ∧
    (∀ t<paid,(R t).state≠texOriginalActualFitFailed∧(R t).state≠texOriginalActualFitPassed) ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ paid≤40*m ∧
    TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base (j.val+1)
      (phaseSpliceView (texOriginalActualFitStickyLaunch (decide (y.state=texOriginalActualFitFailed))) y) ∧
    (∀ l:Fin k,l.val<j.val+1 → texEpochLaneGuideRead D hg (y.tapeB (W+Int.ofNat (6*m))) l.castSucc=false) := by
  intro bank paid R y failed
  let c:=phaseSpliceView (0:Fin 2) x
  have atA : c.headA=Aj := chart.a
  have atB : c.headB=W+Int.ofNat (6*m) := chart.b
  have ruler' : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m) := by
    intro i hi
    dsimp only
    rw [atA]
    exact ⟨(lowFactors _ _ (chart.keepA _)).trans (ruler i hi).1,
      (highFactors _ _ (chart.keepA _)).trans (ruler i hi).2⟩
  obtain ⟨early,mode,ha,hb,datum,protect,otherA,otherB,leftB,rawB,off,visits,cap,wallZero⟩:=
    texActualDetectorFitLaneMeasuredWithWallZeroMaterial hp hd hh hr hg D E j low high lowFactors highFactors c rfl W m (used j) (head j)
      mp usedCap headCap atB ruler'
      (fun i hi=>(chart.leftB _).trans (savedLeft i hi))
      (fun i hi => by
        change (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
          (x.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).2=decide (i<used j)
        rw [chart.rawB]
        exact saved i hi)
      (fun z lo hi=>(chart.wallB z).trans (wall z lo hi))
      (fun i hi=>(chart.wallB _).trans (wallChart i hi))
      (fun i hi=>(chart.leftB _).trans (left i hi))
      (fun i hi => by
        change (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
          (x.tapeB (W+Int.ofNat i))) j).2=decide (i=head j)
        rw [chart.rawB]
        exact mark i hi)
      ownsA ownsB writesA writesB (fun i hi=>by rw [atA]; exact leaseA i hi) leaseB grant
  let raw:=texActualDetectorFitLaneTable hp hd hh hr hg D E j low high
  let seed:=phaseSpliceOldCfg 34 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 c)))
  let old:=run raw seed
  let ok:=decide (2*m+used j≤head j∧head j≤4*m+used j)
  let previous:=texOriginalActualFitPrefixFailed m used head j.val
  have rawEarly : ∀ t<paid,(old t).state.val<42 := by
    intro t ht
    obtain ⟨f,p⟩:=early t ht
    have bound:=(old t).state.isLt
    by_contra bad
    have e : (old t).state.val=42∨(old t).state.val=43 := by omega
    rcases e with e|e
    · apply f; exact Fin.ext e
    · apply p; exact Fin.ext e
  have actualMode : (old paid).state=phaseSpliceNewMode 10
      (phaseSpliceNewMode 26 (if 2*m+used j≤head j∧head j≤4*m+used j then 7 else 6:Fin 8)) := mode
  have hit : (old paid).state=if ok then (43:Fin 44) else 42 := by
    by_cases test:2*m+used j≤head j∧head j≤4*m+used j
    · rw [show ok=true from decide_eq_true_eq.mpr test]
      rw [ite_eq_left test] at actualMode
      exact actualMode
    · rw [show ok=false from decide_eq_false_iff_not.mpr test]
      rw [ite_eq_right test] at actualMode
      exact actualMode
  let embed (z : Configuration 44 (2*TexOriginalDirectDonorA p hRaw) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b)) :
      Configuration 90 (2*TexOriginalDirectDonorA p hRaw) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b) :=
    ⟨texOriginalActualFitStickyMode previous z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩
  obtain ⟨replay,first,terminal,launch⟩:=texOriginalActualFitStickyLaneReplay raw previous seed rfl paid rawEarly ok hit
  have start : embed seed=x := by
    cases x
    simp only [embed,seed,c,phaseSpliceOldCfg,phaseSpliceOldMode,phaseSpliceView]
    exact congrArg (fun q=>Configuration.mk q _ _ _ _) (launch.trans chart.mode.symm)
  change ∀ t≤paid,run bank (embed seed) t=embed (old t) at replay
  change ∀ t<paid,(run bank (embed seed) t).state≠texOriginalActualFitFailed ∧
    (run bank (embed seed) t).state≠texOriginalActualFitPassed at first
  change (run bank (embed seed) paid).state=(if previous || !ok then
    texOriginalActualFitFailed else texOriginalActualFitPassed) at terminal
  rw [start] at replay first terminal
  change ∀ t≤paid,R t=embed (old t) at replay
  change ∀ t<paid,(R t).state≠texOriginalActualFitFailed ∧ (R t).state≠texOriginalActualFitPassed at first
  change y.state=(if previous || !ok then texOriginalActualFitFailed else texOriginalActualFitPassed) at terminal
  have result : y=embed (old paid) := replay paid le_rfl
  have sticky : failed=(previous || !ok) := texOriginalActualFitPrefixFailedStep m used head j
  have final : y.state=(if failed then texOriginalActualFitFailed else texOriginalActualFitPassed) := by
    rw [sticky]; exact terminal
  have next : decide (y.state=texOriginalActualFitFailed)=failed := by
    rw [final]; cases failed <;> decide
  have hiNe : (Fin.last k : Fin (k+1))≠j.castSucc := by
    intro eq; have v:=congrArg Fin.val eq; have h:=j.isLt; change k=j.val at v; omega
  refine ⟨final,first,?_,cap,?_,?_⟩
  · intro t ht; rw [replay t ht]; exact visits t ht
  · constructor
    · exact congrArg texOriginalActualFitStickyLaunch next
    · rw [result]; exact ha.trans chart.a
    · rw [result]; exact hb
    · intro z; rw [result]; exact (protect z).trans (chart.keepA z)
    · intro z; rw [result]; exact (rawB z).trans (chart.rawB z)
    · intro z; rw [result]; exact (leftB z).trans (chart.leftB z)
    · intro z; rw [result]; exact (otherB z _ hiNe).trans (chart.wallB z)
    · intro z away; rw [result]; exact (off z away).trans (chart.outsideB z away)
    · intro l lt i hi
      rw [result]
      by_cases same:l=j
      · subst l
        have d:=datum i hi
        rw [atA] at d
        exact d.trans (congrArg (fun w=>texActualDetectorRawBLaneWord hp hd hh hr E w j) (chart.rawB _))
      · exact (otherA l same _).trans (chart.restored l (by have neq:l.val≠j.val:=fun h=>same (Fin.ext h); omega) i hi)

  · intro l hl
    rw [result]
    by_cases same:l=j
    · subst l
      exact wallZero
    · have different:l.castSucc≠j.castSucc:=by intro eq; exact same (Fin.ext (congrArg (fun z:Fin (k+1)=>z.val) eq))
      exact (otherB _ _ different).trans (priorZero l (by
        have ne:l.val≠j.val:=fun h=>same (Fin.ext h)
        omega))

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual fixed all-lane test has a single cumulative paid run.
Every lane is scanned from the genuinely reached previous output;
saved prefixes, the physical window and every other raw field
are retained as specified, with no intervening shift. -/
theorem texActualDetectorAllFitMeasuredWithWallZeroMaterial {p hRaw b k g r : Nat} (hk : 0<k)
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
      (phaseSpliceView (texOriginalActualFitStickyLaunch failed) y) ∧
    (∀ l:Fin k,texEpochLaneGuideRead D hg (y.tapeB (W+Int.ofNat (6*m))) l.castSucc=false) := by
  intro T cost paid R y failed
  let banks:=fun j : Fin k=>texOriginalActualFitStickyLane (texActualDetectorFitLaneTable hp hd hh hr hg D E j low high)
  let start:=texOriginalActualFitStickyStart banks cost base
  have causal : ∀ n≤k,TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base n (start n) ∧
      (∀ l:Fin k,l.val<n → texEpochLaneGuideRead D hg ((start n).tapeB (W+Int.ofNat (6*m))) l.castSucc=false) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨texActualDetectorFitPrefixInitial hp hd hh hr hg D E Aj W m used head base entry atA atB,?_⟩
      intro l bad
      omega
    | succ n ih =>
      intro nl
      have h:n<k := by omega
      let j : Fin k:=⟨n,h⟩
      have old:=ih (by omega)
      obtain ⟨_,_,_,_,next,nextZero⟩:=texActualDetectorFitPrefixStepWithWallZeroMaterial hp hd hh hr hg D E low high lowFactors highFactors
        Aj W m used head mp j (usedCap j) (headCap j) base (start n) old.1 old.2 ruler savedLeft (saved j)
        wall wallChart left (mark j) ownsA ownsB writesA writesB leaseA leaseB grant
      change TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base (n+1)
        (texOriginalActualFitStickyStart banks cost base (n+1)) ∧
        (∀ l:Fin k,l.val<n+1 → texEpochLaneGuideRead D hg ((texOriginalActualFitStickyStart banks cost base (n+1)).tapeB (W+Int.ofNat (6*m))) l.castSucc=false)
      rw [texOriginalActualFitStickyStart,dite_eq_left h]
      exact ⟨next,nextZero⟩
  have each := fun j : Fin k=>texActualDetectorFitPrefixStepWithWallZeroMaterial hp hd hh hr hg D E low high lowFactors highFactors
        Aj W m used head mp j (usedCap j) (headCap j) base (start j.val) (causal j.val j.isLt.le).1 (causal j.val j.isLt.le).2
        ruler savedLeft (saved j) wall wallChart left (mark j) ownsA ownsB writesA writesB leaseA leaseB grant
  have measured : ∀ j : Fin k,
      let x:=start j.val
      let Q:=run (banks j) x
      ((Q (cost j)).state=texOriginalActualFitFailed∨(Q (cost j)).state=texOriginalActualFitPassed) ∧
      (∀ t<cost j,(Q t).state≠texOriginalActualFitFailed∧(Q t).state≠texOriginalActualFitPassed) ∧
      (∀ t≤cost j,ownsA (Q t).headA∧ownsB (Q t).headB) := by
    intro j x Q
    obtain ⟨last,early,visits,_,_,_⟩:=each j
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
  obtain ⟨lastMode,_,_,_,lastChart,lastZero⟩:=each last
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
  refine ⟨?_,?_,?_,bound k le_rfl,?_,?_,?_⟩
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

  · intro l
    rw [exactPose]
    have live:l.val<k-1+1:=by rw [n]; exact l.isLt
    exact lastZero l live

end TwoTapes.Physical.Preparation
