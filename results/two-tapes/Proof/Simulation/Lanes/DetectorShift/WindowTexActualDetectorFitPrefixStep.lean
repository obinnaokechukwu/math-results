module
public import WindowTexActualDetectorFitPrefixChart
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual next lane consumes the physically unchanged saved band,
short ruler and signed window. It cannot shift any window. The next
sticky launch is selected by the real attained local terminal. -/
theorem texActualDetectorFitPrefixStep {p hRaw b k g r : Nat}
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
      (phaseSpliceView (texOriginalActualFitStickyLaunch (decide (y.state=texOriginalActualFitFailed))) y) := by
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
  obtain ⟨early,mode,ha,hb,datum,protect,otherA,otherB,leftB,rawB,off,visits,cap⟩:=
    texActualDetectorFitLaneMeasured hp hd hh hr hg D E j low high lowFactors highFactors c rfl W m (used j) (head j)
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
  refine ⟨final,first,?_,cap,?_⟩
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

end TwoTapes.Physical.Preparation
