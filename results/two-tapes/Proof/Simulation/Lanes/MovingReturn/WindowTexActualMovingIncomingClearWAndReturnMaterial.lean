module
public import WindowTexActualEpochClearSelectedGuideSpan
public import WindowTexOriginalMeasuredWriteBankAppend
public import WindowTexCyclicMeasuredParkedBSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal real B-right return to the independently observed
nonlogical W-high. Every row echoes the scanned A and B words;
the true mark stops without an extra exterior probe. This is
the explicit current table matching the original row relation,
not an alias of unavailable historical control. -/
def texActualMovingWHighRightRows {a b : Nat} (mark : Fin b→Bool) : Table 2 a b :=
  fun q x y=>if q=0 then ⟨if mark y then 1 else 0,x,y,.stay,if mark y then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Before each actual selected incoming lane, clear its previous
radius/fit guide throughout W, inclusive. Return to the true
nonlogical W-high without ever entering the saved or sign band.
This is not a logical mark clear; all virtual glyphs/marks,
other lane guides, recordLeft and all A words survive. -/
theorem texActualMovingIncomingClearsOldRadius {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m : Nat) (atHigh : c.headB=W+Int.ofNat (6*m))
    (left : ∀ i≤6*m,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat i))=decide (i=0))
    (high : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→ ownsB z ∧ writesB z) :
    let clear := texEpochClearSelectedStationaryGuideTable (a:=a) (b:=b) D hg lane
    let wHigh := fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let seek := texActualMovingWHighRightRows (a:=a) wHigh
    let T := phaseSpliceTable clear seek (1:Fin 2) (0:Fin 2)
    let seed := phaseSpliceOldCfg 2 c
    let R := run T seed
    let paid := (6*m+1)+(6*m+1)
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 2 (1:Fin 2)) ∧
    y.state=phaseSpliceNewMode 2 (1:Fin 2) ∧
    y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    (∀ i≤6*m,texEpochLaneGuideRead D hg (y.tapeB (W+Int.ofNat i)) lane.castSucc=false) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,z<W ∨ W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro clear wHigh seek T seed R paid y
  let zone := fun z : Int=>W≤z ∧ z≤W+Int.ofNat (6*m)
  have addr (i : Nat) (hi : i≤6*m) : c.headB-Int.ofNat i=W+Int.ofNat (6*m-i) := by
    rw [atHigh]
    change W+((6*m:Nat):Int)-(i:Int)=W+((6*m-i:Nat):Int)
    omega
  have mark (i : Nat) (hi : i≤6*m) : texEpochRecordLeftRead hg (c.tapeB (c.headB-Int.ofNat i))=decide (i=6*m) := by
    rw [addr i hi,left _ (Nat.sub_le _ _)]
    exact decide_eq_decide.mpr (by omega)
  have own (i : Nat) (hi : i≤6*m) : ownsB (c.headB-Int.ofNat i) ∧ zone (c.headB-Int.ofNat i) := by
    have lo : W≤c.headB-Int.ofNat i := by
      rw [atHigh]
      change W≤W+((6*m:Nat):Int)-(i:Int)
      omega
    have upper : c.headB-Int.ofNat i≤W+Int.ofNat (6*m) := by
      rw [atHigh]
      change W+((6*m:Nat):Int)-(i:Int)≤W+((6*m:Nat):Int)
      omega
    exact ⟨(lease _ lo upper).1,lo,upper⟩
  obtain ⟨early,mode,clearA,clearB,held,fields,zero,off⟩ := texEpochActuallyClearsSelectedGuideSpan D hg lane c (6*m) entry
    mark ownsA ownsB zone park own
  let d := 6*m+1
  let x := run clear c d
  have atLow : x.headB=W := by
    change (run clear c d).headB=W
    rw [clearB,atHigh]
    omega
  have xA : x.tapeA=c.tapeA := (held d le_rfl).1
  have first : TexOriginalMeasuredWriteBank clear c d x ownsA ownsB := by
    refine ⟨?_,rfl,?_⟩
    · rw [show x.state=1 from mode]; intro t ht; rw [early t ht]; decide
    · intro t ht; exact (held t ht).2
  let z := phaseSpliceView (0:Fin 2) x
  have other : (Fin.last k : Fin (k+1))≠lane.castSucc := by
    intro eq; have v:=congrArg Fin.val eq; have lim:=lane.isLt; change k=lane.val at v; omega
  have marks (i : Nat) (hi : i<d) : wHigh (z.tapeB (signedRulerAddress z.headB .right i))=decide (i+1=d) := by
    have ib : i≤6*m := by dsimp [d] at hi; omega
    have coord : signedRulerAddress z.headB .right i=W+Int.ofNat i := by
      change signedRulerAddress x.headB .right i=_
      rw [atLow]; simp [signedRulerAddress,Motion.delta]
    rw [coord]
    change texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat i)) (Fin.last k)=_
    rw [(fields d le_rfl _).2.2 _ other,high i ib]
    exact decide_eq_decide.mpr (by dsimp [d]; omega)
  have row (aa : Fin a) (bb : Fin (TexEpochRecordGuideSize r*b)) : seek 0 aa bb=
      ⟨if wHigh bb then 1 else 0,aa,bb,.stay,if wHigh bb then .stay else .right⟩ := rfl
  have visitsB (i : Nat) (hi : i<d) : ownsB (signedRulerAddress z.headB .right i) := by
    change ownsB (signedRulerAddress x.headB .right i)
    rw [atLow]; simp only [signedRulerAddress,Motion.delta,Int.one_mul]
    change ownsB (W+(i:Int))
    apply (lease _ _ _).1
    · omega
    · change W+(i:Int)≤W+((6*m:Nat):Int)
      dsimp [d] at hi; omega
  obtain ⟨early2,mode2,b2,readHeld⟩ := texMeasuredParkedBSeek seek (0:Fin 2) (1:Fin 2) wHigh .right row
    z d (Nat.succ_pos _) rfl marks ownsA ownsB (by change ownsA x.headA; rw [clearA]; exact park) visitsB
  let finish := run seek z d
  have second : TexOriginalMeasuredWriteBank seek z d finish ownsA ownsB := by
    refine ⟨?_,rfl,?_⟩
    · rw [show finish.state=1 from mode2]; intro t ht; rw [early2 t ht]; decide
    · intro t ht; exact ⟨(readHeld t ht).2.2.2.1,(readHeld t ht).2.2.2.2⟩
  have joined := texOriginalMeasuredWriteBankAppend clear seek c x (0:Fin 2) finish d d (Nat.succ_pos _) ownsA ownsB first second
  rw [show x.state=1 from mode] at joined
  have endExact : y=phaseSpliceNewCfg 2 finish := joined.atStop
  have finalB : finish.tapeB=x.tapeB := (readHeld d le_rfl).2.2.1
  have finalA : finish.tapeA=c.tapeA := (readHeld d le_rfl).2.1.trans xA
  have endState : (phaseSpliceNewCfg 2 finish).state=phaseSpliceNewMode 2 (1:Fin 2) :=
    congrArg (phaseSpliceNewMode 2) mode2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,joined.visits⟩
  · intro t ht
    have h:=joined.first t ht
    rw [endState] at h
    exact h
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 2) mode2
  · rw [endExact]; exact (readHeld d le_rfl).1.trans clearA
  · rw [endExact]
    change finish.headB=c.headB
    rw [b2,show z.headB=x.headB from rfl,atLow,atHigh]
    simp [signedRulerAddress,Motion.delta,d]
  · rw [endExact]; exact finalA
  · intro i hi; rw [endExact]
    change texEpochLaneGuideRead D hg (finish.tapeB (W+Int.ofNat i)) lane.castSucc=false
    rw [finalB,←show c.headB-Int.ofNat (6*m-i)=W+Int.ofNat i by rw [addr _ (Nat.sub_le _ _),Nat.sub_sub_self hi]]
    exact zero _ (Nat.sub_le _ _)
  · intro z0; rw [endExact]
    change stationarySlotOld (texEpochRecordGuidePos hg) (finish.tapeB z0)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z0) ∧
      texEpochRecordLeftRead hg (finish.tapeB z0)=texEpochRecordLeftRead hg (c.tapeB z0) ∧
      ∀ j : Fin (k+1),j≠lane.castSucc→texEpochLaneGuideRead D hg (finish.tapeB z0) j=texEpochLaneGuideRead D hg (c.tapeB z0) j
    rw [finalB]; exact fields d le_rfl z0
  · intro z0 away
    rw [endExact]
    change finish.tapeB z0=c.tapeB z0
    rw [finalB]
    exact off d le_rfl z0 (by intro h; exact away.elim (fun l=>not_lt_of_ge h.1 l) (fun r=>not_lt_of_ge h.2 r))

end TwoTapes.Physical.Preparation
