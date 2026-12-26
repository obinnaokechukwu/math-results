module
public import WindowTexActualEpochInitialWindowGuidePass
public import WindowTexActualFixedExpandedLocalPlacement
public import WindowUnaryShortARulerRewind
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- An actual guide-authoring forward stroke followed by the same
signed parked-B A rewind as the original placement. The first
stroke uses the exact already fixed guide overlay. -/
def texEpochInitialWindowGuidePair {a b k r : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r) (phase : Fin 4)
    (loA hiA : Fin a→Bool) (lastPass : Bool) :
    Table 4 a (TexEpochRecordGuideSize r*b) :=
  let paint := rulerSwapTable
    (texSlotNavPaintPassTable (texEpochInitialWindowGuidePut D hr phase) loA hiA .right true lastPass)
  phaseSpliceTable paint (signedRulerDriveTable loA .left .stay false)
    (1:Fin 2) (0:Fin 2)

/-- Actual first paid forward/rewind pair at the reached local
left. Original raw B held at every address, guide bytes changed
only in this measured interval; A is entirely echoed. -/
theorem texEpochInitialWindowGuidePairMeasured {a b k r : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r) (phase : Fin 4)
    (loA hiA : Fin a→Bool) (lastPass : Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (m : Nat) (pos : 0<m)
    (entry : c.state=0)
    (chart : ∀ i<m,let x:=c.tapeA (c.headA+Int.ofNat i)
      loA x=decide (i=0) ∧ hiA x=decide (i+1=m))
    (ownsA ownsB writeB : Int→Prop)
    (readA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (readB : ∀ i≤(if lastPass then m-1 else m),ownsB (c.headB+Int.ofNat i))
    (writeGrant : ∀ i<m,writeB (c.headB+Int.ofNat i)) :
    let paint := rulerSwapTable
      (texSlotNavPaintPassTable (texEpochInitialWindowGuidePut D hr phase) loA hiA .right true lastPass)
    let mid := run paint c m
    let T := texEpochInitialWindowGuidePair (b:=b) D hr phase loA hiA lastPass
    let R := run T (phaseSpliceOldCfg 2 c)
    let y := R (m+m)
    (∀ t<m+m,(R t).state≠(3:Fin 4)) ∧
    y=⟨3,c.tapeA,mid.tapeB,c.headA,
      c.headB+Int.ofNat (if lastPass then m-1 else m)⟩ ∧
    (∀ t≤m+m,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<m,let z:=c.headB+Int.ofNat i
      texEpochRecordLeftRead hr (y.tapeB z)=(decide (phase=0) && decide (i=0)) ∧
      (∀ j,texEpochLaneGuideRead D hr (y.tapeB z) j=
        (if j.val<k then decide (phase=1) && decide (i=0) else
          decide (phase=2) && decide (i=0)))) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hr) (y.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hr) (c.tapeB z)) ∧
    (∀ z,(∀ i<m,z≠c.headB+Int.ofNat i) → y.tapeB z=c.tapeB z) := by
  intro paint mid T R y
  obtain ⟨early,hit,atA,atB,tapeA,visits,ink,raw,outside⟩ :=
    texEpochInitialWindowGuidePass D hr phase loA hiA true lastPass
      c m pos entry chart ownsA ownsB writeB readA readB writeGrant
  let rewind := signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) loA .left .stay false
  let seed := phaseSpliceView (0:Fin 2) mid
  have low (i : Nat) (hi : i<m) :
      loA (seed.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    change loA (mid.tapeA (c.headA+Int.ofNat i))=_
    rw [tapeA]
    exact (chart i hi).1
  have parked : ownsB seed.headB := (visits m (Nat.le_refl _)).2
  have finish := shortARulerRewind loA seed c.headA m pos rfl atA low ownsA ownsB readA parked
  have finishStop : run rewind seed m=⟨1,seed.tapeA,seed.tapeB,c.headA,seed.headB⟩ := finish.2.1
  have first : ∀ t<m,(run paint c t).state≠(1:Fin 2) := by
    intro t ht bad
    rw [early t ht] at bad
    exact (by decide : (0:Fin 2)≠1) bad
  have joined := runPhaseSpliceAtFirst paint rewind (1:Fin 2) (0:Fin 2) c m hit first
  have pre (t : Nat) (ht : t≤m) : R t=phaseSpliceOldCfg 2 (run paint c t) := joined.1 t ht
  have post (i : Nat) (hi : 0<i) : R (m+i)=phaseSpliceNewCfg 2 (run rewind seed i) := by
    have eq := joined.2 (i-1)
    rw [show i-1+1=i by omega] at eq
    exact eq
  have final : y=⟨3,c.tapeA,mid.tapeB,c.headA,c.headB+Int.ofNat (if lastPass then m-1 else m)⟩ := by
    rw [show y=phaseSpliceNewCfg 2 (run rewind seed m) from post m pos,finishStop]
    change (⟨3,mid.tapeA,mid.tapeB,c.headA,mid.headB⟩ : Configuration 4 _ _)=_
    rw [tapeA,atB]
  refine ⟨?_,final,?_,?_,?_,?_⟩
  · intro t ht bad
    by_cases before : t≤m
    · rw [pre t before] at bad
      have v := congrArg Fin.val bad
      have cap := (run paint c t).state.isLt
      change (run paint c t).state.val=3 at v
      omega
    · let i := t-m
      have eq : m+i=t := by dsimp [i]; omega
      rw [←eq,post i (by dsimp [i]; omega)] at bad
      have v := congrArg Fin.val bad
      change 2+(run rewind seed i).state.val=2+1 at v
      exact finish.1 i (by dsimp [i]; omega) (Fin.ext (Nat.add_left_cancel v))
  · intro t ht
    by_cases before : t≤m
    · rw [pre t before]
      exact visits t before
    · let i := t-m
      have eq : m+i=t := by dsimp [i]; omega
      rw [←eq,post i (by dsimp [i]; omega)]
      exact finish.2.2 i (by dsimp [i]; omega)
  · intro i hi
    rw [final]
    simpa only [Bool.true_and] using (ink i hi).2
  · rw [final]
    exact raw
  · rw [final]
    exact outside

end TwoTapes.Physical.Preparation
