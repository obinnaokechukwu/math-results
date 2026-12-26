module
public import WindowTexActualR6EnlargedCleanGuidedFullStartupProjectionMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualStartupMirrorCleanStampRunMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The new independent W flags never change the temporary
mirror conjunction recurrence. A selected forward placement
producer necessarily lies in the actual earlier raw range,
where the ordinary clean-stamp writer already sets the
conjunction to false. All other exact rows are unchanged. -/
theorem texActualR6EnlargedCleanGuidedMirrorRowMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (i : Fin q) (x : Fin (2*a)) (y : Fin (TexEpochRecordGuideSize g*b)) :
    let rawA:=texActualSelectedOuterAOldTable raw
    let base:=texActualSelectedMirrorDepositBase blocks
    let pre:=@texActualSelectedMirrorPreClearModeMaterial blocks q
    let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) rawA
    let row:=G i x y
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    texEpochMirrorHighMarker D hg (T i x y).writeB =
      if texActualSelectedMirrorDepositOutput base i row.state then decide (row.state.val=base+1)
      else if pre row.state then false else texEpochMirrorHighMarker D hg y := by
  intro rawA base pre G row T
  let clean:=texActualStartupMirrorCleanStampTableMaterial D hg rawA base pre
  let old:=clean i x y
  have stateEq : old.state=row.state := rfl
  have eq := texActualStartupMirrorCleanStampRowMaterial D hg rawA base pre i x y
  change texEpochMirrorHighMarker D hg old.writeB=_
    at eq
  unfold T texActualR6EnlargedCleanGuidedFullStartupMaterial texActualEnlargedPlacementLocalGuideTableMaterial
  change texEpochMirrorHighMarker D hg
    ((match texActualEnlargedPlacementProducedBlockMaterial 146 blocks old.state with
      | none=>old
      | some j=>⟨old.state,old.writeA,texActualEnlargedLocalGuidePutMaterial D hg old.writeB
          (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x),old.moveA,old.moveB⟩).writeB)=_
  cases selected : texActualEnlargedPlacementProducedBlockMaterial 146 blocks old.state with
  | none => exact eq
  | some j =>
    have chosen := texActualEnlargedPlacementProducedBlockExactMaterial 146 blocks j old.state selected
    rw [stateEq] at chosen
    have below : row.state.val<base := by
      unfold base texActualSelectedMirrorDepositBase
      rcases chosen.2 with h|h <;> omega
    have preTrue : pre row.state=true := texActualSelectedMirrorPreClearModeOnPreMaterial blocks row.state (Or.inl below)
    have noEvent : texActualSelectedMirrorDepositOutput base i row.state=false := by
      unfold texActualSelectedMirrorDepositOutput
      exact decide_eq_false (by omega)
    rw [noEvent,ite_eq_right (by decide : (false:Bool)≠true),preTrue,ite_eq_left rfl]
    have fields:=texActualEnlargedLocalGuidePutFieldsMaterial D hg old.writeB
      (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x)
    refine fields.2.2.2.trans ?_
    by_cases zero : j=0
    · simp [zero]
    · simp [zero]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- The new selected startup has exactly the same marker
conjunction as the physical-block clean-stamp run, at every
paid cell and time. The W guides themselves are different.
Both physical runs project to the same literal raw execution;
the row recurrence depends solely on actual mode/head and
the earlier conjunction. -/
theorem texActualR6EnlargedCleanGuidedMirrorRunMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (seed : Configuration q (2*a) (TexEpochRecordGuideSize g*b)) :
    let rawA:=texActualSelectedOuterAOldTable raw
    let base:=texActualSelectedMirrorDepositBase blocks
    let pre:=@texActualSelectedMirrorPreClearModeMaterial blocks q
    let clean:=texActualStartupMirrorCleanStampTableMaterial D hg rawA base pre
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    ∀ t z,texEpochMirrorHighMarker D hg ((run T seed t).tapeB z)=
      texEpochMirrorHighMarker D hg ((run clean seed t).tapeB z) := by
  intro rawA base pre clean T t
  let R:=run T seed
  let C:=run clean seed
  let O:=run rawA (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) seed)
  have projection (i : Nat) : texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (R i)=O i := by
    have H:=(texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed i).1
    exact H.trans (texOriginalFixedGuidePlaneOldRun (texEpochRecordGuidePos hg) rawA seed i).1
  induction t with
  | zero => intro z; rfl
  | succ t ih =>
    intro z
    let x:=R t
    let aWord:=x.tapeA x.headA
    let bWord:=x.tapeB x.headB
    let rawRow:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) rawA x.state aWord bWord
    have before : x.state=(O t).state := congrArg Configuration.state (projection t)
    have head : x.headB=(O t).headB := congrArg Configuration.headB (projection t)
    have after : rawRow.state=(O (t+1)).state := by
      have h:=congrArg Configuration.state (projection (t+1))
      change (T x.state aWord bWord).state=(O (t+1)).state at h
      have rows:=texActualEnlargedPlacementLocalGuideRowsProjectMaterial D hg 146 blocks shortLow rawA clean
        (texActualStartupMirrorCleanStampProjectsMaterial D hg rawA base pre) x.state aWord bWord
      have stateEq : rawRow.state=(T x.state aWord bWord).state := congrArg (fun r=>r.state) rows
      exact stateEq.trans h
    have marker : texEpochMirrorHighMarker D hg (T x.state aWord bWord).writeB =
        if texActualSelectedMirrorDepositOutput base x.state rawRow.state then
          decide (rawRow.state.val=base+1)
        else if pre rawRow.state then false else texEpochMirrorHighMarker D hg bWord :=
      texActualR6EnlargedCleanGuidedMirrorRowMaterial D hg blocks raw shortLow x.state aWord bWord
    rw [before,after] at marker
    have cleanStep:=texActualStartupMirrorCleanStampCellStepMaterial D hg rawA base pre seed t z
    change texEpochMirrorHighMarker D hg ((C (t+1)).tapeB z)=
      if z=(O t).headB then
        if texActualSelectedMirrorDepositOutput base (O t).state (O (t+1)).state then decide ((O (t+1)).state.val=base+1)
        else if pre (O (t+1)).state then false else texEpochMirrorHighMarker D hg ((C t).tapeB z)
      else texEpochMirrorHighMarker D hg ((C t).tapeB z) at cleanStep
    change texEpochMirrorHighMarker D hg (overwrite x.tapeB x.headB (T x.state aWord bWord).writeB z)=_
    rw [show texEpochMirrorHighMarker D hg ((run clean seed (t+1)).tapeB z)=_ from cleanStep]
    by_cases hit : z=x.headB
    · rw [overwrite,ite_eq_left hit,←head,ite_eq_left hit,before,marker]
      have prev : texEpochMirrorHighMarker D hg bWord=texEpochMirrorHighMarker D hg ((C t).tapeB z) := by
        rw [hit]
        exact ih x.headB
      rw [prev]
    · rw [overwrite,ite_eq_right hit,←head,ite_eq_right hit]
      exact ih z

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- The actual fixed literal clean-stamped full startup uses the
old *measured* selected outer run, not a second arbitrarily
chosen mode sequence. The exact width/rewind/append ranges
determine the two marker writers once at table construction.
The actual producing-mode chronology must come from the genuine
measured physical selected startup. No initial marker freshness
or additional clearing clock is required. -/
theorem texActualR6EnlargedCleanGuidedMirrorCorridorMaterial {n a b k g : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin g) (hg : 0<g) (blocks : Nat) (raw : Table n a b) (shortLow : Fin (2*a)→Bool)
    (seed : Configuration n (2*a) (TexEpochRecordGuideSize g*b))
    (cut m total : Nat) (Bp B0 Bc : Int) (positive : 0<m)
    (fits : cut+m≤total) (layout : B0+Int.ofNat (m-1)=Bc-2) :
    let base:=texActualSelectedMirrorDepositBase blocks
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let cleaned:=run (texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow) seed
    (old 0).headB≤Bp → (old cut).headB=B0 →
    (∀ t≤cut,(old t).state.val<base ∨
      (base+4≤(old t).state.val ∧ (old t).state.val<base+13)) →
    (∀ i<m,(old (cut+i)).headB=B0+Int.ofNat i) →
    (∀ i<m,(old (cut+i+1)).state.val=if i+1=m then base+1 else base) →
    (∀ t,cut+m<t → t≤total →
      (base+2≤(old t).state.val ∧ (old t).state.val<base+4) ∨ base+13≤(old t).state.val) →
    ∀ z,Bp≤z → z≤Bc-2 → texEpochMirrorHighMarker D hg ((cleaned total).tapeB z)=decide (z=Bc-2) := by
  intro base old cleaned start atCut before scan produced after
  let gr:=texEpochRecordGuidePos hg
  let liftA:=texActualSelectedOuterAOldTable raw
  let rawSeed:=texOriginalFixedGuidePlaneOldProject gr seed
  let R:=run liftA rawSeed
  let pre:=@texActualSelectedMirrorPreClearModeMaterial blocks n
  let event:=fun t=>texActualSelectedMirrorDepositOutput base (R t).state (R (t+1)).state
  have same (t : Nat) : texOriginalFixedGuidePlaneOldProject gr (old t)=R t := by
    change texOriginalFixedGuidePlaneOldProject gr
      (run (texOriginalFixedGuidePlaneOldTable gr liftA) seed t)=R t
    exact (texOriginalFixedGuidePlaneOldRun gr liftA seed t).1
  have mode (t : Nat) : (old t).state=(R t).state :=
    congrArg (fun c : Configuration n (2*a) b=>c.state) (same t)
  have head (t : Nat) : (old t).headB=(R t).headB :=
    congrArg (fun c : Configuration n (2*a) b=>c.headB) (same t)
  have startRaw : (R 0).headB≤Bp := by rw [←head]; exact start
  have cutRaw : (R cut).headB=B0 := by rw [←head]; exact atCut
  have preRaw (t : Nat) (ht:t≤cut) : (R t).state.val<base ∨
      (base+4≤(R t).state.val ∧ (R t).state.val<base+13) := by
    rw [←mode]
    exact before t ht
  have producedRaw (i : Nat) (hi:i<m) :
      (R (cut+i+1)).state.val=if i+1=m then base+1 else base := by
    rw [←mode]
    exact produced i hi
  have preRows (t : Nat) (ht:t<cut) : event t=false ∧ pre (R (t+1)).state=true := by
    have h:=preRaw (t+1) (by omega)
    have neither : (R (t+1)).state.val≠base ∧ (R (t+1)).state.val≠base+1 := by
      rcases h with low|high <;> omega
    refine ⟨?_,texActualSelectedMirrorPreClearModeOnPreMaterial blocks (R (t+1)).state h⟩
    unfold event texActualSelectedMirrorDepositOutput
    simp [neither.1,neither.2]
  have prev (i : Nat) (hi:i<m) : (R (cut+i)).state.val≠base+1 := by
    cases i with
    | zero =>
      rw [Nat.add_zero]
      have h:=preRaw cut le_rfl
      rcases h with low|high <;> omega
    | succ i =>
      have cap : i<m := by omega
      have ne : i+1≠m := by omega
      have h:=producedRaw i cap
      rw [ite_eq_right ne] at h
      change (R (cut+i+1)).state.val≠base+1
      rw [h]
      omega
  have during (i : Nat) (hi:i<m) : (R (cut+i)).headB=B0+Int.ofNat i ∧
      event (cut+i)=true ∧
      decide ((R (cut+i+1)).state.val=base+1)=decide (i+1=m) := by
    have h:=producedRaw i hi
    refine ⟨(head (cut+i)).symm.trans (scan i hi),?_,?_⟩
    · unfold event texActualSelectedMirrorDepositOutput
      rw [h]
      by_cases last : i+1=m
      · simp [last,prev i hi]
      · simp [last]
    · rw [h]
      by_cases last : i+1=m
      · simp [last]
      · simp [last]
  have postRows (t : Nat) (lo:cut+m≤t) (hi:t<total) :
      event t=false ∧ pre (R (t+1)).state=false := by
    have h : (base+2≤(R (t+1)).state.val ∧ (R (t+1)).state.val<base+4) ∨
        base+13≤(R (t+1)).state.val := by
      rw [←mode]
      exact after (t+1) (by omega) (by omega)
    have neither : (R (t+1)).state.val≠base ∧ (R (t+1)).state.val≠base+1 := by
      rcases h with rewind|append <;> omega
    refine ⟨?_,texActualSelectedMirrorPreClearModeOffPostMaterial blocks (R (t+1)).state h⟩
    unfold event texActualSelectedMirrorDepositOutput
    simp [neither.1,neither.2]
  intro z lower upper
  have newEq:=texActualR6EnlargedCleanGuidedMirrorRunMaterial D hg blocks raw shortLow seed total z
  have chart:=texActualStartupMirrorCleanStampNoStaleCorridorMaterial D hg liftA base pre seed
    cut m total Bp B0 Bc positive fits layout startRaw cutRaw preRows during postRows z lower upper
  exact newEq.trans chart

end TwoTapes.Physical.Preparation
