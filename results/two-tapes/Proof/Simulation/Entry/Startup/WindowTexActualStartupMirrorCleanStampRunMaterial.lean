module
public import WindowTexActualStartupMirrorCleanStampRowsMaterial
public import WindowTexActualReversePhysicalBVisitMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- True paid cell recurrence on the distinct clean-stamp table,
using the genuine projected raw configuration before and after
the very same physical tick. -/
theorem texActualStartupMirrorCleanStampCellStepMaterial {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) (preMode : Fin q → Bool)
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) (t : Nat) (z : Int) :
    let T:=texActualStartupMirrorCleanStampTableMaterial D hg raw base preMode
    let R:=run T c
    let old:=run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c)
    let event:=texActualSelectedMirrorDepositOutput base (old t).state (old (t+1)).state
    texEpochMirrorHighMarker D hg ((R (t+1)).tapeB z)=
      if z=(old t).headB then
        if event then decide ((old (t+1)).state.val=base+1)
        else if preMode (old (t+1)).state then false else texEpochMirrorHighMarker D hg ((R t).tapeB z)
      else texEpochMirrorHighMarker D hg ((R t).tapeB z) := by
  intro T R old event
  let x:=R t
  let aWord:=x.tapeA x.headA
  let bWord:=x.tapeB x.headB
  let rawRow:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw x.state aWord bWord
  have projection (i : Nat) : texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) (R i)=old i :=
    texActualStartupMirrorCleanStampProjectedRunMaterial D hg raw base preMode c i
  have before : x.state=(old t).state := congrArg Configuration.state (projection t)
  have head : x.headB=(old t).headB := congrArg Configuration.headB (projection t)
  have after : rawRow.state=(old (t+1)).state := by
    have h:=congrArg Configuration.state (projection (t+1))
    change (T x.state aWord bWord).state=(old (t+1)).state at h
    exact h
  have marker : texEpochMirrorHighMarker D hg (T x.state aWord bWord).writeB=
      if texActualSelectedMirrorDepositOutput base x.state rawRow.state then
        decide (rawRow.state.val=base+1)
        else if preMode rawRow.state then false else texEpochMirrorHighMarker D hg bWord :=
    texActualStartupMirrorCleanStampRowMaterial D hg raw base preMode x.state aWord bWord
  rw [before,after] at marker
  change texEpochMirrorHighMarker D hg
      (overwrite x.tapeB x.headB (T x.state aWord bWord).writeB z)=_
  rw [←head]
  by_cases hit : z=x.headB
  · simp only [overwrite,hit,ite_true]
    rw [before]
    exact marker
  · simp only [overwrite,ite_eq_right hit]
    rfl


/-- On an actual run segment, a cell is unchanged whenever it is
not scanned or neither of the two actual marker writes occurs. -/
theorem texActualStartupMirrorCleanStampMarkerStableMaterial {q a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) (preMode : Fin q → Bool)
    (c : Configuration q a (TexEpochRecordGuideSize r*b))
    (start duration : Nat) (z : Int) :
    let R:=run (texActualStartupMirrorCleanStampTableMaterial D hg raw base preMode) c
    let old:=run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c)
    let event:=fun t=>texActualSelectedMirrorDepositOutput base (old t).state (old (t+1)).state
    (∀ i<duration,z≠(old (start+i)).headB ∨
      (event (start+i)=false ∧ preMode (old (start+i+1)).state=false)) →
    texEpochMirrorHighMarker D hg ((R (start+duration)).tapeB z)=
      texEpochMirrorHighMarker D hg ((R start).tapeB z) := by
  intro R old event off
  induction duration with
  | zero => rfl
  | succ n ih =>
    have step : texEpochMirrorHighMarker D hg ((R (start+n+1)).tapeB z)=
        if z=(old (start+n)).headB then
          if event (start+n) then decide ((old (start+n+1)).state.val=base+1)
            else if preMode (old (start+n+1)).state then false
              else texEpochMirrorHighMarker D hg ((R (start+n)).tapeB z)
        else texEpochMirrorHighMarker D hg ((R (start+n)).tapeB z) :=
      texActualStartupMirrorCleanStampCellStepMaterial D hg raw base preMode c (start+n) z
    have keep : texEpochMirrorHighMarker D hg ((R (start+n+1)).tapeB z)=
        texEpochMirrorHighMarker D hg ((R (start+n)).tapeB z) := by
      rw [step]
      by_cases hit : z=(old (start+n)).headB
      · rw [ite_eq_left hit]
        have no := (off n (by omega)).resolve_left (fun h=>h hit)
        rw [no.1,ite_eq_right (by decide : (false:Bool)≠true),
          no.2,ite_eq_right (by decide : (false:Bool)≠true)]
      · rw [ite_eq_right hit]
    exact keep.trans (ih (fun i hi=>off i (by omega)))

/-- Any address genuinely scanned before deposit has no stale
temporary marker at that reached prefix, independently of the
incoming contents. The supplied finite mode classification must
be true on those actual raw producing ticks. -/
theorem texActualStartupMirrorCleanStampPreVisitedMaterial {q a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) (preMode : Fin q → Bool)
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) (cut : Nat) :
    let R:=run (texActualStartupMirrorCleanStampTableMaterial D hg raw base preMode) c
    let old:=run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c)
    let event:=fun t=>texActualSelectedMirrorDepositOutput base (old t).state (old (t+1)).state
    (∀ t<cut,event t=false ∧ preMode (old (t+1)).state=true) →
    ∀ z,(∃ i<cut,(old i).headB=z) →
      texEpochMirrorHighMarker D hg ((R cut).tapeB z)=false := by
  intro R old event before
  induction cut with
  | zero => intro z hit; obtain ⟨i,hi,_⟩:=hit; exact (Nat.not_lt_zero _ hi).elim
  | succ t ih =>
    intro z seen
    have step : texEpochMirrorHighMarker D hg ((R (t+1)).tapeB z)=
        if z=(old t).headB then
          if event t then decide ((old (t+1)).state.val=base+1)
            else if preMode (old (t+1)).state then false
              else texEpochMirrorHighMarker D hg ((R t).tapeB z)
        else texEpochMirrorHighMarker D hg ((R t).tapeB z) :=
      texActualStartupMirrorCleanStampCellStepMaterial D hg raw base preMode c t z
    rw [step]
    by_cases hit : z=(old t).headB
    · rw [ite_eq_left hit,(before t (Nat.lt_succ_self _)).1,
        ite_eq_right (by decide : (false:Bool)≠true),
        (before t (Nat.lt_succ_self _)).2,ite_eq_left rfl]
    · rw [ite_eq_right hit]
      apply ih (fun i hi=>before i (Nat.lt_trans hi (Nat.lt_succ_self _))) z
      obtain ⟨i,hi,atZ⟩:=seen
      have early : i<t := by
        by_contra notEarly
        have eq : i=t := by omega
        subst i
        exact hit atZ.symm
      exact ⟨i,early,atZ⟩

/-- A genuinely reached pre-deposit raw B path scans the entire
prefix corridor by unit motion. Its paid clear rows remove every
stale temporary marker there, then the actual measured deposit
writes exactly one marker and the subsequent true post-modes
do not change it. No initial freshness, future trace existence,
extra tick or runtime field is assumed. The concrete finite
pre-mode classifier and chronology are a separately checked
physical table obligation. -/
theorem texActualStartupMirrorCleanStampNoStaleCorridorMaterial {q a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) (preMode : Fin q → Bool)
    (c : Configuration q a (TexEpochRecordGuideSize r*b))
    (cut m total : Nat) (Bp B0 Bc : Int) (positive : 0<m)
    (fits : cut+m≤total) (layout : B0+Int.ofNat (m-1)=Bc-2) :
    let R:=run (texActualStartupMirrorCleanStampTableMaterial D hg raw base preMode) c
    let rawSeed:=texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c
    let old:=run raw rawSeed
    let event:=fun t=>texActualSelectedMirrorDepositOutput base (old t).state (old (t+1)).state
    (old 0).headB≤Bp → (old cut).headB=B0 →
    (∀ t<cut,event t=false ∧ preMode (old (t+1)).state=true) →
    (∀ i<m,(old (cut+i)).headB=B0+Int.ofNat i ∧ event (cut+i)=true ∧
      decide ((old (cut+i+1)).state.val=base+1)=decide (i+1=m)) →
    (∀ t,cut+m≤t → t<total → event t=false ∧ preMode (old (t+1)).state=false) →
    ∀ z,Bp≤z → z≤Bc-2 → texEpochMirrorHighMarker D hg ((R total).tapeB z)=decide (z=Bc-2) := by
  intro R rawSeed old event startB atCut before dep after
  have depositChart : ∀ i<m,texEpochMirrorHighMarker D hg ((R total).tapeB (B0+Int.ofNat i))=decide (i+1=m) := by
    intro i hi
    let z:=B0+Int.ofNat i
    let begin:=cut+i+1
    have earlier : begin≤total := by dsimp [begin]; omega
    have ink : texEpochMirrorHighMarker D hg ((R begin).tapeB z)=decide (i+1=m) := by
      have step : texEpochMirrorHighMarker D hg ((R begin).tapeB z)=
          if z=(old (cut+i)).headB then
            if event (cut+i) then decide ((old (cut+i+1)).state.val=base+1)
              else if preMode (old (cut+i+1)).state then false
                else texEpochMirrorHighMarker D hg ((R (cut+i)).tapeB z)
          else texEpochMirrorHighMarker D hg ((R (cut+i)).tapeB z) :=
        texActualStartupMirrorCleanStampCellStepMaterial D hg raw base preMode c (cut+i) z
      have same : z=(old (cut+i)).headB := (dep i hi).1.symm
      rw [step,ite_eq_left same]
      simp only [(dep i hi).2.1,ite_true]
      exact (dep i hi).2.2
    have noLater (u : Nat) (hu : u<total-begin) :
        z≠(old (begin+u)).headB ∨
          (event (begin+u)=false ∧ preMode (old (begin+u+1)).state=false) := by
      by_cases late : cut+m≤begin+u
      · exact Or.inr (after _ late (by omega))
      · let j:=begin+u-cut
        have jcap : j<m := by dsimp [j,begin] at *; omega
        have clock : cut+j=begin+u := by dsimp [j,begin]; omega
        left
        intro eq
        rw [←clock,(dep j jcap).1] at eq
        change B0+Int.ofNat i=B0+Int.ofNat j at eq
        simp only [Int.ofNat_eq_natCast] at eq
        dsimp [j,begin] at *
        omega
    have same : texEpochMirrorHighMarker D hg ((R (begin+(total-begin))).tapeB z)=
        texEpochMirrorHighMarker D hg ((R begin).tapeB z) :=
      texActualStartupMirrorCleanStampMarkerStableMaterial D hg raw base preMode c begin (total-begin) z noLater
    rw [show begin+(total-begin)=total by omega] at same
    exact same.trans ink
  intro z lo hi
  have lay : B0+((m-1:Nat):Int)=Bc-2 := layout
  by_cases outside : z<B0
  · have visited : ∃ i<cut,(old i).headB=z :=
      texRefinedPhysicalWalkVisitsBelowFinal (fun t=>(old t).headB)
        (texRefinedPhysicalRunBOne raw rawSeed) cut z (startB.trans lo) (by rwa [atCut])
    have fresh : texEpochMirrorHighMarker D hg ((R cut).tapeB z)=false :=
      texActualStartupMirrorCleanStampPreVisitedMaterial D hg raw base preMode c cut before z visited
    have untouched (i : Nat) (iFit : i<total-cut) :
        z≠(old (cut+i)).headB ∨
          (event (cut+i)=false ∧ preMode (old (cut+i+1)).state=false) := by
      by_cases late : cut+m≤cut+i
      · exact Or.inr (after _ late (by omega))
      · left
        have cap : i<m := by omega
        rw [(dep i cap).1]
        intro same
        change z=B0+(i:Int) at same
        omega
    have same : texEpochMirrorHighMarker D hg ((R (cut+(total-cut))).tapeB z)=
        texEpochMirrorHighMarker D hg ((R cut).tapeB z) :=
      texActualStartupMirrorCleanStampMarkerStableMaterial D hg raw base preMode c cut (total-cut) z untouched
    rw [show cut+(total-cut)=total by omega] at same
    have notEnd : z≠Bc-2 := by omega
    rw [same,fresh,decide_eq_false notEnd]
  · let i:=(z-B0).toNat
    have addr : z=B0+Int.ofNat i := by
      dsimp [i]
      have h : ((z-B0).toNat : Int)=z-B0 := Int.toNat_of_nonneg (by omega)
      omega
    have castAddr : z=B0+(i:Int) := addr
    have inside : i<m := by omega
    rw [addr,depositChart i inside]
    by_cases last : i+1=m
    · have endHere : B0+Int.ofNat i=Bc-2 := by
        change B0+(i:Int)=Bc-2
        omega
      rw [decide_eq_true last,decide_eq_true endHere]
    · have notEnd : B0+Int.ofNat i≠Bc-2 := by
        change B0+(i:Int)≠Bc-2
        omega
      rw [decide_eq_false last,decide_eq_false notEnd]

end TwoTapes.Physical.Preparation
