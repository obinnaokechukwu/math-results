module
public import WindowTexActualSelectedMirrorStampCellStepMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A physical selected mirror marker does not change when actual
row recurrence has no stamp at that address. This is a finite run
equation, not an assumed or supplied replacement run. -/
theorem texActualSelectedMirrorMarkerStable {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat)
    (c : Configuration q a (TexEpochRecordGuideSize r*b))
    (start duration : Nat) (z : Int) :
    let R:=run (texActualSelectedStartupMirrorStampTable D hg raw base) c
    let old:=run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c)
    let event:=fun t=>texActualSelectedMirrorDepositOutput base (old t).state (old (t+1)).state
    (∀ i<duration,z≠(old (start+i)).headB ∨ event (start+i)=false) →
    texEpochMirrorHighMarker D hg ((R (start+duration)).tapeB z)=
      texEpochMirrorHighMarker D hg ((R start).tapeB z) := by
  intro R old event off
  induction duration with
  | zero => rfl
  | succ n ih =>
    have step : texEpochMirrorHighMarker D hg ((R (start+n+1)).tapeB z)=
        if z=(old (start+n)).headB then
          if event (start+n) then decide ((old (start+n+1)).state.val=base+1)
            else texEpochMirrorHighMarker D hg ((R (start+n)).tapeB z)
        else texEpochMirrorHighMarker D hg ((R (start+n)).tapeB z) :=
      texActualSelectedMirrorStampCellStep D hg raw base c (start+n) z
    have keep : texEpochMirrorHighMarker D hg ((R (start+n+1)).tapeB z)=
        texEpochMirrorHighMarker D hg ((R (start+n)).tapeB z) := by
      rw [step]
      by_cases hit : z=(old (start+n)).headB
      · rw [ite_eq_left hit]
        have no : event (start+n)=false := (off n (by omega)).resolve_left (fun h=>h hit)
        rw [no,ite_eq_right (by decide : (false:Bool)≠true)]
      · rw [ite_eq_right hit]
    exact keep.trans (ih (fun i hi=>off i (by omega)))

/-- Exact measured selected deposit chart: all paid scan addresses
are physically observed, exactly the last producing tick authors
the marker; no later stamp can overwrite the chart. The initial
exterior observation is retained, not invented. -/
theorem texActualSelectedMirrorDepositChart {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat)
    (c : Configuration q a (TexEpochRecordGuideSize r*b))
    (cut m total : Nat) (B0 : Int) (fits : cut+m≤total) :
    let R:=run (texActualSelectedStartupMirrorStampTable D hg raw base) c
    let old:=run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c)
    let event:=fun t=>texActualSelectedMirrorDepositOutput base (old t).state (old (t+1)).state
    (∀ t<cut,event t=false) →
    (∀ i<m,(old (cut+i)).headB=B0+Int.ofNat i ∧ event (cut+i)=true ∧
      decide ((old (cut+i+1)).state.val=base+1)=decide (i+1=m)) →
    (∀ t,cut+m≤t→t<total→event t=false) →
    (∀ i<m,texEpochMirrorHighMarker D hg ((R total).tapeB (B0+Int.ofNat i))=decide (i+1=m)) ∧
    ∀ z,(∀ i<m,z≠B0+Int.ofNat i)→
      texEpochMirrorHighMarker D hg ((R total).tapeB z)=texEpochMirrorHighMarker D hg (c.tapeB z) := by
  intro R old event before dep after
  constructor
  · intro i hi
    let z:=B0+Int.ofNat i
    let begin:=cut+i+1
    have earlier : begin≤total := by dsimp [begin]; omega
    have ink : texEpochMirrorHighMarker D hg ((R begin).tapeB z)=decide (i+1=m) := by
      have step : texEpochMirrorHighMarker D hg ((R begin).tapeB z)=
          if z=(old (cut+i)).headB then
            if event (cut+i) then decide ((old (cut+i+1)).state.val=base+1)
              else texEpochMirrorHighMarker D hg ((R (cut+i)).tapeB z)
          else texEpochMirrorHighMarker D hg ((R (cut+i)).tapeB z) :=
        texActualSelectedMirrorStampCellStep D hg raw base c (cut+i) z
      have same : z=(old (cut+i)).headB := (dep i hi).1.symm
      rw [step,ite_eq_left same]
      simp only [(dep i hi).2.1,ite_true]
      exact (dep i hi).2.2
    have noLater (u : Nat) (hu : u<total-begin) :
        z≠(old (begin+u)).headB ∨ event (begin+u)=false := by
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
      texActualSelectedMirrorMarkerStable D hg raw base c begin (total-begin) z noLater
    rw [show begin+(total-begin)=total by omega] at same
    exact same.trans ink
  · intro z off
    have untouched (t : Nat) (ht : t<total) :
        z≠(old (0+t)).headB ∨ event (0+t)=false := by
      rw [Nat.zero_add]
      by_cases early : t<cut
      · exact Or.inr (before t early)
      · by_cases late : cut+m≤t
        · exact Or.inr (after t late ht)
        · let i:=t-cut
          have hi : i<m := by dsimp [i]; omega
          have date : cut+i=t := by dsimp [i]; omega
          rw [←date,(dep i hi).1]
          exact Or.inl (off i hi)
    have same := texActualSelectedMirrorMarkerStable D hg raw base c 0 total z untouched
    rw [Nat.zero_add] at same
    exact same

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- The literal selected stamp event is determined by the actual
producing-mode chronology, not just the final written cell.
In particular the first subsequent row cannot re-stamp the terminal
mode. The native cell-step theorem then gives the real outer guide. -/
theorem texActualMirrorEventsOfMeasuredDepositModesMaterial
    {q a b : Nat} (raw : Table q a b) (c : Configuration q a b)
    (base cut m total : Nat) (B0 : Int) (_fit : cut+m≤total)
    (before : ∀ t≤cut,(run raw c t).state.val<base ∨ base+2≤(run raw c t).state.val)
    (produce : ∀ i<m,(run raw c (cut+i)).headB=B0+Int.ofNat i ∧
      (run raw c (cut+i+1)).state.val=(if i+1=m then base+1 else base))
    (after : ∀ t,cut+m<t→t≤total→base+2≤(run raw c t).state.val) :
    let R:=run raw c
    let event:=fun t=>texActualSelectedMirrorDepositOutput base (R t).state (R (t+1)).state
    (∀ t<cut,event t=false) ∧
    (∀ i<m,(R (cut+i)).headB=B0+Int.ofNat i ∧ event (cut+i)=true ∧
      decide ((R (cut+i+1)).state.val=base+1)=decide (i+1=m)) ∧
    (∀ t,cut+m≤t→t<total→event t=false) := by
  intro R event
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h:=before (t+1) (by omega)
    change (R (t+1)).state.val<base ∨ base+2≤(R (t+1)).state.val at h
    unfold event texActualSelectedMirrorDepositOutput
    exact decide_eq_false (by omega)
  · intro i hi
    obtain ⟨head,mode⟩:=produce i hi
    have notTerminal : (R (cut+i)).state.val≠base+1 := by
      cases i with
      | zero =>
        have h:=before cut (Nat.le_refl _)
        change (R cut).state.val<base ∨ base+2≤(R cut).state.val at h
        change (R cut).state.val≠base+1
        omega
      | succ j =>
        have h:=(produce j (by omega)).2
        change (R (cut+j+1)).state.val=(if j+1=m then base+1 else base) at h
        rw [ite_eq_right (by omega : j+1≠m)] at h
        have date : cut+j+1=cut+(j+1) := by omega
        rw [date] at h
        omega
    refine ⟨head,?_,?_⟩
    · unfold event texActualSelectedMirrorDepositOutput
      rw [mode]
      by_cases last : i+1=m
      · rw [ite_eq_left last]
        exact decide_eq_true (Or.inr ⟨rfl,notTerminal⟩)
      · rw [ite_eq_right last]
        exact decide_eq_true (Or.inl rfl)
    · change (R (cut+i+1)).state.val=(if i+1=m then base+1 else base) at mode
      rw [mode]
      by_cases last : i+1=m
      · rw [ite_eq_left last,decide_eq_true rfl,decide_eq_true last]
      · rw [ite_eq_right last,decide_eq_false (by omega : base≠base+1),decide_eq_false last]
  · intro t ht htotal
    have h:=after (t+1) (by omega) (by omega)
    change base+2≤(R (t+1)).state.val at h
    unfold event texActualSelectedMirrorDepositOutput
    exact decide_eq_false (by omega)

end TwoTapes.Physical.Preparation
