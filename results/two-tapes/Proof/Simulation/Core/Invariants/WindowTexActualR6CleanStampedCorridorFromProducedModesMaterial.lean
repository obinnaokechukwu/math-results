module
public import WindowTexActualStartupMirrorCleanStampRunMaterial
public import WindowTexActualR6CleanStampedFullStartupProjectionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual fixed literal clean-stamped full startup uses the
old *measured* selected outer run, not a second arbitrarily
chosen mode sequence. The exact width/rewind/append ranges
determine the two marker writers once at table construction.
The actual producing-mode chronology must come from the genuine
measured physical selected startup. No initial marker freshness
or additional clearing clock is required. -/
theorem texActualR6CleanStampedCorridorFromProducedModesMaterial {n a b k g : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin g) (hg : 0<g) (raw : Table n a b)
    (seed : Configuration n (2*a) (TexEpochRecordGuideSize g*b))
    (cut m total : Nat) (Bp B0 Bc : Int) (positive : 0<m)
    (fits : cut+m≤total) (layout : B0+Int.ofNat (m-1)=Bc-2) :
    let base:=texActualSelectedMirrorDepositBase k
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let cleaned:=run (texActualR6CleanStampedFullStartupMaterial D hg raw) seed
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
  let pre:=@texActualSelectedMirrorPreClearModeMaterial k n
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
    refine ⟨?_,texActualSelectedMirrorPreClearModeOnPreMaterial k (R (t+1)).state h⟩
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
    refine ⟨?_,texActualSelectedMirrorPreClearModeOffPostMaterial k (R (t+1)).state h⟩
    unfold event texActualSelectedMirrorDepositOutput
    simp [neither.1,neither.2]
  exact texActualStartupMirrorCleanStampNoStaleCorridorMaterial D hg liftA base pre seed
    cut m total Bp B0 Bc positive fits layout startRaw cutRaw preRows during postRows

end TwoTapes.Physical.Preparation
