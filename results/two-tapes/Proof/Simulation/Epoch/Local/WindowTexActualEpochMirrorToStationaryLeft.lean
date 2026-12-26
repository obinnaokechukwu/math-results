module
public import WindowTexActualEpochRecordLeftGuideLens
public import WindowUnarySignedRulerDrive
public import WindowUnaryRulerAlternation
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texEpochActualBLeftOneTable {a b : Nat} : Table 2 a b :=
  signedRulerDriveTable (fun (_:Fin a)=>true) .stay .left true

theorem texEpochActualBLeftOne {a b : Nat} (c : Configuration 2 a b)
    (entry : c.state=0) (ownsA ownsB : Int→Prop) (aRead : ownsA c.headA)
    (bRead : ownsB c.headB) (nextRead : ownsB (c.headB-1)) :
    ReadOnlyBankRun texEpochActualBLeftOneTable c 1 1 c.headA (c.headB-1) ownsA ownsB := by
  have leaseB (i : Nat) (h : i≤(if true then 1 else 1-1)) :
      ownsB (signedRulerAddress c.headB .left i) := by
    have h' : i≤1 := h
    have hz : i=0 ∨ i=1 := by omega
    rcases hz with eq|eq
    · subst i
      simpa [signedRulerAddress,Motion.delta] using bRead
    · subst i
      simpa [signedRulerAddress,Motion.delta,Int.sub_eq_add_neg] using nextRead
  obtain ⟨early,done,visit⟩:=signedRulerDriveRun (fun (_:Fin a)=>true) .stay .left true c 1
    (by decide) entry (fun i hi=>(decide_eq_true (by omega : i+1=1)).symm)
    ownsA ownsB (fun i _=>by simpa [signedRulerAddress,Motion.delta] using aRead) leaseB
  refine ⟨?_,?_,visit⟩
  · intro t ht bad
    change (run (signedRulerDriveTable (fun (_ : Fin a)=>true) .stay .left true) c t).state=1 at bad
    rw [early t ht] at bad
    exact (by decide : (0:Fin 2)≠1) bad
  · simpa [texEpochActualBLeftOneTable,signedRulerAddress,Motion.delta,Int.sub_eq_add_neg] using done

def texEpochActualBLeftSeekTable {a b : Nat} (mark : Fin b→Bool) : Table 2 a b :=
  rulerSwapTable (signedRulerDriveTable (b:=a) mark .left .stay false)

theorem texEpochActualBLeftSeek {a b : Nat} (mark : Fin b→Bool)
    (c : Configuration 2 a b) (n : Nat) (np : 0<n) (entry : c.state=0)
    (chart : ∀ i<n,mark (c.tapeB (c.headB-Int.ofNat i))=decide (i+1=n))
    (ownsA ownsB : Int→Prop) (aRead : ownsA c.headA)
    (lease : ∀ i<n,ownsB (c.headB-Int.ofNat i)) :
    ReadOnlyBankRun (texEpochActualBLeftSeekTable mark) c n 1 c.headA
      (c.headB-Int.ofNat (n-1)) ownsA ownsB := by
  let seed:=rulerSwapCfg c
  let raw:=signedRulerDriveTable (b:=a) mark .left .stay false
  obtain ⟨early,done,visit⟩:=signedRulerDriveRun mark .left .stay false seed n np entry
    (fun i h=>by simpa [seed,rulerSwapCfg,signedRulerAddress,Motion.delta,Int.sub_eq_add_neg] using chart i h)
    ownsB ownsA
    (fun i h=>by simpa [seed,rulerSwapCfg,signedRulerAddress,Motion.delta,Int.sub_eq_add_neg] using lease i h)
    (fun i _=>by simpa [seed,rulerSwapCfg,signedRulerAddress,Motion.delta] using aRead)
  have coupled (t : Nat) : run (texEpochActualBLeftSeekTable mark) c t=rulerSwapCfg (run raw seed t) := by
    have eq : rulerSwapCfg seed=c := rfl
    simpa only [texEpochActualBLeftSeekTable,eq] using rulerSwapRun raw seed t
  refine ⟨?_,?_,?_⟩
  · intro t ht bad
    rw [coupled t,early t ht] at bad
    exact (by decide : (0:Fin 2)≠1) bad
  · rw [coupled n,done]
    simp [seed,rulerSwapCfg,signedRulerAddress,Motion.delta,Int.sub_eq_add_neg]
  · intro t ht
    rw [coupled t]
    exact ⟨(visit t ht).2,(visit t ht).1⟩

/-- Fixed actual B return from the mirror high. Skip its own
transient record-left marker, seek W's real record-left, cross
one literal cell to the actual stationary high, then seek D.
This path does not inspect any selected logical mark or local
scratch validity flag, which may contain arbitrary marks.
No runtime span is supplied to the controller. -/
def texEpochActualMirrorToStationaryLeftTable {a b r : Nat} (hg : 0<r) :
    Table 8 a (TexEpochRecordGuideSize r*b) :=
  let one:=texEpochActualBLeftOneTable (a:=a) (b:=TexEpochRecordGuideSize r*b)
  let seek : Table 2 a (TexEpochRecordGuideSize r*b):=texEpochActualBLeftSeekTable (a:=a) (texEpochRecordLeftRead (b:=b) hg)
  let first:=phaseSpliceTable one seek (1:Fin 2) (0:Fin 2)
  let second:=phaseSpliceTable first one (3:Fin 4) (0:Fin 2)
  phaseSpliceTable second seek (5:Fin 6) (0:Fin 2)

/-- Actual fixed mirror-to-D return, measured from the current
physical high and both real marker charts. It is valid even
when the selected template is empty or all local scratch bits
are set. Every physical address visited is charged and leased. -/
theorem texEpochActualMirrorToStationaryLeft {a b r : Nat} (hg : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b))
    (S : Int) (L span : Nat) (sp : 0<span) (entry : c.state=0)
    (atHigh : c.headB=S+Int.ofNat (4*L+1+span))
    (localChart : ∀ i<span,
      texEpochRecordLeftRead hg (c.tapeB (S+Int.ofNat (4*L+1+i)))=decide (i=0))
    (stationaryChart : ∀ i≤4*L,texEpochRecordLeftRead hg (c.tapeB (S+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤4*L+1+span,ownsB (S+Int.ofNat i)) :
    ReadOnlyBankRun (texEpochActualMirrorToStationaryLeftTable (a:=a) (b:=b) hg)
      (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
      (span+4*L+3) 7 c.headA S ownsA ownsB := by
  let one:=texEpochActualBLeftOneTable (a:=a) (b:=TexEpochRecordGuideSize r*b)
  let seek : Table 2 a (TexEpochRecordGuideSize r*b):=texEpochActualBLeftSeekTable (a:=a) (texEpochRecordLeftRead (b:=b) hg)
  let v : Configuration 2 a (TexEpochRecordGuideSize r*b) :=
    ⟨0,c.tapeA,c.tapeB,c.headA,S+Int.ofNat (4*L+1+(span-1))⟩
  let w : Configuration 2 a (TexEpochRecordGuideSize r*b) :=
    ⟨0,c.tapeA,c.tapeB,c.headA,S+Int.ofNat (4*L+1)⟩
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b) :=
    ⟨0,c.tapeA,c.tapeB,c.headA,S+Int.ofNat (4*L)⟩
  have h1 : c.headB-1=v.headB := by rw [atHigh]; change _=S+Int.ofNat (4*L+1+(span-1)); simp only [Int.ofNat_eq_natCast]; omega
  have bHigh : ownsB c.headB := by rw [atHigh]; exact lease _ (Nat.le_refl _)
  have bFirst : ownsB (c.headB-1) := by rw [h1]; exact lease _ (by omega)
  have first:=texEpochActualBLeftOne c entry ownsA ownsB park bHigh bFirst
  rw [h1] at first
  have addr (i : Nat) (hi : i<span) : v.headB-Int.ofNat i=S+Int.ofNat (4*L+1+(span-1-i)) := by
    change S+Int.ofNat (4*L+1+(span-1))-Int.ofNat i=_
    simp only [Int.ofNat_eq_natCast]
    omega
  have vChart (i : Nat) (hi : i<span) :
      texEpochRecordLeftRead hg (v.tapeB (v.headB-Int.ofNat i))=decide (i+1=span) := by
    rw [addr i hi]
    exact (localChart _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  have vLease (i : Nat) (hi : i<span) : ownsB (v.headB-Int.ofNat i) := by
    rw [addr i hi]
    exact lease _ (by omega)
  have second:=texEpochActualBLeftSeek (texEpochRecordLeftRead hg) v span sp rfl vChart ownsA ownsB park vLease
  have h2 : v.headB-Int.ofNat (span-1)=w.headB := by
    rw [addr _ (by omega),Nat.sub_self]
  rw [h2] at second
  let A:=phaseSpliceTable one seek (1:Fin 2) (0:Fin 2)
  have joinedA:=readOnlyBankAppend one seek c 1 span (1:Fin 2) 0 1 c.headA v.headB
    c.headA w.headB ownsA ownsB first second sp
  have h3 : w.headB-1=x.headB := by change S+Int.ofNat (4*L+1)-1=S+Int.ofNat (4*L); simp only [Int.ofNat_eq_natCast]; omega
  have wRead : ownsB w.headB := lease _ (by omega)
  have xRead : ownsB (w.headB-1) := by rw [h3]; exact lease _ (by omega)
  have third:=texEpochActualBLeftOne w rfl ownsA ownsB park wRead xRead
  rw [h3] at third
  let B:=phaseSpliceTable A one (3:Fin 4) (0:Fin 2)
  have joinedB:=readOnlyBankAppend A one (phaseSpliceOldCfg 2 c) (1+span) 1
    (3:Fin 4) 0 1 c.headA w.headB c.headA x.headB ownsA ownsB joinedA third (by decide)
  have xAddr (i : Nat) (hi : i<4*L+1) :
      x.headB-Int.ofNat i=S+Int.ofNat (4*L-i) := by
    change S+Int.ofNat (4*L)-Int.ofNat i=_
    simp only [Int.ofNat_eq_natCast]
    omega
  have xChart (i : Nat) (hi : i<4*L+1) :
      texEpochRecordLeftRead hg (x.tapeB (x.headB-Int.ofNat i))=decide (i+1=4*L+1) := by
    rw [xAddr i hi]
    exact (stationaryChart _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  have xLease (i : Nat) (hi : i<4*L+1) : ownsB (x.headB-Int.ofNat i) := by
    rw [xAddr i hi]
    exact lease _ (by omega)
  have fourth:=texEpochActualBLeftSeek (texEpochRecordLeftRead hg) x (4*L+1) (by omega)
    rfl xChart ownsA ownsB park xLease
  have h4 : x.headB-Int.ofNat (4*L+1-1)=S := by
    rw [xAddr _ (by omega)]
    simp
  rw [h4] at fourth
  have joined:=readOnlyBankAppend B seek (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    (1+span+1) (4*L+1) (5:Fin 6) 0 1 c.headA x.headB c.headA S ownsA ownsB
    joinedB fourth (by omega)
  have bill : 1+span+1+(4*L+1)=span+4*L+3 := by omega
  rw [bill] at joined
  exact joined

end TwoTapes.Physical.Preparation
