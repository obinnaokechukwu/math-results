module
public import WindowUnaryRulerAlternation
public import WindowUnarySignedRulerDrive
public import WindowPhysicalReadOnlyBankAppend
public import WindowTexActualEpochMirrorHighDeposit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal original four-state first sign-suffix approach:
rewind actual fresh short A while B parks at returned mark, then
seek true temporary mirror-high at Bc−2 with A parked. -/
def texActualFirstOrderReachMirrorTableMaterial {a b k h : Nat}
    (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h) (lowA : Fin a→Bool) :
    Table 4 a (TexEpochRecordGuideSize h*b) :=
  phaseSpliceTable (signedRulerDriveTable (b:=TexEpochRecordGuideSize h*b) lowA .left .stay false)
    (rulerSwapTable (signedRulerDriveTable (b:=a) (texEpochMirrorHighMarker G hg) .right .stay false))
    (1:Fin 2) (0:Fin 2)

theorem texActualFirstOrderReachMirrorMeasuredMaterial {a b k h : Nat}
    (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h) (lowA : Fin a→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize h*b)) (start : c.state=0)
    (A1 : Int) (m span : Nat) (mp : 0<m)
    (atHigh : c.headA=A1+Int.ofNat (m-1))
    (shortChart : ∀ i<m,lowA (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (cueChart : ∀ i≤span,texEpochMirrorHighMarker G hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=span))
    (ownsA ownsB : Int→Prop) (leaseA : ∀ i<m,ownsA (A1+Int.ofNat i))
    (leaseB : ∀ i≤span,ownsB (c.headB+Int.ofNat i)) :
    ReadOnlyBankRun (texActualFirstOrderReachMirrorTableMaterial G hg lowA)
      (phaseSpliceOldCfg 2 c) (m+span+1) 3 A1 (c.headB+Int.ofNat span) ownsA ownsB := by
  let left:=signedRulerDriveTable (b:=TexEpochRecordGuideSize h*b) lowA .left .stay false
  let marker:=texEpochMirrorHighMarker (b:=b) G hg
  let right:=signedRulerDriveTable (b:=a) marker .right .stay false
  let seek:=rulerSwapTable right
  have address (i : Nat) (hi : i<m) :
      signedRulerAddress c.headA .left i=A1+Int.ofNat (m-1-i) := by
    have lim : i≤m-1 := by omega
    rw [atHigh]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_sub lim]
    omega
  have lowChart (i : Nat) (hi : i<m) :
      lowA (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=m) := by
    rw [address i hi]
    exact (shortChart _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  have aLease (i : Nat) (hi : i<m) : ownsA (signedRulerAddress c.headA .left i) := by
    rw [address i hi]
    exact leaseA _ (by omega)
  have bPark : ownsB c.headB := by
    have h:=leaseB 0 (Nat.zero_le _)
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using h
  have bLease (i : Nat) (_ : i≤(if false then m else m-1)) : ownsB (signedRulerAddress c.headB .stay i) := by
    simpa only [signedRulerAddress,Motion.delta,Int.zero_mul,Int.add_zero] using bPark
  obtain ⟨leftEarly,leftEnd,leftVisits⟩:=signedRulerDriveRun lowA .left .stay false c m mp start lowChart
    ownsA ownsB aLease bLease
  have first : ReadOnlyBankRun left c m 1 A1 c.headB ownsA ownsB := by
    refine ⟨?_,?_,leftVisits⟩
    · intro t ht bad
      have live : (run left c t).state=0 := congrArg Configuration.state (leftEarly t ht)
      rw [live] at bad
      exact (by decide : (0:Fin 2)≠1) bad
    · have endEq : run left c m=⟨1,c.tapeA,c.tapeB,A1,c.headB⟩ := by
        have h : run left c m=⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA .left (m-1),
          signedRulerAddress c.headB .stay (m-1)⟩ := leftEnd
        rw [address (m-1) (by omega)] at h
        simp only [Nat.sub_self,Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero,signedRulerAddress,Motion.delta,Int.zero_mul] at h
        exact h
      exact endEq
  let next : Configuration 2 a (TexEpochRecordGuideSize h*b):=⟨0,c.tapeA,c.tapeB,A1,c.headB⟩
  let swapped : Configuration 2 (TexEpochRecordGuideSize h*b) a:=⟨0,c.tapeB,c.tapeA,c.headB,A1⟩
  have marks (i : Nat) (hi : i<span+1) : marker (swapped.tapeA (signedRulerAddress swapped.headA .right i))=decide (i+1=span+1) := by
    change marker (c.tapeB (c.headB+1*Int.ofNat i))=_
    rw [Int.one_mul]
    exact (cueChart i (by omega)).trans (decide_eq_decide.mpr (by omega))
  have rightLease (i : Nat) (hi : i<span+1) : ownsB (signedRulerAddress swapped.headA .right i) := by
    change ownsB (c.headB+1*Int.ofNat i)
    rw [Int.one_mul]
    exact leaseB i (by omega)
  have aPark : ownsA A1 := by
    have h:=leaseA 0 mp
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using h
  have aParkLease (i : Nat) (_ : i≤(if false then span+1 else span+1-1)) : ownsA (signedRulerAddress swapped.headB .stay i) := by
    simpa only [swapped,signedRulerAddress,Motion.delta,Int.zero_mul,Int.add_zero] using aPark
  obtain ⟨rightEarly,rightEnd,rightVisits⟩:=signedRulerDriveRun marker .right .stay false swapped (span+1) (Nat.succ_pos _) rfl
    marks ownsB ownsA rightLease aParkLease
  have coupled (t : Nat) : run seek next t=rulerSwapCfg (run right swapped t) := rulerSwapRun right swapped t
  have second : ReadOnlyBankRun seek next (span+1) 1 A1 (c.headB+Int.ofNat span) ownsA ownsB := by
    refine ⟨?_,?_,?_⟩
    · intro t ht bad
      have live : (run seek next t).state=0 := by
        rw [coupled t,rightEarly t ht]
        rfl
      rw [live] at bad
      exact (by decide : (0:Fin 2)≠1) bad
    · rw [coupled (span+1),rightEnd]
      change (⟨1,c.tapeA,c.tapeB,signedRulerAddress A1 .stay (span+1-1),signedRulerAddress c.headB .right (span+1-1)⟩ :
        Configuration 2 a (TexEpochRecordGuideSize h*b))=_
      simp only [Nat.add_sub_cancel, signedRulerAddress,Motion.delta,Int.zero_mul,Int.one_mul,Int.add_zero]
      rfl
    · intro t ht
      rw [coupled t]
      exact ⟨(rightVisits t ht).2,(rightVisits t ht).1⟩
  have joined:=readOnlyBankAppend left seek c m (span+1) 1 0 1 A1 c.headB A1 (c.headB+Int.ofNat span) ownsA ownsB first second (Nat.succ_pos _)
  have modeEq : phaseSpliceNewMode 2 (1 : Fin 2) = (3 : Fin 4) := by decide
  rw [modeEq] at joined
  simpa only [texActualFirstOrderReachMirrorTableMaterial,Nat.add_assoc] using joined

end TwoTapes.Physical.Preparation
