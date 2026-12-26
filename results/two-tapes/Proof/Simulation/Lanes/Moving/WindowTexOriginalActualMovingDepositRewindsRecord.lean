module
public import WindowTexActualSuccessShiftPrimitiveRows
public import WindowTexOriginalActualRetainedParkedBReverse
public import WindowTexOriginalActualRetainedReturnsToAuthoredEdge
public import WindowTexActualEpochRecordLeftGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual record-end to record-start rewind after the whole
moving child deposit. A's decoded slot low and the freshly
authored physical recordLeft at C are independent measured
stopping tests. Both tapes echo. -/
theorem texOriginalActualMovingDepositRewindsRecord {a b r : Nat}
    (hg : 0<r) (slotLow : Fin a → Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (Aj C : Int) (m : Nat)
    (atA : c.headA=Aj+Int.ofNat (4*m)) (atB : c.headB=C+Int.ofNat (4*m))
    (slot : ∀ i≤4*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (record : ∀ i≤4*m,texEpochRecordLeftRead hg (c.tapeB (C+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop) (leaseA : ∀ i≤4*m,ownsA (Aj+Int.ofNat i))
    (leaseB : ∀ i≤4*m,ownsB (C+Int.ofNat i)) :
    let A:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) slotLow .left .stay false
    let B:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) (texEpochRecordLeftRead hg)
    let T:=phaseSpliceTable A B (1:Fin 2) (0:Fin 2)
    let paid:=4*m+1+(4*m+1)
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) paid (phaseSpliceNewMode 2 (1:Fin 2)) Aj C ownsA ownsB := by
  intro A B T paid
  let d:=4*m+1
  have addr (i : Nat) (hi : i<d) : signedRulerAddress c.headA .left i=Aj+Int.ofNat (4*m-i) := by
    rw [atA]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    have bound:i≤4*m:=by dsimp [d] at hi; omega
    have sum:Int.ofNat (4*m-i)+Int.ofNat i=Int.ofNat (4*m):=
      (Int.ofNat_add_ofNat (4*m-i) i).trans (congrArg Int.ofNat (Nat.sub_add_cancel bound))
    change Aj+Int.ofNat (4*m)-Int.ofNat i=Aj+Int.ofNat (4*m-i)
    omega
  have marked (i : Nat) (hi : i<d) : slotLow (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=d) := by
    rw [addr i hi,slot _ (Nat.sub_le _ _)]
    exact decide_eq_decide.mpr (by dsimp [d]; omega)
  have first := texOriginalActualStageASeek slotLow .left c entry d (Nat.succ_pos _) marked ownsA ownsB
    (by rw [atB]; exact leaseB _ le_rfl) (fun i hi=>by rw [addr i hi]; exact leaseA _ (Nat.sub_le _ _))
  have aHome : signedRulerAddress c.headA .left (d-1)=Aj := by rw [addr _ (by dsimp [d]; omega)]; simp [d]
  rw [aHome] at first
  let x : Configuration 2 a (TexEpochRecordGuideSize r*b):=⟨0,c.tapeA,c.tapeB,Aj,c.headB⟩
  have reach : C≤x.headB := by
    change C≤c.headB
    rw [atB]
    have nn:0≤Int.ofNat (4*m):=Int.natCast_nonneg (4*m)
    simpa only [Int.add_zero] using Int.add_le_add_left nn C
  have bMark (z : Int) (lo : C≤z) (hi : z≤x.headB) : texEpochRecordLeftRead hg (x.tapeB z)=decide (z=C) := by
    change z≤c.headB at hi
    rw [atB] at hi
    let i:=(z-C).toNat
    have cast : Int.ofNat i=z-C := Int.toNat_of_nonneg (by omega)
    have pose : z=C+Int.ofNat i := by omega
    have lim : i≤4*m := by
      apply Int.ofNat_le.mp
      change Int.ofNat i≤Int.ofNat (4*m)
      calc
        Int.ofNat i=z-C:=cast
        _≤Int.ofNat (4*m):=by omega
    rw [pose,show x.tapeB=c.tapeB from rfl,record i lim]
    exact decide_eq_decide.mpr (by omega)
  have bLease (z : Int) (lo : C≤z) (hi : z≤x.headB) : ownsB z := by
    change z≤c.headB at hi; rw [atB] at hi
    let i:=(z-C).toNat
    have cast : Int.ofNat i=z-C := Int.toNat_of_nonneg (by omega)
    have pose : z=C+Int.ofNat i := by omega
    have lim : i≤4*m := by
      apply Int.ofNat_le.mp
      change Int.ofNat i≤Int.ofNat (4*m)
      calc
        Int.ofNat i=z-C:=cast
        _≤Int.ofNat (4*m):=by omega
    rw [pose]; exact leaseB i lim
  have second := texOriginalActualRetainedParkedBReverse (texEpochRecordLeftRead hg) x rfl C reach bMark ownsA ownsB
    (by simpa [x] using leaseA 0 (Nat.zero_le _)) bLease
  have clock : (x.headB-C).toNat+1=d := by
    have diff:x.headB-C=Int.ofNat (4*m):=by change c.headB-C=_; rw [atB]; omega
    rw [diff]
    rfl
  rw [clock] at second
  exact readOnlyBankAppend A B c d d (1:Fin 2) (0:Fin 2) (1:Fin 2) Aj c.headB Aj C ownsA ownsB first second (Nat.succ_pos _)

/-- Positive child record has been rewound to C. The physical
header was actually installed and retained, so one paid left
stroke reaches its last token and a measured reverse scan
finds its true first token at Bc. No copied A exponent donor
or external length-controlled row is required. -/
theorem texOriginalActualMovingPositiveHeaderRewind {a b : Nat}
    (first : Fin b → Bool)
    (c : Configuration 2 a b) (entry : c.state=0)
    (Bc : Int) (e : Nat) (ep : 0<e) (atC : c.headB=Bc+Int.ofNat e)
    (chart : ∀ i<e,first (c.tapeB (Bc+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA)
    (lease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) :
    let left:=texOriginalActualRetainedLeaveLocalWLeft (a:=a) (b:=b)
    let seek:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) first
    let T:=phaseSpliceTable left seek (1:Fin 2) (0:Fin 2)
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) (1+e) (phaseSpliceNewMode 2 (1:Fin 2))
      c.headA Bc ownsA ownsB := by
  intro left seek T
  let B1:=Bc+Int.ofNat (e-1)
  have pose : c.headB-1=B1 := by
    have plus:Int.ofNat (e-1)+1=Int.ofNat e:=
      (Int.ofNat_add_ofNat (e-1) 1).trans (congrArg Int.ofNat (by omega))
    change c.headB-1=Bc+Int.ofNat (e-1)
    rw [atC,←plus]
    omega
  have firstOwned : ownsB c.headB := by rw [atC]; exact lease _ le_rfl
  have nextOwned : ownsB (c.headB-1) := by rw [pose]; exact lease _ (Nat.sub_le _ _)
  have echo {n:Nat}(tape:Int→Fin n)(z:Int):overwrite tape z (tape z)=tape:=by
    funext i
    by_cases eq:i=z <;> simp [overwrite,eq]
  have exactLeft:run left c 1=⟨1,c.tapeA,c.tapeB,c.headA,B1⟩:=by
    change step left c=_
    unfold step
    have row:left c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨1,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩:=by rw [entry]; rfl
    rw [row]
    dsimp only
    rw [echo,echo]
    simp only [Motion.delta,Int.add_zero]
    rw [show c.headB+(-1)=B1 by exact pose]
  have one:ReadOnlyBankRun left c 1 1 c.headA B1 ownsA ownsB:=by
    refine ⟨?_,exactLeft,?_⟩
    · intro t ht
      have tz:t=0:=by omega
      subst t
      change c.state≠1
      rw [entry]
      decide
    · intro t ht
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨park,firstOwned⟩
      · rw [exactLeft]
        exact ⟨park,pose ▸ nextOwned⟩
  let x : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,B1⟩
  have reach : Bc≤x.headB := by dsimp [x,B1]; have nn:=Int.natCast_nonneg (e-1); omega
  have now (z : Int) (lo : Bc≤z) (hi : z≤x.headB) : first (x.tapeB z)=decide (z=Bc) := by
    let i:=(z-Bc).toNat
    have cast : Int.ofNat i=z-Bc := Int.toNat_of_nonneg (by omega)
    have poseZ : z=Bc+Int.ofNat i := by omega
    have bound : i<e := by dsimp [x,B1] at hi; omega
    rw [poseZ,show x.tapeB=c.tapeB from rfl,chart i bound]
    exact decide_eq_decide.mpr (by omega)
  have leaseNow (z : Int) (lo : Bc≤z) (hi : z≤x.headB) : ownsB z := by
    let i:=(z-Bc).toNat
    have cast : Int.ofNat i=z-Bc := Int.toNat_of_nonneg (by omega)
    have poseZ : z=Bc+Int.ofNat i := by omega
    have bound : i≤e := by dsimp [x,B1] at hi; omega
    rw [poseZ]; exact lease i bound
  have second:=texOriginalActualRetainedParkedBReverse first x rfl Bc reach now ownsA ownsB park leaseNow
  have clock : (x.headB-Bc).toNat+1=e := by dsimp [x,B1]; simp; omega
  rw [clock] at second
  exact readOnlyBankAppend left seek c 1 e (1:Fin 2) (0:Fin 2) (1:Fin 2) c.headA B1 c.headA Bc ownsA ownsB one second ep

end TwoTapes.Physical.Preparation
