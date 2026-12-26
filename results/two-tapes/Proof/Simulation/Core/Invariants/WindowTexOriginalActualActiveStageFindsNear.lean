module
public import WindowTexActualSuccessShiftPrimitiveRows
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- From the actual far cap at Aj+7m, seek the independently
painted *current* whole-slot low Aj, then seek its actual short
high Aj+m−1 and take one physical right to the interior stage-left.
This never assumes an old origin at Aj+m. All existing ruler and
ancestor fields stay byte-exact. The route only visits the current
slot and pays 8m+2, not O(L). -/
theorem texOriginalActualActiveStageFindsNear {a b : Nat}
    (slotLow shortHigh : Fin a→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (Aj : Int) (m : Nat) (mp : 0<m) (atFar : c.headA=Aj+Int.ofNat (7*m))
    (slotChart : ∀ i≤7*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (shortChart : ∀ i<m,shortHigh (c.tapeA (Aj+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (park : ownsB c.headB)
    (lease : ∀ i≤7*m,ownsA (Aj+Int.ofNat i)) :
    let first := signedRulerDriveTable (b:=b) slotLow .left .stay false
    let second := signedRulerDriveTable (b:=b) shortHigh .right .stay false
    let third := texActualSuccessShiftLeaveARight (a:=a) (b:=b)
    let pair := phaseSpliceTable first second (1:Fin 2) (0:Fin 2)
    let T := phaseSpliceTable pair third (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) (7*m+1+m+1)
      (phaseSpliceNewMode 4 (1:Fin 2)) (Aj+Int.ofNat m) c.headB ownsA ownsB := by
  intro first second third pair T
  have addr (i : Nat) (hi : i<7*m+1) : signedRulerAddress c.headA .left i=Aj+Int.ofNat (7*m-i) := by
    rw [atFar]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    change Aj+((7*m:Nat):Int)+ -(i:Int)=Aj+((7*m-i:Nat):Int)
    omega
  have sees (i : Nat) (hi : i<7*m+1) :
      slotLow (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=7*m+1) := by
    rw [addr i hi]
    exact (slotChart _ (Nat.sub_le _ _)).trans (decide_eq_decide.mpr (by omega))
  have firstRun := texOriginalActualStageASeek slotLow .left c entry (7*m+1) (Nat.succ_pos _) sees ownsA ownsB park
    (fun i hi=>by rw [addr i hi]; exact lease _ (Nat.sub_le _ _))
  have pose1 : signedRulerAddress c.headA .left (7*m+1-1)=Aj := by
    rw [addr _ (by omega),show 7*m-(7*m+1-1)=0 by omega]
    change Aj+0=Aj
    exact Int.add_zero _
  rw [pose1] at firstRun
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,Aj,c.headB⟩
  have nextSees (i : Nat) (hi : i<m) : shortHigh (x.tapeA (signedRulerAddress x.headA .right i))=decide (i+1=m) := by
    simpa [x,signedRulerAddress,Motion.delta] using shortChart i hi
  have secondRun := texOriginalActualStageASeek shortHigh .right x rfl m mp nextSees ownsA ownsB park
    (fun i hi=>by simpa [x,signedRulerAddress,Motion.delta] using lease i (by omega))
  have pose2 : signedRulerAddress x.headA .right (m-1)=Aj+Int.ofNat (m-1) := by simp [x,signedRulerAddress,Motion.delta]
  rw [pose2] at secondRun
  have both := readOnlyBankAppend first second c (7*m+1) m (1:Fin 2) (0:Fin 2) (1:Fin 2)
    Aj c.headB (Aj+Int.ofNat (m-1)) c.headB ownsA ownsB firstRun secondRun mp
  let z : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,Aj+Int.ofNat (m-1),c.headB⟩
  have echo {n : Nat} (tape : Int→Fin n) (v : Int) : overwrite tape v (tape v)=tape := by
    funext i
    by_cases eq : i=v <;> simp [overwrite,eq]
  have atNear : run third z 1=⟨1,c.tapeA,c.tapeB,Aj+Int.ofNat m,c.headB⟩ := by
    change step third z=_
    unfold step
    dsimp only [third,z,texActualSuccessShiftLeaveARight]
    rw [ite_eq_left rfl,echo,echo]
    simp only [Motion.delta,Int.add_zero]
    have pos : Aj+Int.ofNat (m-1)+1=Aj+Int.ofNat m := by
      change Aj+((m-1:Nat):Int)+1=Aj+(m:Int)
      omega
    rw [pos]
  have thirdRun : ReadOnlyBankRun third z 1 1 (Aj+Int.ofNat m) c.headB ownsA ownsB := by
    refine ⟨?_,atNear,?_⟩
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨lease _ (by omega),park⟩
      · rw [atNear]
        exact ⟨lease _ (by omega),park⟩
  exact readOnlyBankAppend pair third (phaseSpliceOldCfg 2 c) (7*m+1+m) 1 (phaseSpliceNewMode 2 (1:Fin 2))
    (0:Fin 2) (1:Fin 2) (Aj+Int.ofNat (m-1)) c.headB (Aj+Int.ofNat m) c.headB ownsA ownsB both thirdRun (by decide)

end TwoTapes.Physical.Preparation
