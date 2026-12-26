module
public import WindowTexActualFirstReturnAHomeFromPaintedLowMaterial
public import WindowTexActualFirstReturnBHighFromShortMaterial
public import WindowTexActualFirstReturnTwoRightMaterial
public import WindowTexActualDetectorRepaintCustodyCore
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Physical read-only closure of a first returned slot: A-home, B
short high, and two right to the original caller. The fixed bank
has seven modes and does not depend on runtime lengths. -/
def texActualFirstReturnHomesBankMaterial {a b : Nat}
    (low : Fin a→Bool) (high : Fin b→Bool) : Table ((2+2)+3) a b :=
  phaseSpliceTable
    (phaseSpliceTable (texOriginalWritebackParkedALeftTable low)
      (texActualFirstReturnBHighTableMaterial high) (1:Fin 2) (0:Fin 2))
    texActualFirstReturnTwoRightTableMaterial
    (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 3)

theorem texActualFirstReturnSpliceEchoRowsMaterial {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (handoff : Fin n) (launch : Fin m)
    (hOld : TexRepaintRowCustody (fun w : Fin a=>w) old)
    (hNew : TexRepaintRowCustody (fun w : Fin a=>w) next) :
    TexRepaintRowCustody (fun w : Fin a=>w) (phaseSpliceTable old next handoff launch) := by
  intro q x y
  unfold phaseSpliceTable
  by_cases h : q.val<n
  · rw [dite_eq_left h]
    dsimp only
    by_cases hit : (⟨q.val,h⟩ : Fin n)=handoff
    · rw [ite_eq_left hit]
      exact hNew launch x y
    · rw [ite_eq_right hit]
      exact hOld ⟨q.val,h⟩ x y
  · rw [dite_eq_right h]
    exact hNew _ x y

theorem texActualFirstReturnHomesRowsMaterial {a b : Nat}
    (low : Fin a→Bool) (high : Fin b→Bool) :
    TexRepaintRowCustody (fun w : Fin a=>w) (texActualFirstReturnHomesBankMaterial low high) := by
  unfold texActualFirstReturnHomesBankMaterial
  apply texActualFirstReturnSpliceEchoRowsMaterial
  · apply texActualFirstReturnSpliceEchoRowsMaterial
    · intro q x y
      unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
      by_cases start : q=0
      · rw [ite_eq_left start]
        exact ⟨rfl,rfl⟩
      · rw [ite_eq_right start]
        exact ⟨rfl,rfl⟩
    · intro q x y
      unfold texActualFirstReturnBHighTableMaterial
      by_cases start : q=0
      · rw [ite_eq_left start]
        exact ⟨rfl,rfl⟩
      · rw [ite_eq_right start]
        exact ⟨rfl,rfl⟩
  · intro q x y
    unfold texActualFirstReturnTwoRightTableMaterial
    by_cases start : q=0
    · rw [ite_eq_left start]
      exact ⟨rfl,rfl⟩
    · rw [ite_eq_right start]
      by_cases one : q=1
      · rw [ite_eq_left one]
        exact ⟨rfl,rfl⟩
      · rw [ite_eq_right one]
        exact ⟨rfl,rfl⟩

theorem texActualFirstReturnHomesMeasuredMaterial {a b : Nat}
    (low : Fin a→Bool) (high : Fin b→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (A1 B0 : Int) (n m offset : Nat) (positive : 0<n) (inside : offset<m)
    (atA : c.headA=A1+Int.ofNat (n-1)) (atB : c.headB=B0+Int.ofNat offset)
    (aChart : ∀ i<n,low (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (bChart : ∀ i<m,high (c.tapeB (B0+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<n,ownsA (A1+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i))
    (caller : ∀ i≤2,ownsB (B0+Int.ofNat (m-1)+Int.ofNat i)) :
    let bank:=texActualFirstReturnHomesBankMaterial low high
    let seed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c)
    let bill:=n+(m-offset)+2
    ReadOnlyBankRun bank seed bill (phaseSpliceNewMode (2+2) (2:Fin 3))
      A1 (B0+Int.ofNat (m-1)+2) ownsA ownsB ∧
    ∀ t, (run bank seed t).tapeA=c.tapeA ∧ (run bank seed t).tapeB=c.tapeB := by
  intro bank seed bill
  have ownB : ownsB c.headB := by rw [atB]; exact leaseB offset inside
  have ownA : ownsA A1 := by
    have h:=leaseA 0 positive
    change ownsA (A1+0) at h
    simpa only [Int.add_zero] using h
  have first:=texActualFirstReturnAHomeFromPaintedLowMaterial low c entry A1 n positive atA aChart ownsA ownsB leaseA ownB
  let mid : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,A1,c.headB⟩
  have second:=texActualFirstReturnBHighFromShortMaterial high mid rfl B0 m offset inside atB bChart ownsA ownsB ownA leaseB
  let firstBank:=texOriginalWritebackParkedALeftTable (b:=b) low
  let secondBank:=texActualFirstReturnBHighTableMaterial (a:=a) high
  have both:=readOnlyBankAppend firstBank secondBank c n (m-offset) 1 0 1 A1 c.headB
    A1 (B0+Int.ofNat (m-1)) ownsA ownsB first second (by omega)
  let tail : Configuration 3 a b:=⟨0,c.tapeA,c.tapeB,A1,B0+Int.ofNat (m-1)⟩
  have final:=texActualFirstReturnTwoRightMeasuredMaterial tail rfl ownsA ownsB ownA caller
  refine ⟨?_,?_⟩
  · exact readOnlyBankAppend (phaseSpliceTable firstBank secondBank 1 0)
      texActualFirstReturnTwoRightTableMaterial (phaseSpliceOldCfg 2 c) (n+(m-offset)) 2
      (phaseSpliceNewMode 2 (1:Fin 2)) 0 2 A1 (B0+Int.ofNat (m-1))
      A1 (B0+Int.ofNat (m-1)+2) ownsA ownsB both final (by decide)
  · intro t
    have held:=texRepaintRunAllPrefixCustody (fun w : Fin a=>w) bank
      (texActualFirstReturnHomesRowsMaterial low high) seed t
    exact ⟨funext held.1,held.2⟩

end TwoTapes.Physical.Preparation
