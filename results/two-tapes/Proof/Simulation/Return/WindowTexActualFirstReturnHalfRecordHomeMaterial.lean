module
public import WindowTexActualFirstReturnHalfRecordLeftMaterial
public import WindowTexActualFirstReturnAHomeFromPaintedLowMaterial
public import WindowTexActualRestoredMarkSourceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A read-only B mark seek on the literal original restored-mark
table, stopping at its genuine first seek handoff rather than
executing the obsolete reflected short strokes. -/
theorem texActualFirstReturnParentMarkSeekMaterial {a b : Nat}
    (marked : Fin b→Bool) (shortLow shortHigh : Fin a→Bool)
    (c : Configuration 6 a b) (center : Nat) (entry : c.state=5)
    (chart : ∀ i≤center,marked (c.tapeB (c.headB+Int.ofNat i))=decide (i=center))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤center,ownsB (c.headB+Int.ofNat i)) :
    ReadOnlyBankRun (texActualRestoredMarkSourceTable marked shortLow shortHigh) c
      (center+1) 0 c.headA (c.headB+Int.ofNat center) ownsA ownsB := by
  have trace:=texActualRestoredMarkSeekMeasured marked shortLow shortHigh c center entry chart
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [trace t (Nat.le_of_lt ht),ite_eq_right (Nat.ne_of_lt ht)]
    change (5:Fin 6)≠0
    decide
  · rw [trace (center+1) le_rfl,ite_eq_left rfl,Nat.min_eq_right (by omega)]
  · intro t ht
    rw [trace t ht]
    exact ⟨park,lease _ (Nat.min_le_right _ _)⟩

/-- Fresh record parity scan and actual low rewind. The new
inner edge defines the radius; no short-ruler field authored
by the child is consulted. Both tapes are echoed throughout. -/
def texActualFirstReturnHalfRecordHomeTableMaterial {a b : Nat}
    (edge : Fin a→Fin 2) (low : Fin a→Bool) : Table (3+2) a b :=
  phaseSpliceTable (texActualFirstReturnHalfRecordLeftTableMaterial edge)
    (texOriginalWritebackParkedALeftTable low) 2 0

theorem texActualFirstReturnHalfRecordHomeMeasuredMaterial {a b : Nat}
    (edge : Fin a→Fin 2) (low : Fin a→Bool)
    (c : Configuration 3 a b) (entry : c.state=0) (d : Nat)
    (edgeChart : ∀ i≤2*d,edge (c.tapeA (c.headA+Int.ofNat i))=(if i=2*d then 1 else 0))
    (lowChart : ∀ i≤2*d,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i≤2*d,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤d,ownsB (c.headB-Int.ofNat i)) :
    ReadOnlyBankRun (texActualFirstReturnHalfRecordHomeTableMaterial edge low)
      (phaseSpliceOldCfg 2 c) ((2*d+1)+(2*d+1)) (phaseSpliceNewMode 3 1)
      c.headA (c.headB-Int.ofNat d) ownsA ownsB := by
  let n:=2*d+1
  let T:=texActualFirstReturnHalfRecordLeftTableMaterial (b:=b) edge
  let mid : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA+Int.ofNat (2*d),c.headB-Int.ofNat d⟩
  have trace:=texActualFirstReturnHalfRecordLeftTraceMaterial edge c entry d edgeChart
  have first : ReadOnlyBankRun T c n 2 mid.headA mid.headB ownsA ownsB := by
    refine ⟨?_,?_,?_⟩
    · intro t ht
      have cap : t≤2*d+1 := by dsimp [n] at ht; omega
      change (run T c t).state≠2
      rw [trace t cap,ite_eq_right (by dsimp [n] at ht; omega : t≠2*d+1)]
      change (if t%2=0 then (0:Fin 3) else 1)≠2
      split <;> decide
    · change run T c (2*d+1)=_
      rw [trace (2*d+1) le_rfl,ite_eq_left rfl,Nat.min_eq_right (by omega)]
      have half : (2*d)/2=d := by omega
      rw [half]
    · intro t ht
      have cap : t≤2*d+1 := ht
      change ownsA (run T c t).headA ∧ ownsB (run T c t).headB
      rw [trace t cap]
      have half : min t (2*d)/2≤d := by
        have h := Nat.min_le_right t (2*d)
        omega
      exact ⟨leaseA _ (Nat.min_le_right _ _),leaseB _ half⟩
  have pose : mid.headA=c.headA+Int.ofNat (n-1) := by
    change c.headA+Int.ofNat (2*d)=c.headA+Int.ofNat (n-1)
    rfl
  have later :=texActualFirstReturnAHomeFromPaintedLowMaterial low mid rfl c.headA n
    (by dsimp [n]; omega) pose
    (fun i hi=>lowChart i (by dsimp [n] at hi; omega))
    ownsA ownsB (fun i hi=>leaseA i (by dsimp [n] at hi; omega)) (leaseB d le_rfl)
  exact readOnlyBankAppend T (texOriginalWritebackParkedALeftTable low) c n n 2 0 1
    mid.headA mid.headB c.headA mid.headB ownsA ownsB first later (by dsimp [n]; omega)

end TwoTapes.Physical.Preparation
