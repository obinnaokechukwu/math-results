module
public import WindowTexOriginalActualActiveStageFindsNear
public import WindowTexOriginalActualActiveStageFarCap
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Current active slot stage [Aj+m,Aj+7m] is genuinely inside
the current owned slot when fixed K≥8. First m emitted prefix
cells are strictly disjoint from it; neither neighboring slot
nor old parent permanent field is part of the write lease. -/
theorem texOriginalActualActiveStageGeometry (Aj : Int) (m K i j : Nat) (_mp : 0<m) (Kp : 8≤K)
    (hi : i≤6*m) (hj : j<m) :
    Aj≤Aj+Int.ofNat (m+i) ∧ Aj+Int.ofNat (m+i)<Aj+Int.ofNat (K*m) ∧
    Aj+Int.ofNat j<Aj+Int.ofNat (m+i) := by
  have cap := Nat.mul_le_mul_right m Kp
  have inSlot : m+i<K*m := by omega
  have before : j<m+i := by omega
  change Aj≤Aj+((m+i:Nat):Int) ∧ Aj+((m+i:Nat):Int)<Aj+((K*m:Nat):Int) ∧ Aj+(j:Int)<Aj+((m+i:Nat):Int)
  omega

/-- Actual near stamp uses the original external cap writer at its
physically reached interior address; far is preserved and the
first m emitted prefix remains untouched. This gives two markers
of the same finite bit, with far checked only at W-high during
retained capture. The near marker is explicitly retired before
full stage readback. -/
theorem texOriginalActualActiveStageMarkNear {p a b : Nat}
    (c : Configuration 2 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (m : Nat) (_mp : 0<m)
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=6*m))
    (ownsA ownsB writesA : Int→Prop) (oa : ownsA c.headA) (ob : ownsB c.headB) (grant : writesA c.headA) :
    let T := texEpochSlotOneFinalWindowCapTable (p:=p) (a:=a) (b:=b)
    let R := run T c
    let y := R 1
    TexOriginalMeasuredWriteBank T c 1 y ownsA ownsB ∧ y.state=1 ∧ y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=0∨i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,z≠c.headA→y.tapeA z=c.tapeA z) ∧ writesA c.headA := by
  intro T R y
  let v := texEpochSlotOneWindowCapPut (c.tapeA c.headA) true
  have echo : overwrite c.tapeB c.headB (c.tapeB c.headB)=c.tapeB := by
    funext i
    by_cases eq : i=c.headB <;> simp [overwrite,eq]
  have endExact : y=⟨1,overwrite c.tapeA c.headA v,c.tapeB,c.headA,c.headB⟩ := by
    change step T c=_
    unfold step
    dsimp only [T,texEpochSlotOneFinalWindowCapTable]
    rw [entry,ite_eq_left rfl,echo]
    simp [v,Motion.delta]
  have fields := texEpochSlotOneWindowCapPutFields (c.tapeA c.headA) true
  have outside (z : Int) (hz : z≠c.headA) : y.tapeA z=c.tapeA z := by rw [endExact]; simp [overwrite,hz]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,outside,grant⟩
  · refine ⟨?_,rfl,?_⟩
    · intro t ht
      have zero : t=0 := by omega
      subst t
      change c.state≠y.state
      rw [endExact]
      change c.state≠(1:Fin 2)
      rw [entry]
      decide
    · intro t ht
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨oa,ob⟩
      · change ownsA y.headA ∧ ownsB y.headB
        rw [endExact]
        exact ⟨oa,ob⟩
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · intro i hi
    by_cases near : i=0
    · subst i
      have addr : c.headA+Int.ofNat 0=c.headA := Int.add_zero _
      have yes : decide ((0:Nat)=0∨0=6*m)=true := decide_eq_true (Or.inl rfl)
      rw [addr,yes]
      rw [endExact]
      change texEpochSlotOneWindowCap (overwrite c.tapeA c.headA v c.headA)=true
      simpa [overwrite,v] using fields.1
    · have away : c.headA+Int.ofNat i≠c.headA := by
        change c.headA+(i:Int)≠c.headA
        omega
      rw [outside _ away,cap i hi]
      exact decide_eq_decide.mpr (by omega)
  · intro z
    by_cases here : z=c.headA
    · subst z
      rw [endExact]
      change stationarySlotOld (by decide : 0<2) (overwrite c.tapeA c.headA v c.headA)=stationarySlotOld (by decide : 0<2) (c.tapeA c.headA)
      simpa [overwrite,v] using fields.2
    · rw [outside z here]

end TwoTapes.Physical.Preparation
