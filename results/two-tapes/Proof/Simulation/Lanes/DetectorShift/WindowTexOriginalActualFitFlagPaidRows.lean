module
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The existing independent external A endpoint is used at the
current slot low after that slot's actual child/reset. It is not
the logical mark in the staged payload or an ancestor tagged-last.
At this phase a true flag means first nonemitted; an emitted
empty prefix still writes false. The finite pass/fail/last modes
are the actual result modes of the comparison and runtime last
counter, not externally supplied per-position booleans. -/
def texOriginalActualFitFlagRows {q a b : Nat}
    (old : Table q (2*a) b) (pass fail last shift writeback : Fin q) :
    Table q (2*a) b :=
  fun q x y=>if q=pass then
    ⟨shift,stationarySlotWord (0:Fin 2) (stationarySlotOld (by decide : 0<2) x),y,.stay,.stay⟩
  else if q=fail ∨ q=last then
    ⟨writeback,stationarySlotWord (1:Fin 2) (stationarySlotOld (by decide : 0<2) x),y,.stay,.stay⟩
  else old q x y

theorem texOriginalActualFitFlagRowOther {q a b : Nat}
    (old : Table q (2*a) b) (pass fail last shift writeback : Fin q)
    (q0 : Fin q) (x : Fin (2*a)) (y : Fin b)
    (p : q0≠pass) (f : q0≠fail) (l : q0≠last) :
    texOriginalActualFitFlagRows old pass fail last shift writeback q0 x y=old q0 x y := by
  unfold texOriginalActualFitFlagRows
  rw [ite_eq_right p,ite_eq_right (not_or_intro f l)]

/-- Actual flag-writing producing row. On a physically attained
comparison/last mode, its one paid tick writes the independent
physical flag at the real slot low and retains all previous
physical words outside that single A cell. -/
theorem texOriginalActualFitFlagPaidRow {q a b : Nat}
    (old : Table q (2*a) b) (pass fail last shift writeback : Fin q)
    (c : Configuration q (2*a) b) (Aj : Int) (atA : c.headA=Aj)
    (caseMode : c.state=pass ∨ c.state=fail ∨ c.state=last)
    (ownsA ownsB writesA : Int→Prop) (lease : ownsA Aj ∧ writesA Aj) (park : ownsB c.headB) :
    let T := texOriginalActualFitFlagRows old pass fail last shift writeback
    let out := run T c 1
    let emitted := decide (c.state=pass)
    out.state=(if emitted then shift else writeback) ∧ out.headA=Aj ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    stationarySlotPayload (by decide : 0<2) (out.tapeA Aj)=(if emitted then (0:Fin 2) else 1) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (out.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,z≠Aj → out.tapeA z=c.tapeA z) ∧
    (∀ t≤1,ownsA (run T c t).headA ∧ ownsB (run T c t).headB) := by
  intro T out emitted
  have echo {d : Nat} (tape : Int→Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  let bit : Fin 2 := if emitted then 0 else 1
  let word := stationarySlotWord bit (stationarySlotOld (by decide : 0<2) (c.tapeA Aj))
  have actual : out=⟨if emitted then shift else writeback,overwrite c.tapeA Aj word,c.tapeB,Aj,c.headB⟩ := by
    change step T c=_
    unfold step
    dsimp only [T,texOriginalActualFitFlagRows]
    rw [atA]
    by_cases passed : c.state=pass
    · have emittedTrue : emitted=true := decide_eq_true passed
      rw [ite_eq_left passed]
      simp [emittedTrue,bit,word,Motion.delta,echo]
    · have stopped : c.state=fail ∨ c.state=last := caseMode.resolve_left passed
      have emittedFalse : emitted=false := decide_eq_false passed
      rw [ite_eq_right passed,ite_eq_left stopped]
      simp [emittedFalse,bit,word,Motion.delta,echo]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual]
  · rw [actual]
  · rw [actual]
  · rw [actual]
  · rw [actual]
    change stationarySlotPayload (by decide : 0<2) (overwrite c.tapeA Aj word Aj)=bit
    rw [overwrite,ite_eq_left rfl]
    exact stationarySlotPayload_word (by decide) _ _
  · intro z
    rw [actual]
    change stationarySlotOld (by decide : 0<2) (overwrite c.tapeA Aj word z)=_
    by_cases eq : z=Aj
    · subst z
      rw [overwrite,ite_eq_left rfl]
      exact stationarySlotOld_word (by decide) _ _
    · rw [overwrite,ite_eq_right eq]
  · intro z ne
    rw [actual]
    change overwrite c.tapeA Aj word z=_
    rw [overwrite,ite_eq_right ne]
  · intro t ht
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
    · exact ⟨atA.symm ▸ lease.1,park⟩
    · change ownsA out.headA ∧ ownsB out.headB
      rw [actual]
      exact ⟨lease.1,park⟩

/-- The first-nonemitted predicate needed by the physical writeback
and failed suffix scan is exactly the authored runtime bit at slot
lows. Actual per-slot confinement carries all earlier false bits
through the next reached child's overwrites. -/
def TexOriginalActualEmittedSlotPrefix {q a b : Nat}
    (A1 : Int) (width j : Nat) (c : Configuration q (2*a) b) : Prop :=
  ∀ i<j,stationarySlotPayload (by decide : 0<2) (c.tapeA (A1+Int.ofNat (i*width)))=0

theorem texOriginalActualEmittedSlotPrefixAfterRealFlag {q a b : Nat}
    (A1 : Int) (width j : Nat) (wp : 0<width)
    (before after : Configuration q (2*a) b)
    (prior : TexOriginalActualEmittedSlotPrefix A1 width j before)
    (outside : ∀ z,z≠A1+Int.ofNat (j*width)→after.tapeA z=before.tapeA z)
    (emitted : Bool)
    (actual : stationarySlotPayload (by decide : 0<2) (after.tapeA (A1+Int.ofNat (j*width)))=
      (if emitted then (0:Fin 2) else 1)) :
    TexOriginalActualEmittedSlotPrefix A1 width j after ∧
    (emitted=true→TexOriginalActualEmittedSlotPrefix A1 width (j+1) after) ∧
    (emitted=false→∀ i≤j,stationarySlotPayload (by decide : 0<2) (after.tapeA (A1+Int.ofNat (i*width)))=
      (if i=j then (1:Fin 2) else 0)) := by
  have held : TexOriginalActualEmittedSlotPrefix A1 width j after := by
    intro i hi
    have lt : i*width<j*width := Nat.mul_lt_mul_of_pos_right hi wp
    have sep : A1+Int.ofNat (i*width)≠A1+Int.ofNat (j*width) := by
      have h : Int.ofNat (i*width)<Int.ofNat (j*width) := Int.ofNat_lt.mpr lt
      omega
    rw [outside _ sep]
    exact prior i hi
  refine ⟨held,?_,?_⟩
  · intro trueFlag i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact held i lt
    · subst i
      simpa [trueFlag] using actual
  · intro falseFlag i hi
    rcases lt_or_eq_of_le hi with lt|eq
    · rw [ite_eq_right (Nat.ne_of_lt lt)]
      exact held i lt
    · subst i
      simpa [falseFlag] using actual

end TwoTapes.Physical.Preparation
