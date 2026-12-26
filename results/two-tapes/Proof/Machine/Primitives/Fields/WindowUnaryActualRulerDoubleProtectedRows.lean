module
public import WindowUnaryRulerDoubleCore
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The literal six-state ruler double always echoes its A word
and retains the codec's protected B word. -/
theorem rulerDoubleTableProtectedRows {a b p : Nat}
    (D : RulerDoubleCodec a b p) (q : Fin 6) (x : Fin a) (y : Fin b) :
    let r:=rulerDoubleTable D q x y
    r.writeA=x ∧ D.keptB r.writeB=D.keptB y := by
  have qlt:=q.isLt
  have h : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 ∨ q.val=4 ∨ q.val=5 := by omega
  rcases h with h|h|h|h|h|h
  · by_cases top : D.highA x=true
    · simp [rulerDoubleTable,h,top,D.outKept]
    · simp [rulerDoubleTable,h,top,D.outKept]
  · simp [rulerDoubleTable,h]
  · by_cases low : D.lowA x=true
    · simp [rulerDoubleTable,h,low]
    · simp [rulerDoubleTable,h,low]
  · by_cases top : D.highA x=true
    · simp [rulerDoubleTable,h,top,D.outKept]
    · simp [rulerDoubleTable,h,top,D.outKept]
  · by_cases low : D.lowA x=true ∧ D.lowB y=true
    · simp [rulerDoubleTable,h,low]
    · simp [rulerDoubleTable,h,low]
  · simp [rulerDoubleTable,h]

end TwoTapes.Physical.Preparation
