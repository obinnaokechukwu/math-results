module
public import WindowTexActualMeasuredFrameOrderedSlotFoldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Construct only reached successors, one at a time. The fill datum
and the initial configuration are ghost values outside the attained
prefix, never premises for later executions. -/
theorem texActualCausalReachedSlotPathMaterial {X D : Type} (slots : Nat)
    (initial : X) (fill : D) (I : Nat→X→Prop) (E : Nat→X→X→D→Prop)
    (base : I 0 initial)
    (step : ∀ j,j<slots→∀ x,I j x→∃ y d,E j x y d∧I (j+1) y) :
    ∀ n≤slots,∃ (path : Nat→X) (data : Nat→D),
      path 0=initial ∧ I n (path n) ∧
      (∀ j<n,E j (path j) (path (j+1)) (data j)) := by
  intro n
  induction n with
  | zero =>
    intro _bound
    exact ⟨fun _=>initial,fun _=>fill,rfl,base,fun j h=>False.elim (Nat.not_lt_zero j h)⟩
  | succ n ih =>
    intro bound
    have live : n<slots := by omega
    obtain ⟨path,data,origin,inv,old⟩:=ih (Nat.le_of_lt live)
    obtain ⟨y,d,edge,nextInv⟩:=step n live (path n) inv
    let path' : Nat→X:=fun j=>if j=n+1 then y else path j
    let data' : Nat→D:=fun j=>if j=n then d else data j
    have prevPath (j : Nat) (h : j≤n) : path' j=path j := by
      exact ite_eq_right (by omega)
    have prevData (j : Nat) (h : j<n) : data' j=data j := by
      exact ite_eq_right (by omega)
    have lastPath : path' (n+1)=y := ite_eq_left rfl
    have lastData : data' n=d := ite_eq_left rfl
    refine ⟨path',data',?_,?_,?_⟩
    · rw [prevPath 0 (Nat.zero_le n),origin]
    · rw [lastPath]
      exact nextInv
    · intro j hj
      by_cases same : j=n
      · subst j
        rw [prevPath n le_rfl,lastPath,lastData]
        exact edge
      · have early : j<n := by omega
        rw [prevPath j early.le,prevPath (j+1) (by omega),prevData j early]
        exact old j early

end TwoTapes.Physical.Preparation
