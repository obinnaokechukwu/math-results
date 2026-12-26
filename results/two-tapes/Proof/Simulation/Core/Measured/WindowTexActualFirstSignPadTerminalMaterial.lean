module
public import WindowTexActualMovingPadTwoTerminalsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Retag only the terminal to the ambient last control. All actual
live rows and their movement/write instructions are transported. -/
def texActualFirstSignPadTerminalModeMaterial {n N : Nat} (hn : 0<n) (bound : n≤N)
    (i : Fin n) : Fin N :=
  if i.val+1=n then ⟨N-1,by omega⟩ else ⟨i.val,by omega⟩

theorem texActualFirstSignPadTerminalModeInjectiveMaterial {n N : Nat} (hn : 0<n) (bound : n≤N) :
    Function.Injective (texActualFirstSignPadTerminalModeMaterial hn bound) := by
  intro i j eq
  have e:=congrArg Fin.val eq
  have bi:=i.isLt
  have bj:=j.isLt
  apply Fin.ext
  by_cases hi : i.val+1=n
  · by_cases hj : j.val+1=n
    · omega
    · simp only [texActualFirstSignPadTerminalModeMaterial,ite_eq_left hi,ite_eq_right hj] at e
      omega
  · by_cases hj : j.val+1=n
    · simp only [texActualFirstSignPadTerminalModeMaterial,ite_eq_right hi,ite_eq_left hj] at e
      omega
    · simp only [texActualFirstSignPadTerminalModeMaterial,ite_eq_right hi,ite_eq_right hj] at e
      exact e

def texActualFirstSignPadTerminalTableMaterial {n N a b : Nat} (hn : 0<n) (bound : n≤N)
    (raw : Table n a b) : Table N a b := fun i x y=>
  if h : i.val+1<n then
    let u:=raw ⟨i.val,by omega⟩ x y
    ⟨texActualFirstSignPadTerminalModeMaterial hn bound u.state,u.writeA,u.writeB,u.moveA,u.moveB⟩
  else ⟨i,x,y,.stay,.stay⟩

theorem texActualFirstSignPadTerminalLiveRowMaterial {n N a b : Nat} (hn : 0<n) (bound : n≤N)
    (raw : Table n a b) (i : Fin n) (live : i.val+1<n) (x : Fin a) (y : Fin b) :
    let u:=raw i x y
    texActualFirstSignPadTerminalTableMaterial hn bound raw (texActualFirstSignPadTerminalModeMaterial hn bound i) x y=
      ⟨texActualFirstSignPadTerminalModeMaterial hn bound u.state,u.writeA,u.writeB,u.moveA,u.moveB⟩ := by
  intro u
  have neq : i.val+1≠n := by omega
  have mode : texActualFirstSignPadTerminalModeMaterial hn bound i=⟨i.val,by have h:=i.isLt; omega⟩ := by
    unfold texActualFirstSignPadTerminalModeMaterial
    rw [ite_eq_right neq]
  rw [mode]
  unfold texActualFirstSignPadTerminalTableMaterial
  rw [dite_eq_left live]

theorem texActualFirstSignPadTerminalReplayMaterial {n N a b : Nat} (hn : 0<n) (bound : n≤N)
    (raw : Table n a b) (c : Configuration n a b) (paid : Nat)
    (early : ∀ t<paid,(run raw c t).state.val+1<n) :
    let mode:=texActualFirstSignPadTerminalModeMaterial hn bound
    let T:=texActualFirstSignPadTerminalTableMaterial hn bound raw
    let embed:=fun v : Configuration n a b=>
      (⟨mode v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration N a b)
    ∀ t≤paid,run T (embed c) t=embed (run raw c t) := by
  exact texActualMovingMappedBankReplayMaterial raw (texActualFirstSignPadTerminalTableMaterial hn bound raw)
    (texActualFirstSignPadTerminalModeMaterial hn bound) (fun i=>i.val+1<n)
    (fun i live x y=>texActualFirstSignPadTerminalLiveRowMaterial hn bound raw i live x y) c paid early

end TwoTapes.Physical.Preparation
