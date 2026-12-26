module
public import TwoTapes.Physical
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Concrete two-mode simultaneous record rewind. The actual scanned A
low marker controls both left moves; the final marker executes one
stationary paid row. No data or guide bit is altered. -/
def texActualCoupledRecordRewindMaterial {a b : Nat}
    (low : Fin a → Bool) : Table 2 a b :=
  fun q x y =>
    if q = 0 then
      if low x then ⟨1,x,y,.stay,.stay⟩ else ⟨0,x,y,.left,.left⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Actual all-prefix trace of the physical rewind from the reached high
endpoint. The slot chart is tested at the real scanned location each
tick, and the final low confirmation is included in the cost. -/
theorem texActualCoupledRecordRewindMeasuredMaterial {a b : Nat}
    (low : Fin a → Bool) (c : Configuration 2 a b) (start : c.state = 0)
    (Aj C : Int) (w : Nat)
    (ha : c.headA = Aj + Int.ofNat w) (hb : c.headB = C + Int.ofNat w)
    (lows : ∀ i ≤ w, low (c.tapeA (Aj + Int.ofNat i)) = decide (i = 0))
    (ownsA ownsB : Int → Prop)
    (aLease : ∀ i ≤ w, ownsA (Aj + Int.ofNat i))
    (bLease : ∀ i ≤ w, ownsB (C + Int.ofNat i)) :
    let R := run (texActualCoupledRecordRewindMaterial low) c
    ∀ t ≤ w+1,
      (R t).state = (if t = w+1 then (1 : Fin 2) else 0) ∧
      (R t).headA = Aj+Int.ofNat (w-t) ∧
      (R t).headB = C+Int.ofNat (w-t) ∧
      (R t).tapeA = c.tapeA ∧ (R t).tapeB = c.tapeB ∧
      ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro R
  let T := texActualCoupledRecordRewindMaterial (b:=b) low
  have echo {n : Nat} (f : Int → Fin n) (z : Int) : overwrite f z (f z) = f := by
    funext x
    by_cases h : x = z
    · subst x
      simp [overwrite]
    · simp [overwrite,h]
  have frames (t : Nat) (cap : t ≤ w+1) :
      R t = ⟨if t = w+1 then 1 else 0,c.tapeA,c.tapeB,
        Aj+Int.ofNat (w-t),C+Int.ofNat (w-t)⟩ := by
    induction t with
    | zero =>
      change c = _
      have nz : (0 : Nat) ≠ w+1 := by omega
      rw [ite_eq_right nz,Nat.sub_zero,←ha,←hb,←start]
    | succ t ih =>
      have prior : t < w+1 := by omega
      have prev : R t = ⟨0,c.tapeA,c.tapeB,
          Aj+Int.ofNat (w-t),C+Int.ofNat (w-t)⟩ := by
        rw [ih (Nat.le_of_lt prior),ite_eq_right (Nat.ne_of_lt prior)]
      have scan := lows (w-t) (Nat.sub_le w t)
      change step T (R t) = _
      rw [prev]
      let X := c.tapeA (Aj+Int.ofNat (w-t))
      let Y := c.tapeB (C+Int.ofNat (w-t))
      by_cases atLow : w-t=0
      · have finished : t+1=w+1 := by omega
        have nextZero : w-(t+1)=0 := by omega
        have here : low X = true := by
          change low (c.tapeA (Aj+Int.ofNat (w-t))) = true
          rw [scan,decide_eq_true_eq]
          exact atLow
        have row : T 0 X Y = ⟨1,X,Y,.stay,.stay⟩ := by
          change (if low X then (⟨1,X,Y,.stay,.stay⟩ : Instruction 2 a b)
            else ⟨0,X,Y,.left,.left⟩) = _
          exact ite_eq_left here
        have sameOffset : Int.ofNat (w-t) = Int.ofNat (w-(t+1)) := by
          rw [atLow,nextZero]
        unfold step
        dsimp only
        change (⟨(T 0 X Y).state,overwrite c.tapeA (Aj+Int.ofNat (w-t)) (T 0 X Y).writeA,
          overwrite c.tapeB (C+Int.ofNat (w-t)) (T 0 X Y).writeB,
          Aj+Int.ofNat (w-t)+(T 0 X Y).moveA.delta,
          C+Int.ofNat (w-t)+(T 0 X Y).moveB.delta⟩ : Configuration 2 a b) = _
        rw [row]
        change (⟨1,overwrite c.tapeA (Aj+Int.ofNat (w-t)) X,
          overwrite c.tapeB (C+Int.ofNat (w-t)) Y,
          Aj+Int.ofNat (w-t)+0,C+Int.ofNat (w-t)+0⟩ : Configuration 2 a b) = _
        rw [show overwrite c.tapeA (Aj+Int.ofNat (w-t)) X = c.tapeA from echo _ _,
          show overwrite c.tapeB (C+Int.ofNat (w-t)) Y = c.tapeB from echo _ _]
        simp only [Int.add_zero,ite_eq_left finished,sameOffset]
      · have notDone : t+1≠w+1 := by omega
        have here : low X = false := by
          change low (c.tapeA (Aj+Int.ofNat (w-t))) = false
          rw [scan,decide_eq_false_iff_not]
          exact atLow
        have row : T 0 X Y = ⟨0,X,Y,.left,.left⟩ := by
          change (if low X then (⟨1,X,Y,.stay,.stay⟩ : Instruction 2 a b)
            else ⟨0,X,Y,.left,.left⟩) = _
          exact ite_eq_right (fun h => Bool.noConfusion (here.symm.trans h))
        have decrement : w-t = (w-(t+1))+1 := by omega
        have castStep : Int.ofNat (w-t) = Int.ofNat (w-(t+1)) + 1 :=
          (congrArg Int.ofNat decrement).trans (Int.natCast_add _ 1)
        have nextA : Aj+Int.ofNat (w-t)+(-1) = Aj+Int.ofNat (w-(t+1)) := by rw [castStep]; omega
        have nextB : C+Int.ofNat (w-t)+(-1) = C+Int.ofNat (w-(t+1)) := by rw [castStep]; omega
        unfold step
        dsimp only
        change (⟨(T 0 X Y).state,overwrite c.tapeA (Aj+Int.ofNat (w-t)) (T 0 X Y).writeA,
          overwrite c.tapeB (C+Int.ofNat (w-t)) (T 0 X Y).writeB,
          Aj+Int.ofNat (w-t)+(T 0 X Y).moveA.delta,
          C+Int.ofNat (w-t)+(T 0 X Y).moveB.delta⟩ : Configuration 2 a b) = _
        rw [row]
        change (⟨0,overwrite c.tapeA (Aj+Int.ofNat (w-t)) X,
          overwrite c.tapeB (C+Int.ofNat (w-t)) Y,
          Aj+Int.ofNat (w-t)+(-1),C+Int.ofNat (w-t)+(-1)⟩ : Configuration 2 a b) = _
        rw [show overwrite c.tapeA (Aj+Int.ofNat (w-t)) X = c.tapeA from echo _ _,
          show overwrite c.tapeB (C+Int.ofNat (w-t)) Y = c.tapeB from echo _ _]
        rw [nextA,nextB,ite_eq_right notDone]
  intro t cap
  rw [frames t cap]
  exact ⟨rfl,rfl,rfl,rfl,rfl,aLease _ (Nat.sub_le _ _),bLease _ (Nat.sub_le _ _)⟩

end TwoTapes.Physical.Preparation
