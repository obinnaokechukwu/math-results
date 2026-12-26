module
public import WindowUnaryConsumedRows

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- First s actual rows of the unary scheduler, entering the real rewind
mode only after overwriting every dirty consumed bit in the header.
No distant end cell is read. -/
theorem unaryCountLiteralClear {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) (s : Nat) (c : Configuration 21 a b)
    (positive : 0<s) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s) :
    let R := run (unaryCountTable U ab ba) c
    ∀ t≤s, let x := R t
    x.state=(if t=s then unaryCountRewindMode s else unaryCountClearMode t) ∧
    x.headA=c.headA ∧
    x.headB=unaryCountAddress c.headB (min t (s-1)) ∧
    x.tapeA=c.tapeA ∧
    (∀ z : Int, U.keepB (x.tapeB z)=U.keepB (c.tapeB z)) ∧
    (∀ j<t, x.tapeB (unaryCountAddress c.headB j)=
      U.putCount (c.tapeB (unaryCountAddress c.headB j)) false) ∧
    (∀ z : Int, (∀ j<t, z≠unaryCountAddress c.headB j) → x.tapeB z=c.tapeB z) := by
  intro R t limit
  let B (j : Nat) := unaryCountAddress c.headB j
  let T := unaryCountTable U ab ba
  have distinct {j i : Nat} (same : B j=B i) : j=i := by
    change c.headB+(j : Int)=c.headB+(i : Int) at same
    omega
  have next (i : Nat) : B (i+1)=B i+1 := by
    change c.headB+((i+1 : Nat) : Int)=c.headB+(i : Int)+1
    simp only [Int.natCast_add]
    omega
  have hold {n : Nat} (w : Int → Fin n) (z : Int) :
      overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  induction t with
  | zero =>
    refine ⟨?_,rfl,?_,rfl,fun _ => rfl,?_,fun _ _ => rfl⟩
    · simpa [R,run,show (0 : Nat)≠s by omega,unaryCountClearMode] using entry
    · simp [R,run,unaryCountAddress]
    · intro j hj
      omega
  | succ t ih =>
    have inside : t<s := by omega
    obtain ⟨phase,a,b,held,kept,cleared,outside⟩ := ih (Nat.le_of_lt inside)
    let x := R t
    let y := R (t+1)
    have mode : x.state=unaryCountClearMode t := by
      simpa only [ite_eq_right (Nat.ne_of_lt inside)] using phase
    have hB : x.headB=B t := by
      simpa only [Nat.min_eq_left (show t≤s-1 by omega)] using b
    have raw : x.tapeB (B t)=c.tapeB (B t) := by
      apply outside
      intro i hi eq
      have h := distinct eq
      omega
    have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨(if t+1=s then unaryCountRewindMode s else unaryCountClearMode (t+1)),
          x.tapeA x.headA,U.putCount (c.tapeB (B t)) false,.stay,
          (if t+1=s then .stay else .right)⟩ := by
      rw [mode,hB,raw]
      have h := header t inside
      exact unaryCountClearRow U ab ba _ _ h.1 t s h.2.2
    have motion : B t+(if t+1=s then Motion.stay else .right).delta=B (min (t+1) (s-1)) := by
      by_cases reached : t+1=s
      · have minHere : min (t+1) (s-1)=t := by omega
        rw [ite_eq_left reached,minHere]
        simp [Motion.delta]
      · have minHere : min (t+1) (s-1)=t+1 := Nat.min_eq_left (by omega)
        simp [reached,minHere,Motion.delta,next]
    have ht : y=⟨(if t+1=s then unaryCountRewindMode s else unaryCountClearMode (t+1)),
        c.tapeA,overwrite x.tapeB (B t) (U.putCount (c.tapeB (B t)) false),
        c.headA,B (min (t+1) (s-1))⟩ := by
      change step T x=_
      unfold step
      dsimp only
      rw [row]
      rw [hold,held,show x.headA+Motion.stay.delta=c.headA by simpa [Motion.delta] using a,hB,motion]
    have physical : R (t+1)=
        ⟨(if t+1=s then unaryCountRewindMode s else unaryCountClearMode (t+1)),
          c.tapeA,overwrite x.tapeB (B t) (U.putCount (c.tapeB (B t)) false),
          c.headA,B (min (t+1) (s-1))⟩ := ht
    have wrote : (R (t+1)).tapeB=overwrite x.tapeB (B t) (U.putCount (c.tapeB (B t)) false) :=
      congrArg Configuration.tapeB physical
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [physical]
    · rw [physical]
    · rw [physical]
    · rw [physical]
    · intro z
      rw [wrote]
      by_cases hz : z=B t
      · rw [hz]
        simp [overwrite,U.countKeep]
      · rw [show overwrite x.tapeB (B t) (U.putCount (c.tapeB (B t)) false) z=x.tapeB z
          by simp [overwrite,hz]]
        exact kept z
    · intro j hj
      rw [wrote]
      change overwrite x.tapeB (B t) (U.putCount (c.tapeB (B t)) false) (B j)=_
      by_cases atThis : j=t
      · subst j
        change overwrite x.tapeB (B t) (U.putCount (c.tapeB (B t)) false) (B t)=
          U.putCount (c.tapeB (B t)) false
        simp [overwrite]
      · have ne : B j≠B t := fun h => atThis (distinct h)
        rw [show overwrite x.tapeB (B t) (U.putCount (c.tapeB (B t)) false) (B j)=x.tapeB (B j)
          by simp [overwrite,ne]]
        exact cleared j (by omega)
    · intro z hz
      rw [wrote]
      have untouched : z≠B t := hz t (by omega)
      rw [show overwrite x.tapeB (B t) (U.putCount (c.tapeB (B t)) false) z=x.tapeB z
        by simp [overwrite,untouched]]
      exact outside z (fun j hj => hz j (by omega))

end TwoTapes.Physical.Preparation
