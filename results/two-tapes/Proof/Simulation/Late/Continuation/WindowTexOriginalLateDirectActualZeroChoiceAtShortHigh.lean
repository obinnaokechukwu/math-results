module
public import WindowTexOriginalLateDirectResetActuallyReauthorsRecordEndpoint
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- One paid finite controller observation at the actual parent short
high. The original physical ruler marks both low and high exactly
when m=1. No child header, stale donor or exponent is read. -/
def texOriginalLateDirectZeroChoice {a b : Nat} (low : Fin b → Bool) : Table 3 a b :=
  fun q x y =>
    if q=0 then ⟨if low y then 1 else 2,x,y,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalLateDirectActualZeroChoiceAtShortHigh {a b : Nat}
    (low : Fin b → Bool) (c : Configuration 3 a b)
    (B0 Bc : Int) (m e : Nat) (scale : m=2^e)
    (pos : 0<m) (entry : c.state=0)
    (atHigh : c.headB=Bc-2) (align : B0+Int.ofNat (m-1)=Bc-2)
    (chart : ∀ i<m,low (c.tapeB (B0+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop) (aLease : ownsA c.headA) (bLease : ownsB (Bc-2)) :
    run (texOriginalLateDirectZeroChoice low) c 1=
      ⟨if e=0 then 1 else 2,c.tapeA,c.tapeB,c.headA,c.headB⟩ ∧
    ∀ t≤1,ownsA (run (texOriginalLateDirectZeroChoice low) c t).headA ∧
      ownsB (run (texOriginalLateDirectZeroChoice low) c t).headB := by
  have one : m-1=0 ↔ e=0 := by
    constructor
    · intro h
      by_contra epos
      have two : 2≤m := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero epos
        rw [scale,pow_succ]
        have p : 0<2^k := Nat.pow_pos (by decide)
        omega
      omega
    · intro h
      rw [h,pow_zero] at scale
      omega
  have physical : low (c.tapeB c.headB)=decide (e=0) := by
    rw [atHigh,←align,chart _ (Nat.sub_lt pos (by decide))]
    exact decide_eq_decide.mpr one
  have echo {v : Nat} (f : Int → Fin v) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have hit : run (texOriginalLateDirectZeroChoice low) c 1=
      ⟨if e=0 then 1 else 2,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    change step (texOriginalLateDirectZeroChoice low) c=_
    unfold step
    dsimp only
    rw [entry]
    simp [texOriginalLateDirectZeroChoice,physical,echo,Motion.delta]
  refine ⟨hit,?_⟩
  intro t cap
  rcases (show t=0∨t=1 by omega) with rfl|rfl
  · change ownsA c.headA ∧ ownsB c.headB
    rw [atHigh]
    exact ⟨aLease,bLease⟩
  · rw [hit]
    exact ⟨aLease,atHigh.symm ▸ bLease⟩

end TwoTapes.Physical.Preparation
