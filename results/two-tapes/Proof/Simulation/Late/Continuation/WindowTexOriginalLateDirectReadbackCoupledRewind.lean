module
public import WindowTexOriginalActualCarrierLateDirectReadback
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- After whole record readback, the actual A slot low marker is
the stopping test for BOTH heads. No child scratch guide is consulted. -/
def texOriginalLateDirectCoupledRewind {a b : Nat} (low : Fin a → Bool) : Table 2 a b :=
  fun q x y =>
    if q=0 then
      if low x then ⟨1,x,y,.stay,.stay⟩ else ⟨0,x,y,.left,.left⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalLateDirectCoupledRewindMeasured {a b : Nat}
    (low : Fin a → Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (Aj C : Int) (w : Nat) (aHigh : c.headA=Aj+Int.ofNat w)
    (bHigh : c.headB=C+Int.ofNat w)
    (lows : ∀ i≤w,low (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop)
    (aLease : ∀ i≤w,ownsA (Aj+Int.ofNat i))
    (bLease : ∀ i≤w,ownsB (C+Int.ofNat i)) :
    let R := run (texOriginalLateDirectCoupledRewind low) c
    ∀ t≤w+1,(R t).state=(if t=w+1 then 1 else 0) ∧
      (R t).headA=Aj+Int.ofNat (w-t) ∧ (R t).headB=C+Int.ofNat (w-t) ∧
      (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧
      ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro R t cap
  have echo {v : Nat} (f : Int → Fin v) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  induction t with
  | zero =>
    refine ⟨?_,?_,?_,rfl,rfl,?_,?_⟩
    · change c.state=_
      simp [entry]
    · change c.headA=Aj+Int.ofNat (w-0)
      rw [Nat.sub_zero]
      exact aHigh
    · change c.headB=C+Int.ofNat (w-0)
      rw [Nat.sub_zero]
      exact bHigh
    · change ownsA c.headA
      rw [aHigh]
      exact aLease _ le_rfl
    · change ownsB c.headB
      rw [bHigh]
      exact bLease _ le_rfl
  | succ t ih =>
    have h : t≤w := by omega
    obtain ⟨mode,ha,hb,ta,tb,_,_⟩ := ih (by omega)
    have live : (R t).state=0 := by rw [mode,ite_eq_right (by omega)]
    have stop : w-t=0 ↔ t=w := by omega
    have tick : R (t+1)=
        ⟨if t+1=w+1 then 1 else 0,c.tapeA,c.tapeB,
          Aj+Int.ofNat (w-(t+1)),C+Int.ofNat (w-(t+1))⟩ := by
      change step (texOriginalLateDirectCoupledRewind low) (R t)=_
      unfold step
      dsimp only
      rw [live,ha,hb,ta,tb]
      have l := lows (w-t) (Nat.sub_le _ _)
      by_cases eq : t=w
      · have z : w-t=0 := stop.mpr eq
        have zn : w-(t+1)=0 := by omega
        have e : t+1=w+1 := by omega
        have observed : low (c.tapeA (Aj+Int.ofNat (w-t)))=true := l.trans (decide_eq_true z)
        have row : texOriginalLateDirectCoupledRewind low 0 (c.tapeA (Aj+Int.ofNat (w-t)))
            (c.tapeB (C+Int.ofNat (w-t)))=⟨1,c.tapeA (Aj+Int.ofNat (w-t)),c.tapeB (C+Int.ofNat (w-t)),.stay,.stay⟩ := by
          unfold texOriginalLateDirectCoupledRewind
          rw [ite_eq_left rfl,observed]
          exact ite_eq_left rfl
        rw [row,echo,echo,ite_eq_left e,z,zn]
        change (⟨1,c.tapeA,c.tapeB,Aj+0+0,C+0+0⟩ : Configuration 2 a b)=⟨1,c.tapeA,c.tapeB,Aj+0,C+0⟩
        simp only [Int.add_zero]
      · have nonzero : w-t≠0 := fun q=>eq (stop.mp q)
        have e : t+1≠w+1 := by omega
        have cast : Int.ofNat (w-(t+1))=Int.ofNat (w-t)-1 := by
          rw [show w-(t+1)=w-t-1 by omega]
          exact Int.ofNat_sub (by omega : 1≤w-t)
        have observed : low (c.tapeA (Aj+Int.ofNat (w-t)))=false := l.trans (decide_eq_false nonzero)
        have row : texOriginalLateDirectCoupledRewind low 0 (c.tapeA (Aj+Int.ofNat (w-t)))
            (c.tapeB (C+Int.ofNat (w-t)))=⟨0,c.tapeA (Aj+Int.ofNat (w-t)),c.tapeB (C+Int.ofNat (w-t)),.left,.left⟩ := by
          unfold texOriginalLateDirectCoupledRewind
          rw [ite_eq_left rfl,observed]
          exact ite_eq_right (by decide : false≠true)
        rw [row,echo,echo,ite_eq_right e]
        change (⟨0,c.tapeA,c.tapeB,Aj+Int.ofNat (w-t)+(-1),C+Int.ofNat (w-t)+(-1)⟩ : Configuration 2 a b)=
          ⟨0,c.tapeA,c.tapeB,Aj+Int.ofNat (w-(t+1)),C+Int.ofNat (w-(t+1))⟩
        have aStep : Aj+Int.ofNat (w-t)+(-1)=Aj+Int.ofNat (w-(t+1)) := by rw [cast]; omega
        have bStep : C+Int.ofNat (w-t)+(-1)=C+Int.ofNat (w-(t+1)) := by rw [cast]; omega
        rw [aStep,bStep]
    rw [tick]
    exact ⟨rfl,rfl,rfl,rfl,rfl,aLease _ (Nat.sub_le _ _),bLease _ (Nat.sub_le _ _)⟩

end TwoTapes.Physical.Preparation
