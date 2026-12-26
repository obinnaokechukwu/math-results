module
public import WindowTexFixedKSlotNavigationMeasuredSlot
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalDirectFinishFreshRecordHigh {a b : Nat} (writeLast : Fin a → Fin a) : Table 3 a b :=
  fun q x y =>
    if q=0 then ⟨1,x,y,.right,.stay⟩ else
    if q=1 then ⟨2,writeLast x,y,.stay,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

/-- When unknown stale last bits cannot be trusted, use four genuine
short-ruler passes to clear the selected A record field, preserving the
old allocation/lane projection. The fourth pass stops at 4m−1; pay the
one actual move right and one write at 4m. No pre-cleared field premise. -/
theorem texOriginalDirectActuallyClearsAndAuthorsRecordHigh {a b raw : Nat}
    (clear mark : Fin a → Fin a) (read : Fin a → Bool) (old : Fin a → Fin raw)
    (clearRead : ∀ w,read (clear w)=false) (markRead : ∀ w,read (mark w)=true)
    (clearOld : ∀ w,old (clear w)=old w) (markOld : ∀ w,old (mark w)=old w)
    (lo hi : Fin b → Bool) (c : Configuration 5 a b)
    (B0 : Int) (m : Nat) (pos : 0<m) (start : c.state=0)
    (atB : c.headB=texSlotKNavAnchor B0 m 0)
    (ruler : ∀ i<m, let w := c.tapeB (B0+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB recordGrant : Int → Prop)
    (slot : ∀ i≤4*m, ownsA (c.headA+Int.ofNat i) ∧ recordGrant (c.headA+Int.ofNat i))
    (short : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    let bank := texSlotKNavTable 4 (fun x _ _=>clear x) lo hi
    let finish := texOriginalDirectFinishFreshRecordHigh (b:=b) mark
    let T := phaseSpliceTable bank finish (4 : Fin 5) (0 : Fin 3)
    let R := run T (phaseSpliceOldCfg 3 c)
    let y := R (4*m+2)
    (∀ t<4*m+2,(R t).state≠phaseSpliceNewMode 5 (2 : Fin 3)) ∧
    y.state=phaseSpliceNewMode 5 (2 : Fin 3) ∧
    y.headA=c.headA+Int.ofNat (4*m) ∧ y.headB=texSlotKNavAnchor B0 m 4 ∧
    y.tapeB=c.tapeB ∧
    (∀ i≤4*m,read (y.tapeA (c.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,old (y.tapeA z)=old (c.tapeA z)) ∧
    (∀ z,y.tapeA z≠c.tapeA z → recordGrant z) ∧
    ∀ t≤4*m+2,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro bank finish T R y
  let w := run bank c (4*m)
  obtain ⟨_,early,at4,headA,headB,frames,paint,kept,exterior⟩ :=
    texSlotKNavMeasuredSlot (K:=4) (fun x _ _=>clear x) lo hi old
      (fun x _ _=>clearOld x) c B0 m (by decide) pos start atB ruler
      ownsA ownsB recordGrant (fun i h=>slot i (Nat.le_of_lt h)) short
  have gate : w.state=(4 : Fin 5) := Fin.ext at4
  have before (t : Nat) (cap : t<4*m) : (run bank c t).state≠(4 : Fin 5) :=
    fun z=>early t cap (congrArg Fin.val z)
  obtain ⟨pre,after⟩ := runPhaseSpliceAtFirst bank finish (4 : Fin 5) (0 : Fin 3) c
    (4*m) gate before
  let x := phaseSpliceView (0 : Fin 3) w
  let H := c.headA+Int.ofNat (4*m)
  let v : Configuration 3 a b := ⟨1,w.tapeA,w.tapeB,H,w.headB⟩
  have echo {n : Nat} (f : Int → Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext l
    by_cases h : l=z <;> simp [overwrite,h]
  have edge : w.headA+1=H := by
    have p : 0<4*m := Nat.mul_pos (by decide) pos
    change w.headA=c.headA+Int.ofNat (4*m-1) at headA
    change w.headA+1=c.headA+Int.ofNat (4*m)
    rw [headA]
    have nonneg : (4*m-1)+1=4*m := by omega
    have castSum : Int.ofNat (4*m-1)+1=Int.ofNat (4*m) :=
      (Int.natCast_add_one (4*m-1)).symm.trans (congrArg Int.ofNat nonneg)
    calc
      c.headA+Int.ofNat (4*m-1)+1=c.headA+(Int.ofNat (4*m-1)+1) := Int.add_assoc _ _ _
      _=c.headA+Int.ofNat (4*m) := congrArg (fun z : Int=>c.headA+z) castSum
  have row1 : run finish x 1=v := by
    change step finish x=_
    unfold step
    change (⟨1,overwrite w.tapeA w.headA (w.tapeA w.headA),
      overwrite w.tapeB w.headB (w.tapeB w.headB),w.headA+1,w.headB+0⟩ : Configuration 3 a b)=_
    rw [echo,echo,edge,Int.add_zero]
  have row2 : run finish x 2=⟨2,overwrite w.tapeA H (mark (w.tapeA H)),w.tapeB,H,w.headB⟩ := by
    change step finish (run finish x 1)=_
    rw [row1]
    unfold step
    change (⟨2,overwrite w.tapeA H (mark (w.tapeA H)),
      overwrite w.tapeB w.headB (w.tapeB w.headB),H+0,w.headB+0⟩ : Configuration 3 a b)=_
    rw [echo,Int.add_zero,Int.add_zero]
  have mid : R (4*m+1)=phaseSpliceNewCfg 5 v := (after 0).trans (congrArg (phaseSpliceNewCfg 5) row1)
  have final : y=⟨phaseSpliceNewMode 5 (2 : Fin 3),overwrite w.tapeA H (mark (w.tapeA H)),
      w.tapeB,H,w.headB⟩ := (after 1).trans (congrArg (phaseSpliceNewCfg 5) row2)
  have visit (t : Nat) (cap : t≤4*m+2) : ownsA (R t).headA ∧ ownsB (R t).headB := by
    by_cases h : t≤4*m
    · have same : R t=phaseSpliceOldCfg 3 (run bank c t) := pre t h
      rw [same]
      exact (frames t h).2
    · have atH : ownsA H := (slot (4*m) (Nat.le_refl _)).1
      have atHB : ownsB w.headB := (frames (4*m) (Nat.le_refl _)).2.2
      have casesT : t=4*m+1 ∨ t=4*m+2 := by omega
      rcases casesT with rfl | rfl
      · rw [mid]
        exact ⟨atH,atHB⟩
      · change ownsA y.headA ∧ ownsB y.headB
        rw [final]
        exact ⟨atH,atHB⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,visit⟩
  · intro t cap h
    by_cases before : t≤4*m
    · have same : R t=phaseSpliceOldCfg 3 (run bank c t) := pre t before
      rw [same] at h
      have val := congrArg Fin.val h
      change (run bank c t).state.val=5+2 at val
      have limit := (run bank c t).state.isLt
      omega
    · have eq : t=4*m+1 := by omega
      rw [eq,mid] at h
      exact (by decide : phaseSpliceNewMode 5 (1 : Fin 3)≠phaseSpliceNewMode 5 2) h
  · exact congrArg Configuration.state final
  · exact congrArg Configuration.headA final
  · exact (congrArg Configuration.headB final).trans headB
  · exact (congrArg Configuration.tapeB final).trans (frames _ (Nat.le_refl _)).1
  · intro i cap
    rw [final]
    by_cases eq : i=4*m
    · subst i
      change read (overwrite w.tapeA H (mark (w.tapeA H)) H)=decide (4*m=4*m)
      rw [overwrite,ite_eq_left rfl,decide_eq_true rfl]
      exact markRead _
    · have address : c.headA+Int.ofNat i≠H := by dsimp [H]; omega
      change read (overwrite w.tapeA H (mark (w.tapeA H)) (c.headA+Int.ofNat i))=decide (i=4*m)
      rw [overwrite,ite_eq_right address,decide_eq_false eq]
      have wrote := paint i (by omega : i<4*m)
      change w.tapeA (c.headA+Int.ofNat i)=clear (c.tapeA (c.headA+Int.ofNat i)) at wrote
      rw [wrote]
      exact clearRead _
  · intro z
    rw [final]
    change old (overwrite w.tapeA H (mark (w.tapeA H)) z)=old (c.tapeA z)
    by_cases here : z=H
    · subst z
      rw [overwrite,ite_eq_left rfl,markOld]
      exact kept H
    · rw [overwrite,ite_eq_right here]
      exact kept z
  · intro z changed
    rw [final] at changed
    change overwrite w.tapeA H (mark (w.tapeA H)) z≠c.tapeA z at changed
    by_cases zone : ∃ i≤4*m,z=c.headA+Int.ofNat i
    · obtain ⟨i,cap,rfl⟩ := zone
      exact (slot i cap).2
    · have here : z≠H := fun eq=>zone ⟨4*m,Nat.le_refl _,eq⟩
      rw [overwrite,ite_eq_right here] at changed
      exact False.elim (changed (exterior z (fun i cap eq=>zone ⟨i,Nat.le_of_lt cap,eq⟩)))

end TwoTapes.Physical.Preparation
