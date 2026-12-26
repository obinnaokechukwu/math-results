module
public import WindowTexOriginalOwnedSlotCounterAdvanceRows

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact read-only return from the genuine high end of the counter.
The overflow Boolean changes only configuration state; both full tapes
and all ownership are preserved. -/
theorem texSlotCounterAdvanceMeasuredReverse {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (c : Configuration 6 a b)
    (low : Int) (u : Nat) (positive : 0<u) (overflow : Bool)
    (start : c.state=(if overflow then 3 else 2))
    (atHigh : c.headB=low+Int.ofNat (u-1))
    (ownsA ownsB : Int → Prop) (parked : ownsA c.headA)
    (lease : ∀ i<u, ownsB (low+Int.ofNat i))
    (marks : ∀ i<u, F.lo (c.tapeB (low+Int.ofNat i))=decide (i=0)) :
    let R := run (texSlotCounterAdvanceTable F) c
    (∀ t<u, (R t).state=(if overflow then 3 else 2)) ∧
    (R u).state=(if overflow then 5 else 4) ∧ (R u).headB=low ∧
    ∀ t≤u, (R t).headA=c.headA ∧ (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧
      (R t).headB=low+Int.ofNat (u-1-t) ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro R
  let addr := fun i : Nat => low+Int.ofNat i
  have hold {n : Nat} (tape : Int → Fin n) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z
    · subst i
      simp [overwrite]
    · simp [overwrite,eq]
  have frames (t : Nat) (ht : t≤u) :
      let y := R t
      y.state=(if t=u then (if overflow then 5 else 4) else (if overflow then 3 else 2)) ∧
      y.headA=c.headA ∧ y.tapeA=c.tapeA ∧ y.tapeB=c.tapeB ∧ y.headB=addr (u-1-t) := by
    induction t with
    | zero =>
      have m : (R 0).state=(if 0=u then (if overflow then 5 else 4) else (if overflow then 3 else 2)) := by
        rw [ite_eq_right (Nat.ne_of_lt positive)]
        exact start
      exact ⟨m,rfl,rfl,rfl,atHigh⟩
    | succ t ih =>
      have lt : t<u := Nat.lt_of_succ_le ht
      let x := R t
      obtain ⟨mode,atA,tapeA,tapeB,atB⟩ := ih (Nat.le_of_lt lt)
      have mode' : x.state=(if overflow then 3 else 2) := mode.trans (ite_eq_right (Nat.ne_of_lt lt))
      have reverse : x.state=2 ∨ x.state=3 := by cases overflow <;> simp [mode']
      have mark : F.lo (x.tapeB x.headB)=decide (u-1-t=0) := by
        rw [atB,tapeB]
        exact marks _ (by omega)
      have done : (u-1-t=0) ↔ t+1=u := by omega
      have row : (texSlotCounterAdvanceTable F x.state (x.tapeA x.headA) (x.tapeB x.headB)) =
          ⟨if t+1=u then (if overflow then 5 else 4) else x.state,
            x.tapeA x.headA,x.tapeB x.headB,.stay,if t+1=u then .stay else .left⟩ := by
        rw [texSlotCounterAdvanceReverse F _ _ _ reverse]
        rw [mark]
        simp only [decide_eq_true_eq,done]
        cases overflow <;> simp [mode']
      have calcB : x.headB+(if t+1=u then Motion.stay else Motion.left).delta=addr (u-1-(t+1)) := by
        rw [atB]
        by_cases last : t+1=u
        · have same : u-1-t=u-1-(t+1) := by omega
          rw [ite_eq_left last,same]
          exact Int.add_zero _
        · have h : 1≤u-1-t := by omega
          rw [ite_eq_right last]
          change low+Int.ofNat (u-1-t)+(-1)=low+Int.ofNat (u-1-(t+1))
          have eq : u-1-(t+1)=u-1-t-1 := by omega
          have converted : Int.ofNat (u-1-t-1)=Int.ofNat (u-1-t)-(1 : Int) := Int.ofNat_sub h
          rw [eq,converted]
          omega
      have exactStep : R (t+1)=
          ⟨if t+1=u then (if overflow then 5 else 4) else (if overflow then 3 else 2),
            c.tapeA,c.tapeB,c.headA,addr (u-1-(t+1))⟩ := by
        change step (texSlotCounterAdvanceTable F) x=_
        unfold step
        dsimp only
        have holdA : x.headA=c.headA := atA
        rw [row,hold,hold,calcB,tapeA,tapeB,mode']
        simp only [Motion.delta,Int.add_zero]
        rw [holdA]
      rw [exactStep]
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨atMode,_atA,_tapeA,_tapeB,headB⟩ := frames u (Nat.le_refl _)
  refine ⟨fun t ht => (frames t (Nat.le_of_lt ht)).1.trans (ite_eq_right (Nat.ne_of_lt ht)),
    atMode.trans (ite_eq_left rfl),?_,?_⟩
  · have i : u-1-u=0 := by omega
    simpa [addr,i] using headB
  · intro t ht
    obtain ⟨_,a,ta,tb,b⟩ := frames t ht
    refine ⟨a,ta,tb,b,a.symm ▸ parked,?_⟩
    rw [b]
    exact lease _ (by omega)

end TwoTapes.Physical.Preparation
