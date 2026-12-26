module
public import WindowTexFixedBFrameSlotsCyclicTable

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal digit row: only the independently writable counter
field can change, including forward and return rows. -/
theorem texOriginalActualAllocatorCounterProtectsWords {a b raw:Nat}
    (F:TexSlotCounterLens b raw)(q:Fin 6)(x:Fin a)(y:Fin b):
    let w:=texSlotCounterAdvanceTable F q x y
    w.writeA=x∧F.oldWord w.writeB=F.oldWord y:=by
  dsimp only
  unfold texSlotCounterAdvanceTable
  split
  · exact ⟨rfl,F.oldPut _ _⟩
  · split <;> exact ⟨rfl,rfl⟩

/-- Literal nav row only authors the independent selected A guide,
and echoes the entire B word, including every nonrecord field. -/
theorem texOriginalActualAllocatorNavProtectsWords {a b old:Nat}
    (K:Nat)(put:Fin a→Bool→Bool→Fin a)(lo hi:Fin b→Bool)(A:Fin a→Fin old)
    (keep:∀x l h,A (put x l h)=A x)(q:Fin (K+1))(x:Fin a)(y:Fin b):
    let w:=texSlotKNavTable K put lo hi q x y
    A w.writeA=A x∧w.writeB=y:=by
  dsimp only
  by_cases live:q.val<K
  · rw [texSlotKNavActiveRow K put lo hi q x y live]
    change A ((texSlotNavPaintPassTable put (texSlotKNavBegin lo hi q.val)
      (texSlotKNavEnd lo hi q.val) (texSlotKNavDirection q.val) (decide (q.val=0)) (decide (q.val+1=K)) 0 x y).writeA)=A x∧
      (texSlotNavPaintPassTable put (texSlotKNavBegin lo hi q.val)
      (texSlotKNavEnd lo hi q.val) (texSlotKNavDirection q.val) (decide (q.val=0)) (decide (q.val+1=K)) 0 x y).writeB=y
    rw [show (texSlotNavPaintPassTable put (texSlotKNavBegin lo hi q.val)
      (texSlotKNavEnd lo hi q.val) (texSlotKNavDirection q.val) (decide (q.val=0)) (decide (q.val+1=K)) 0 x y).writeA=
      put x (decide (q.val=0)&&texSlotKNavBegin lo hi q.val y) (decide (q.val+1=K)&&texSlotKNavEnd lo hi q.val y) from rfl]
    exact ⟨keep _ _ _,rfl⟩
  · unfold texSlotKNavTable
    rw [dite_eq_right live]
    exact ⟨rfl,rfl⟩

/-- Every row of the actual cyclic allocator preserves the chosen
permanent A fields and original protected B word. The physical
counter, selected K-pass nav authors, seeks and terminal branches
are the literal original constructors, not a new controller. -/
theorem texOriginalActualAllocatorCyclicProtectsWords {a b raw old:Nat}
    (K:Nat)(F:TexSlotCounterLens b raw)(putFirst putLater:Fin a→Bool→Bool→Fin a)
    (lo hi:Fin b→Bool)(A:Fin a→Fin old)
    (keepFirst:∀x l h,A (putFirst x l h)=A x)(keepLater:∀x l h,A (putLater x l h)=A x)
    (q:Fin (texFrameSlotsModeCount K))(x:Fin a)(y:Fin b):
    let w:=texFrameSlotsCyclicTable K F putFirst putLater lo hi q x y
    A w.writeA=A x∧F.oldWord w.writeB=F.oldWord y:=by
  dsimp only
  unfold texFrameSlotsCyclicTable
  dsimp only
  split
  · split
    · obtain ⟨a,b⟩:=texOriginalActualAllocatorCounterProtectsWords F
        (⟨q.val%6,Nat.mod_lt _ (by decide)⟩:Fin 6) x y
      exact ⟨congrArg A a,b⟩
    · exact ⟨rfl,rfl⟩
  · split
    · split <;> exact ⟨rfl,rfl⟩
    · split
      · split
        · let put:=if ((q.val-16)/(K+1))/2=0 then putFirst else putLater
          have keep:∀w l h,A (put w l h)=A w:=by
            intro w l h
            dsimp only [put]
            split
            · exact keepFirst w l h
            · exact keepLater w l h
          obtain ⟨a,b⟩:=texOriginalActualAllocatorNavProtectsWords K put lo hi A keep
            (⟨(q.val-16)%(K+1),Nat.mod_lt _ (Nat.succ_pos K)⟩:Fin (K+1)) x y
          exact ⟨a,congrArg F.oldWord b⟩
        · split <;> exact ⟨rfl,rfl⟩
      · split
        · split <;> exact ⟨rfl,rfl⟩
        · split
          · split <;> exact ⟨rfl,rfl⟩
          · exact ⟨rfl,rfl⟩

/-- Whole actual cyclic trace, including all measured proper
prefixes: no permanent A or protected B word is changed. -/
theorem texOriginalActualAllocatorCyclicEveryPrefixWords {a b raw old:Nat}
    (K:Nat)(F:TexSlotCounterLens b raw)(putFirst putLater:Fin a→Bool→Bool→Fin a)
    (lo hi:Fin b→Bool)(A:Fin a→Fin old)
    (keepFirst:∀x l h,A (putFirst x l h)=A x)(keepLater:∀x l h,A (putLater x l h)=A x)
    (seed:Configuration (texFrameSlotsModeCount K) a b):
    let T:=texFrameSlotsCyclicTable K F putFirst putLater lo hi
    ∀t z,A ((run T seed t).tapeA z)=A (seed.tapeA z)∧
      F.oldWord ((run T seed t).tapeB z)=F.oldWord (seed.tapeB z):=by
  intro T t
  induction t with
  | zero=>intro z;exact ⟨rfl,rfl⟩
  | succ t ih=>
    intro z
    let c:=run T seed t
    let w:=T c.state (c.tapeA c.headA) (c.tapeB c.headB)
    have row:=texOriginalActualAllocatorCyclicProtectsWords K F putFirst putLater lo hi A keepFirst keepLater
      c.state (c.tapeA c.headA) (c.tapeB c.headB)
    change A (overwrite c.tapeA c.headA w.writeA z)=A (seed.tapeA z)∧
      F.oldWord (overwrite c.tapeB c.headB w.writeB z)=F.oldWord (seed.tapeB z)
    constructor
    · by_cases atHead:z=c.headA
      · subst z
        simp only [overwrite]
        exact row.1.trans (ih c.headA).1
      · simp only [overwrite,ite_eq_right atHead]
        exact (ih z).1
    · by_cases atHead:z=c.headB
      · subst z
        simp only [overwrite]
        exact row.2.trans (ih c.headB).2
      · simp only [overwrite,ite_eq_right atHead]
        exact (ih z).2

end TwoTapes.Physical.Preparation
