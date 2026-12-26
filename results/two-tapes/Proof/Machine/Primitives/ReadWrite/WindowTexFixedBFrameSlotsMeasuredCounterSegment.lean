module
public import WindowTexFixedBFrameSlotsCyclicTable
public import WindowTexCounterActualArbitrarySlotDecision

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texFrameSlotsCounterMode (K : Nat) (g : Fin 2) (q : Fin 6) :
    Fin (texFrameSlotsModeCount K) :=
  ⟨6*g.val+q.val,by
    have hg := g.isLt
    have hq := q.isLt
    unfold texFrameSlotsModeCount
    omega⟩

def texFrameSlotsCounterCfg {a b : Nat} (K : Nat) (g : Fin 2) (c : Configuration 6 a b) :
    Configuration (texFrameSlotsModeCount K) a b :=
  ⟨texFrameSlotsCounterMode K g c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

theorem texFrameSlotsCyclicCounterRow {a b raw : Nat} (K : Nat) (g : Fin 2)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool)
    (q : Fin 6) (x : Fin a) (y : Fin b) (live : q.val<4) :
    let w := texSlotCounterAdvanceTable F q x y
    texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh (texFrameSlotsCounterMode K g q) x y =
      ⟨texFrameSlotsCounterMode K g w.state,w.writeA,w.writeB,w.moveA,w.moveB⟩ := by
  intro w
  have low : (texFrameSlotsCounterMode K g q).val<12 := by
    change 6*g.val+q.val<12
    have hg := g.isLt
    have hq := q.isLt
    omega
  have generation : (texFrameSlotsCounterMode K g q).val/6=g.val := by
    change (6*g.val+q.val)/6=g.val
    have hq := q.isLt
    omega
  have localMode (h : (texFrameSlotsCounterMode K g q).val%6<6) :
      (⟨(texFrameSlotsCounterMode K g q).val%6,h⟩ : Fin 6)=q := by
    apply Fin.ext
    change (6*g.val+q.val)%6=q.val
    have hq := q.isLt
    omega
  unfold texFrameSlotsCyclicTable
  rw [ite_eq_left low]
  dsimp only
  have actualLive : (texFrameSlotsCounterMode K g q).val%6<4 := by
    have index := congrArg Fin.val (localMode (Nat.mod_lt _ (by decide : 0<6)))
    change (texFrameSlotsCounterMode K g q).val%6=q.val at index
    rw [index]
    exact live
  rw [generation,ite_eq_left actualLive,localMode]
  have cap := (texFrameSlotsCounterMode K g w.state).isLt
  change 6*g.val+w.state.val<texFrameSlotsModeCount K at cap
  exact congrArg (fun mode : Fin (texFrameSlotsModeCount K) =>
    (⟨mode,w.writeA,w.writeB,w.moveA,w.moveB⟩ : Instruction (texFrameSlotsModeCount K) a b))
    (Fin.ext (Nat.mod_eq_of_lt cap))

theorem texFrameSlotsCyclicCounterPrefix {a b raw : Nat} (K : Nat) (g : Fin 2)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool)
    (c : Configuration 6 a b) (paid : Nat)
    (live : ∀ t<paid, (run (texSlotCounterAdvanceTable F) c t).state.val<4) :
    let cyclic := texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh
    ∀ t≤paid,
      run cyclic (texFrameSlotsCounterCfg K g c) t=
        texFrameSlotsCounterCfg K g (run (texSlotCounterAdvanceTable F) c t) := by
  intro cyclic t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := run (texSlotCounterAdvanceTable F) c t
    have earlier : t<paid := Nat.lt_of_succ_le ht
    change step cyclic (run cyclic (texFrameSlotsCounterCfg K g c) t)=
      texFrameSlotsCounterCfg K g (step (texSlotCounterAdvanceTable F) x)
    rw [ih (Nat.le_of_lt earlier)]
    have row := texFrameSlotsCyclicCounterRow K g F putFirst putLater shortLow shortHigh x.state
      (x.tapeA x.headA) (x.tapeB x.headB) (live t earlier)
    dsimp only at row
    change step (texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh)
      (texFrameSlotsCounterCfg K g x)=texFrameSlotsCounterCfg K g (step (texSlotCounterAdvanceTable F) x)
    unfold step texFrameSlotsCounterCfg
    dsimp only
    rw [row]

/-- Runtime b remains 2^u data. The exact installed old counter cut
executes the already measured 2u physical ticks on the actual cyclic table,
reaches the selected literal mode, and supplies the next counter value. -/
theorem texFrameSlotsCyclicMeasuredCounter {a b raw : Nat} (K : Nat) (g : Fin 2)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool)
    (c : Configuration 6 a b) (u j : Nat) (positive : 0<u) (start : c.state=0)
    (index : texSlotCounterValue u (fun i => F.digit (c.tapeB (c.headB+Int.ofNat i)))=j)
    (ownsA ownsB scratchB : Int → Prop) (parked : ownsA c.headA)
    (lease : ∀ i<u, ownsB (c.headB+Int.ofNat i) ∧ scratchB (c.headB+Int.ofNat i))
    (marks : ∀ i<u, let y := c.tapeB (c.headB+Int.ofNat i)
      F.lo y=decide (i=0) ∧ F.hi y=decide (i+1=u)) :
    let cyclic := texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh
    let R := run cyclic (texFrameSlotsCounterCfg K g c)
    let y := R (2*u)
    let out := fun i => F.digit (y.tapeB (c.headB+Int.ofNat i))
    (∀ t≤2*u, R t=texFrameSlotsCounterCfg K g (run (texSlotCounterAdvanceTable F) c t)) ∧
    j<2^u ∧ y.headB=c.headB ∧
    (j+1<2^u → y.state=texFrameSlotsCounterMode K g 4 ∧ texSlotCounterValue u out=j+1) ∧
    (j+1=2^u → y.state=texFrameSlotsCounterMode K g 5 ∧ texSlotCounterValue u out=0) := by
  intro cyclic R y out
  obtain ⟨bound,atB,early,next,last⟩ :=
    texSlotCounterActualSlotDecision F c u j positive start index ownsA ownsB scratchB parked lease marks
  have live (t : Nat) (ht : t<2*u) : (run (texSlotCounterAdvanceTable F) c t).state.val<4 := by
    have h := early t ht
    let q := (run (texSlotCounterAdvanceTable F) c t).state
    have n4 : q.val≠4 := fun same => h.1 (Fin.ext same)
    have n5 : q.val≠5 := fun same => h.2 (Fin.ext same)
    have cap := q.isLt
    change q.val<4
    omega
  have actual := texFrameSlotsCyclicCounterPrefix K g F putFirst putLater shortLow shortHigh c (2*u) live
  have final : y=texFrameSlotsCounterCfg K g (run (texSlotCounterAdvanceTable F) c (2*u)) :=
    actual (2*u) (Nat.le_refl _)
  refine ⟨actual,bound,?_,?_,?_⟩
  · rw [final]
    exact atB
  · intro below
    obtain ⟨mode,value⟩ := next below
    constructor
    · rw [final]
      exact congrArg (texFrameSlotsCounterMode K g) mode
    · change texSlotCounterValue u (fun i => F.digit (y.tapeB (c.headB+Int.ofNat i)))=_
      rw [final]
      exact value
  · intro equal
    obtain ⟨mode,value⟩ := last equal
    constructor
    · rw [final]
      exact congrArg (texFrameSlotsCounterMode K g) mode
    · change texSlotCounterValue u (fun i => F.digit (y.tapeB (c.headB+Int.ofNat i)))=_
      rw [final]
      exact value

end TwoTapes.Physical.Preparation
