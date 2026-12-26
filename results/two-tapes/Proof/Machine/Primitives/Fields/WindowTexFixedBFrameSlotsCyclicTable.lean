module
public import WindowTexOriginalOwnedSlotCounterMeasured
public import WindowTexFixedKSlotNavigationMeasuredSlot

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texFrameSlotsModeCount (K : Nat) : Nat := 19+4*(K+1)

def texFrameSlotsAux (K : Nat) : Nat := 16+4*(K+1)

/-- Closed cyclic frame initializer. Compile-time K is the only
width parameter of the control. Modes 0..11 are two fixed copies of the
physical counter (first/later), 12..15 seek the arithmetic high while
holding the two physically acquired flags, 16..Aux-1 are four copies of
the K-pass bank (first/later × last/not-last). At Aux and Aux+1 restore
the true B short high and arithmetic low for another slot. Aux+2 halts.
No row may inspect the mathematical number of slots or a ghost index. -/
def texFrameSlotsCyclicTable {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) : Table (texFrameSlotsModeCount K) a b :=
  fun q x y =>
    let aux := texFrameSlotsAux K
    let emit := fun (state : Nat) (wa : Fin a) (wb : Fin b) (ma mb : Motion) =>
      (⟨⟨state % texFrameSlotsModeCount K, Nat.mod_lt _ (by unfold texFrameSlotsModeCount; omega)⟩,
        wa,wb,ma,mb⟩ : Instruction (texFrameSlotsModeCount K) a b)
    if q.val<12 then
      let generation := q.val/6
      let digitMode : Fin 6 := ⟨q.val%6,Nat.mod_lt _ (by decide)⟩
      if digitMode.val<4 then
        let w := texSlotCounterAdvanceTable F digitMode x y
        emit (6*generation+w.state.val) w.writeA w.writeB w.moveA w.moveB
      else
        let last := if digitMode.val=5 then 1 else 0
        emit (12+2*generation+last) x y .stay .stay
    else if q.val<16 then
      if F.hi y then emit (16+(q.val-12)*(K+1)) x y .stay .stay
      else emit q.val x y .stay .right
    else if q.val<aux then
      let variant := (q.val-16)/(K+1)
      let pass : Fin (K+1) := ⟨(q.val-16)%(K+1),Nat.mod_lt _ (Nat.succ_pos K)⟩
      if pass.val<K then
        let put := if variant/2=0 then putFirst else putLater
        let w := texSlotKNavTable K put shortLow shortHigh pass x y
        emit (16+variant*(K+1)+w.state.val) w.writeA w.writeB w.moveA w.moveB
      else if variant%2=1 then emit (aux+2) x y .stay .stay
      else emit aux x y .right .stay
    else if q.val=aux then
      if shortHigh y then emit (aux+1) x y .stay .stay
      else emit aux x y .stay .right
    else if q.val=aux+1 then
      if F.lo y then emit 6 x y .stay .stay
      else emit (aux+1) x y .stay .left
    else ⟨q,x,y,.stay,.stay⟩

/-- The only post-slot A move is chosen by the physically latched
counter flag in the current finite mode. The last-slot row holds both
heads and echoes both words. -/
theorem texFrameSlotsCyclicPostSlot {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool)
    (q : Fin (texFrameSlotsModeCount K)) (x : Fin a) (y : Fin b)
    (lower : 16≤q.val) (upper : q.val<texFrameSlotsAux K)
    (atEnd : (q.val-16)%(K+1)=K) :
    let last := ((q.val-16)/(K+1))%2=1
    let w := texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh q x y
    w.state.val=(if last then texFrameSlotsAux K+2 else texFrameSlotsAux K) ∧
    w.writeA=x ∧ w.writeB=y ∧ w.moveA=(if last then .stay else .right) ∧ w.moveB=.stay := by
  intro last w
  have outsideCounter : ¬q.val<12 := by omega
  have outsideSeek : ¬q.val<16 := by omega
  have terminal : ¬(q.val-16)%(K+1)<K := fun bad => Nat.ne_of_lt bad atEnd
  have aux : texFrameSlotsAux K<texFrameSlotsModeCount K := by
    unfold texFrameSlotsAux texFrameSlotsModeCount
    omega
  have stop : texFrameSlotsAux K+2<texFrameSlotsModeCount K := by
    unfold texFrameSlotsAux texFrameSlotsModeCount
    omega
  by_cases finale : last
  · simp only [w,last,texFrameSlotsCyclicTable,ite_eq_right outsideCounter,ite_eq_right outsideSeek,
      ite_eq_left upper,ite_eq_right terminal,ite_eq_left finale,Nat.mod_eq_of_lt stop]
    exact ⟨trivial,trivial,trivial,trivial,trivial⟩
  · simp only [w,last,texFrameSlotsCyclicTable,ite_eq_right outsideCounter,ite_eq_right outsideSeek,
      ite_eq_left upper,ite_eq_right terminal,ite_eq_right finale,Nat.mod_eq_of_lt aux]
    exact ⟨trivial,trivial,trivial,trivial,trivial⟩

end TwoTapes.Physical.Preparation
