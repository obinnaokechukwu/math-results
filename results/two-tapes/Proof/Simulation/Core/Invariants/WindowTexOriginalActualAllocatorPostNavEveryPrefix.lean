module
public import WindowTexFixedBFrameSlotsPaidPostNavReanchor
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texFrameSlotsPostPrefixJoinRun {q a b : Nat} (T : Table q a b)
    (seed : Configuration q a b) (first more : Nat) :
    run T seed (first+more)=run T (run T seed first) more := by
  induction more with
  | zero => rfl
  | succ more ih => exact congrArg (step T) ih

private theorem texFrameSlotsPostPrefixSameWord {b : Nat} (tape : Int → Fin b) (z : Int) :
    overwrite tape z (tape z)=tape := by
  funext i
  by_cases same : i=z
  · subst i
    simp [overwrite]
  · simp [overwrite,same]

private theorem texFrameSlotsPostPrefixInstructionParts {q a b : Nat}
    (x y : Instruction q a b)
    (mode : x.state=y.state) (left : x.writeA=y.writeA) (right : x.writeB=y.writeB)
    (ma : x.moveA=y.moveA) (mb : x.moveB=y.moveB) : x=y := by
  cases x
  cases y
  cases mode
  cases left
  cases right
  cases ma
  cases mb
  rfl

private theorem texFrameSlotsPostPrefixEchoStep {q a b : Nat} (T : Table q a b)
    (c : Configuration q a b) (next : Fin q) (move : Motion)
    (row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=
      ⟨next,c.tapeA c.headA,c.tapeB c.headB,move,.stay⟩) :
    step T c=⟨next,c.tapeA,c.tapeB,c.headA+move.delta,c.headB⟩ := by
  unfold step
  dsimp only
  rw [row]
  change (⟨next,overwrite c.tapeA c.headA (c.tapeA c.headA),
    overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+move.delta,c.headB+0⟩ :
      Configuration q a b)=_
  rw [texFrameSlotsPostPrefixSameWord,texFrameSlotsPostPrefixSameWord,Int.add_zero]

/-- Exactly one actual post-slot transition, then the true two B seeks
only on the nonoverflow branch. The last slot holds both heads and halts;
a nonlast slot advances A by one, parks it, and reaches the next actual
runtime counter's arithmetic low. No ghost slot index is read. -/
theorem texOriginalActualAllocatorPostNavEveryPrefix {a b raw : Nat} (K : Nat)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (g : Fin 2) (overflow : Bool)
    (c : Configuration (texFrameSlotsModeCount K) a b)
    (shortOrigin arithOrigin : Int) (m u : Nat) (mPos : 0<m) (uPos : 0<u)
    (highAligned : shortOrigin+Int.ofNat (m-1)=arithOrigin+Int.ofNat (u-1))
    (terminal : c.state=texFrameSlotsNavMode K (texFrameSlotsVariant g overflow) ⟨K,Nat.lt_succ_self K⟩)
    (atAnchor : c.headB=texSlotKNavAnchor shortOrigin m K)
    (shortGuide : ∀ i<m, shortHigh (c.tapeB (shortOrigin+Int.ofNat i))=decide (i+1=m))
    (arithGuide : ∀ i<u, F.lo (c.tapeB (arithOrigin+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop) (parked : ownsA c.headA) (atB : ownsB c.headB)
    (nextA : overflow=false → ownsA (c.headA+1))
    (shortLease : ∀ i<m, ownsB (shortOrigin+Int.ofNat i))
    (arithLease : ∀ i<u, ownsB (arithOrigin+Int.ofNat i)) :
    let cyclic := texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh
    let shortPaid := if K%2=0 then 1 else m
    let paid := if overflow then 1 else 1+shortPaid+u
    let y := run cyclic c paid
    (y.state=(if overflow then texFrameSlotsPaidStop K else texFrameSlotsCounterMode K 1 0) ∧
    y.headA=(if overflow then c.headA else c.headA+1) ∧
    y.headB=(if overflow then c.headB else arithOrigin) ∧
    y.tapeA=c.tapeA ∧ y.tapeB=c.tapeB ∧ ownsA y.headA ∧ ownsB y.headB) ∧
    (∀t≤paid,let x:=run cyclic c t;x.tapeA=c.tapeA∧x.tapeB=c.tapeB∧ownsA x.headA∧ownsB x.headB) := by
  intro cyclic shortPaid paid y
  let v := texFrameSlotsVariant g overflow
  have mv : c.state=texFrameSlotsNavMode K v ⟨K,Nat.lt_succ_self K⟩ := terminal
  have fields := texFrameSlotsNavModeFacts K v ⟨K,Nat.lt_succ_self K⟩
  have vl : 16≤c.state.val := mv.symm ▸ fields.1
  have vh : c.state.val<texFrameSlotsAux K := mv.symm ▸ fields.2.1
  have endPass : (c.state.val-16)%(K+1)=K := mv.symm ▸ fields.2.2.2
  have idx : (c.state.val-16)/(K+1)=v.val := mv.symm ▸ fields.2.2.1
  have last : ((c.state.val-16)/(K+1))%2=1 ↔ overflow=true := by
    rw [idx]
    change (2*g.val+(if overflow then 1 else 0))%2=1 ↔ overflow=true
    cases overflow <;> simp
  let row := cyclic c.state (c.tapeA c.headA) (c.tapeB c.headB)
  have physical := texFrameSlotsCyclicPostSlot K F putFirst putLater shortLow shortHigh
    c.state (c.tapeA c.headA) (c.tapeB c.headB) vl vh endPass
  have rowState : row.state.val=(if ((c.state.val-16)/(K+1))%2=1
      then texFrameSlotsAux K+2 else texFrameSlotsAux K) := physical.1
  by_cases final : overflow=true
  · have lastRow : ((c.state.val-16)/(K+1))%2=1 := last.2 final
    have state : row.state=texFrameSlotsPaidStop K :=
      Fin.ext (rowState.trans (ite_eq_left lastRow))
    have motion : row.moveA=.stay := by
      simpa only [ite_eq_left lastRow] using physical.2.2.2.1
    have actual : row=⟨texFrameSlotsPaidStop K,c.tapeA c.headA,c.tapeB c.headB,.stay,.stay⟩ :=
      texFrameSlotsPostPrefixInstructionParts _ _ state physical.2.1 physical.2.2.1 motion physical.2.2.2.2
    have finish : y=⟨texFrameSlotsPaidStop K,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
      have clock : paid=1 := ite_eq_left final
      change run cyclic c paid=_
      rw [clock]
      have echo := texFrameSlotsPostPrefixEchoStep cyclic c (texFrameSlotsPaidStop K) .stay actual
      rw [show Motion.stay.delta=(0 : Int) from rfl,Int.add_zero] at echo
      exact echo
    constructor
    · rw [finish]
      simpa only [final,ite_true] using
        (show texFrameSlotsPaidStop K=texFrameSlotsPaidStop K ∧ c.headA=c.headA ∧ c.headB=c.headB ∧
          c.tapeA=c.tapeA ∧ c.tapeB=c.tapeB ∧ ownsA c.headA ∧ ownsB c.headB from
            ⟨rfl,rfl,rfl,rfl,rfl,parked,atB⟩)
    · intro t ht
      have clock:paid=1:=ite_eq_left final
      by_cases zero:t=0
      · subst t
        exact ⟨rfl,rfl,parked,atB⟩
      · have atEnd:t=paid:=by omega
        subst t
        change y.tapeA=c.tapeA∧y.tapeB=c.tapeB∧ownsA y.headA∧ownsB y.headB
        rw [finish]
        exact ⟨rfl,rfl,parked,atB⟩
  · have lastRow : ¬((c.state.val-16)/(K+1))%2=1 := fun h => final (last.1 h)
    have state : row.state=texFrameSlotsShortHighMode K :=
      Fin.ext (rowState.trans (ite_eq_right lastRow))
    have motion : row.moveA=.right := by
      simpa only [ite_eq_right lastRow] using physical.2.2.2.1
    have actual : row=⟨texFrameSlotsShortHighMode K,c.tapeA c.headA,c.tapeB c.headB,.right,.stay⟩ :=
      texFrameSlotsPostPrefixInstructionParts _ _ state physical.2.1 physical.2.2.1 motion physical.2.2.2.2
    let d : Configuration (texFrameSlotsModeCount K) a b :=
      ⟨texFrameSlotsShortHighMode K,c.tapeA,c.tapeB,c.headA+1,c.headB⟩
    have first : run cyclic c 1=d :=
      texFrameSlotsPostPrefixEchoStep cyclic c (texFrameSlotsShortHighMode K) .right actual
    have allow : overflow=false := Bool.eq_false_iff.mpr final
    have hitShort := texFrameSlotsMeasuredShortHigh K F putFirst putLater shortLow shortHigh shortOrigin m
      mPos d rfl atAnchor shortGuide ownsA ownsB (nextA allow) shortLease
    let h := run cyclic d shortPaid
    obtain ⟨_,lowMode,shortAt,shortAll⟩ := hitShort
    obtain ⟨hA,hTapeA,hTapeB,hOwnA,_⟩ := shortAll shortPaid (Nat.le_refl _)
    have hHead : h.headB=arithOrigin+Int.ofNat (u-1) := shortAt.trans highAligned
    have low (i : Nat) (hi : i<u) : F.lo (h.tapeB (arithOrigin+Int.ofNat i))=decide (i=0) := by
      rw [show h.tapeB=d.tapeB from hTapeB]
      exact arithGuide i hi
    have hitLow := texFrameSlotsMeasuredArithmeticLow K F putFirst putLater shortLow shortHigh arithOrigin u
      uPos h lowMode hHead low ownsA ownsB hOwnA arithLease
    obtain ⟨_,atCounter,lowAt,lowAll⟩ := hitLow
    obtain ⟨lA,lTapeA,lTapeB,lOwnA,lOwnB⟩ := lowAll u (Nat.le_refl _)
    have clock : paid=1+shortPaid+u := ite_eq_right final
    have runWhole : y=run cyclic h u := by
      change run cyclic c paid=_
      rw [clock,texFrameSlotsPostPrefixJoinRun,texFrameSlotsPostPrefixJoinRun,first]
    constructor
    · rw [runWhole]
      simpa only [allow,Bool.false_eq_true,ite_false] using
        (show (run cyclic h u).state=texFrameSlotsCounterMode K 1 0 ∧
          (run cyclic h u).headA=c.headA+1 ∧ (run cyclic h u).headB=arithOrigin ∧
          (run cyclic h u).tapeA=c.tapeA ∧ (run cyclic h u).tapeB=c.tapeB ∧
          ownsA (run cyclic h u).headA ∧ ownsB (run cyclic h u).headB from
            ⟨atCounter,lA.trans hA,lowAt,lTapeA.trans hTapeA,lTapeB.trans hTapeB,lOwnA,lOwnB⟩)
    · intro t ht
      dsimp only
      by_cases start:t=0
      · subst t
        exact ⟨rfl,rfl,parked,atB⟩
      · by_cases short:t≤1+shortPaid
        · let i:=t-1
          have date:1+i=t:=by dsimp [i];omega
          have within:i≤shortPaid:=by dsimp [i];omega
          rw [←date,texFrameSlotsPostPrefixJoinRun,first]
          obtain ⟨_,a,b,va,vb⟩:=shortAll i within
          exact ⟨a,b,va,vb⟩
        · let i:=t-(1+shortPaid)
          have date:1+shortPaid+i=t:=by dsimp [i];omega
          have within:i≤u:=by dsimp [i];omega
          rw [←date,texFrameSlotsPostPrefixJoinRun,texFrameSlotsPostPrefixJoinRun,first]
          obtain ⟨_,a,b,va,vb⟩:=lowAll i within
          exact ⟨a.trans hTapeA,b.trans hTapeB,va,vb⟩

end TwoTapes.Physical.Preparation
