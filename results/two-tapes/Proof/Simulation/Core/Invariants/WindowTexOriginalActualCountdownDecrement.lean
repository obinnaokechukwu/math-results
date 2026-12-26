module
public import WindowTexOriginalActualCountdownCopyMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact complement-value identity for the actual little-endian
arithmetic decoder. Incrementing the complement is decrementing
the copied countdown, including its physical zero overflow. -/
theorem texOriginalActualCounterComplementValue (u : Nat) (word : Nat→Bool) :
    texSlotCounterValue u word+texSlotCounterValue u (fun i=>!word i)+1=2^u := by
  induction u generalizing word with
  | zero => rfl
  | succ u ih =>
    have h:=ih (fun i=>word (i+1))
    rw [texSlotCounterValue,texSlotCounterValue,Nat.pow_succ]
    cases word 0 <;> simp <;> omega

def texOriginalActualCountdownComplementLens {b raw : Nat} (G : TexSlotCounterLens b raw) : TexSlotCounterLens b raw where
  digit w:=!G.digit w
  put w v:=G.put w (!v)
  lo:=G.lo
  hi:=G.hi
  oldWord:=G.oldWord
  digitPut w v:=by simp [G.digitPut]
  loPut w v:=G.loPut _ _
  hiPut w v:=G.hiPut _ _
  oldPut w v:=G.oldPut _ _

/-- Real native ripple increment through the complement lens.
The same physical six modes implement countdown decrement;
zero is the actual overflow and does not trigger a slot walk. -/
theorem texOriginalActualCountdownDecrement {a b raw : Nat}
    (G : TexSlotCounterLens b raw) (c : Configuration 6 a b) (entry : c.state=0)
    (u j : Nat) (up : 0<u)
    (index : texSlotCounterValue u (fun i=>G.digit (c.tapeB (c.headB+Int.ofNat i)))=j)
    (chart : ∀ i<u,let w:=c.tapeB (c.headB+Int.ofNat i); G.lo w=decide (i=0)∧G.hi w=decide (i+1=u))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i<u,ownsB (c.headB+Int.ofNat i)∧writesB (c.headB+Int.ofNat i)) :
    let H:=texOriginalActualCountdownComplementLens G
    let T:=texSlotCounterAdvanceTable H
    let R:=run T c
    let y:=R (2*u)
    (∀ t<2*u,(R t).state≠4∧(R t).state≠5) ∧
    y.state=(if j=0 then (5:Fin 6) else 4) ∧
    y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    (0<j→texSlotCounterValue u (fun i=>G.digit (y.tapeB (c.headB+Int.ofNat i)))=j-1) ∧
    (∀ i<u,let w:=y.tapeB (c.headB+Int.ofNat i); G.lo w=decide (i=0)∧G.hi w=decide (i+1=u)) ∧
    (∀ t≤2*u,∀ z,G.oldWord ((R t).tapeB z)=G.oldWord (c.tapeB z)) ∧
    (∀ t≤2*u,∀ z,(∀ i<u,z≠c.headB+Int.ofNat i)→(R t).tapeB z=c.tapeB z) ∧
    (∀ t≤2*u,ownsA (R t).headA∧ownsB (R t).headB) := by
  intro H T R y
  let word:=fun i=>G.digit (c.tapeB (c.headB+Int.ofNat i))
  let negIndex:=texSlotCounterValue u (fun i=>!word i)
  have relation:=texOriginalActualCounterComplementValue u word
  change texSlotCounterValue u word+negIndex+1=2^u at relation
  rw [show texSlotCounterValue u word=j from index] at relation
  have idx:texSlotCounterValue u (fun i=>H.digit (c.tapeB (c.headB+Int.ofNat i)))=negIndex:=rfl
  obtain ⟨_,_,_,more,last⟩:=texSlotCounterActualSlotDecision H c u negIndex up entry idx ownsA ownsB writesB park lease chart
  obtain ⟨_,_,early,_,bHead,visits,_,keep,off,fields,_⟩:=texSlotCounterAdvanceMeasured H c u up entry ownsA ownsB writesB park lease chart
  refine ⟨early,?_,(visits _ le_rfl).1,bHead,(visits _ le_rfl).2.1,?_,?_,keep,off,fun t ht=>(visits t ht).2.2⟩
  · by_cases zero:j=0
    · rw [ite_eq_left zero]; exact (last (by omega)).1
    · rw [ite_eq_right zero]; exact (more (by omega)).1
  · intro positive
    have v:=(more (by omega)).2
    have h:=texOriginalActualCounterComplementValue u (fun i=>G.digit (y.tapeB (c.headB+Int.ofNat i)))
    change texSlotCounterValue u (fun i=>H.digit (y.tapeB (c.headB+Int.ofNat i)))=negIndex+1 at v
    change texSlotCounterValue u (fun i=>G.digit (y.tapeB (c.headB+Int.ofNat i)))+
      texSlotCounterValue u (fun i=>H.digit (y.tapeB (c.headB+Int.ofNat i)))+1=2^u at h
    rw [v] at h
    omega
  · intro i hi; exact (fields i hi).2

end TwoTapes.Physical.Preparation
