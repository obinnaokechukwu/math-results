module
public import WindowTexActualMovingEntryTailTablesMaterial
public import WindowTexOriginalActualMovingChildDepositAndRecordReturn

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual native literal moving-entry measured tail, with all
physical raw fields and independently authored record endpoints.
No separate execution or measured clock. -/
theorem texActualMovingEntryTailZeroMeasuredMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (m : Nat)
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (low : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤4*m,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texOriginalActualMovingEntryTailZeroTable hp hd hh hr hg D E slotLow
    let seed:=phaseSpliceOldCfg 4 c
    let n:=4*m+1
    let paid:=n+(n+n)
    let stop:=phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))
    TexOriginalMovingEntryTail hp hd hh hr hg D E T seed (fun w j=>texEpochIncomingSlotDatum hp E w j) m c.headB paid stop ownsA ownsB :=by
  intro T seed n paid stop
  obtain ⟨early,hit,columns,left,guides,ends,raw,off,visits⟩:=
    texOriginalActualMovingChildDepositAndRecordReturn hp hd hh hr hg D E slotLow c entry m cap low ownsA ownsB writesB leaseA leaseB
  have endpoint:(run T seed paid).state=stop:=congrArg Configuration.state hit
  have a:(run T seed paid).headA=seed.headA:=by
    have h:=congrArg Configuration.headA hit
    exact h
  have b:(run T seed paid).headB=c.headB:=congrArg Configuration.headB hit
  have tapeA:(run T seed paid).tapeA=seed.tapeA:=by
    have h:=congrArg Configuration.tapeA hit
    exact h
  exact ⟨early,endpoint,a,b,tapeA,columns,left,guides,ends,raw,off,visits⟩

end TwoTapes.Physical.Preparation
