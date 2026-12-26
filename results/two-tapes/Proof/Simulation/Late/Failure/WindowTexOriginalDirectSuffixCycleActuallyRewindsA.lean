module
public import WindowTexOriginalDirectSuffixLaneCycleSegmentReplay
public import WindowUnaryStationaryNestedDeposit

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal configuration exchange used privately by the actual nested
deposit owner. The public table remains the genuine native nestedExchangeTable. -/
private def texOriginalDirectSuffixExchangeCfgMaterial {k a b : Nat}
    (c : Configuration k a b) : Configuration k b a :=
  ⟨c.state,c.tapeB,c.tapeA,c.headB,c.headA⟩

private theorem texOriginalDirectSuffixRewindSwap {a b : Nat} (T : Table 11 a b)
    (c : Configuration 11 a b) (t : Nat) :
    run (nestedExchangeTable T) (texOriginalDirectSuffixExchangeCfgMaterial c) t=texOriginalDirectSuffixExchangeCfgMaterial (run T c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (nestedExchangeTable T) (run (nestedExchangeTable T) (texOriginalDirectSuffixExchangeCfgMaterial c) t)=
      texOriginalDirectSuffixExchangeCfgMaterial (step T (run T c t))
    rw [ih]
    rfl

theorem texOriginalDirectSuffixCycleActuallyRewindsA {a b : Nat}
    (mark : Fin b → Bool) (shortLow shortHigh slotLow : Fin a → Bool)
    (copy : Table 2 a b) (home last : Fin b → Bool)
    (c : Configuration 11 a b) (paid : Nat) (positive : 0<paid) (entry : c.state=7)
    (chart : ∀ i<paid,slotLow (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=paid))
    (ownsA ownsB : Int → Prop) (park : ownsB c.headB)
    (lease : ∀ i<paid,ownsA (signedRulerAddress c.headA .left i)) :
    let T := texActualDirectSuffixThreePredicateLaneCycleTable mark shortLow shortHigh slotLow copy home last
    let R := run T c
    (∀ t<paid,(R t).state=7) ∧
    R paid=⟨8,c.tapeA,c.tapeB,signedRulerAddress c.headA .left (paid-1),c.headB⟩ ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T R
  have row (x : Fin b) (y : Fin a) : nestedExchangeTable T 7 x y=
      ⟨if slotLow y then 8 else 7,x,y,.stay,if slotLow y then .stay else .left⟩ := rfl
  obtain ⟨early,done,pose,all⟩ := texMeasuredParkedBSeek (nestedExchangeTable T) 7 8 slotLow
    .left row (texOriginalDirectSuffixExchangeCfgMaterial c) paid positive entry chart ownsB ownsA park lease
  have sim (t : Nat) := texOriginalDirectSuffixRewindSwap T c t
  have state : (R paid).state=8 := (congrArg Configuration.state (sim paid)).symm.trans done
  have atA : (R paid).headA=signedRulerAddress c.headA .left (paid-1) :=
    (congrArg Configuration.headB (sim paid)).symm.trans pose
  have fields (t : Nat) (ht : t≤paid) :
      (R t).headB=c.headB ∧ (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧
      ownsA (R t).headA ∧ ownsB (R t).headB := by
    have h := all t ht
    rw [sim t] at h
    exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩
  refine ⟨?_,?_,fun t h=>(fields t h).2⟩
  · intro t ht
    exact (congrArg Configuration.state (sim t)).symm.trans (early t ht)
  · obtain ⟨atB,holdA,holdB,_,_⟩ := fields paid (Nat.le_refl _)
    calc
      R paid=⟨(R paid).state,(R paid).tapeA,(R paid).tapeB,(R paid).headA,(R paid).headB⟩ := by
        cases R paid
        rfl
      _=⟨8,c.tapeA,c.tapeB,signedRulerAddress c.headA .left (paid-1),c.headB⟩ := by
        rw [state,holdA,holdB,atA,atB]

end TwoTapes.Physical.Preparation
