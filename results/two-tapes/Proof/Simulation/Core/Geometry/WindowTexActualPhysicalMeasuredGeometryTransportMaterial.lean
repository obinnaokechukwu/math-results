module
public import WindowPhysicalReadOnlyBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Transport already-measured geometry to a genuine related run
using exact equalities of physical state, A words and both heads.
All parameters are small abstract physical types, not expanded
packed arithmetic carrier expressions. -/
theorem texActualPhysicalMeasuredGeometryTransportMaterial {q a b d : Nat}
    (raw : Table q a b) (actual : Table q a d)
    (oldSeed : Configuration q a b) (seed : Configuration q a d)
    (paid width : Nat) (stop : Fin q) (ownsA : Int→Prop)
    (oldA : oldSeed.tapeA=seed.tapeA)
    (same : ∀ t,(run actual seed t).state=(run raw oldSeed t).state ∧
      (run actual seed t).tapeA=(run raw oldSeed t).tapeA ∧
      (run actual seed t).headA=(run raw oldSeed t).headA ∧
      (run actual seed t).headB=(run raw oldSeed t).headB)
    (measured : ReadOnlyBankRun raw oldSeed paid stop seed.headA (seed.headB-Int.ofNat width)
      ownsA (fun z=>∃ i≤width,z=seed.headB-Int.ofNat i)) :
    let R:=run actual seed
    let out:=R paid
    out.state=stop ∧ (∀ t<paid,(R t).state≠stop) ∧
    out.headA=seed.headA ∧ out.headB=seed.headB-Int.ofNat width ∧ out.tapeA=seed.tapeA ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ∃ i≤width,(R t).headB=seed.headB-Int.ofNat i := by
  intro R out
  have finish : run raw oldSeed paid=
      ⟨stop,oldSeed.tapeA,oldSeed.tapeB,seed.headA,seed.headB-Int.ofNat width⟩ := measured.2.1
  obtain ⟨state,words,headA,headB⟩ := same paid
  refine ⟨state.trans (congrArg Configuration.state finish),?_,headA.trans (congrArg Configuration.headA finish),
    headB.trans (congrArg Configuration.headB finish),
    words.trans ((congrArg Configuration.tapeA finish).trans oldA),?_⟩
  · intro t ht bad
    exact measured.1 t ht ((same t).1.symm.trans bad)
  · intro t ht
    have v := measured.2.2 t ht
    have rel := same t
    exact ⟨rel.2.2.1.symm ▸ v.1,rel.2.2.2.symm ▸ v.2⟩

end TwoTapes.Physical.Preparation
