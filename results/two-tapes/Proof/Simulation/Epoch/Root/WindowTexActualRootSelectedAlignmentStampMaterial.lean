module
public import WindowTexActualRootSelectedPermanentGuideFieldsMaterial
public import WindowTexActualEpochMeasuredBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual single paid alignment stamp at the reached selected
track’s source left. It writes only the independently reserved
guide component in the deepest protected original A word. -/
def texActualRootSelectedAlignmentStampTableMaterial {r perm guides k b : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hr : 0<r)
    (EG : Fin guides≃(Fin k→Bool)) (lane : Fin k) : Table 2 (2*TexSelectedAllocatorFullA r (TexActualEpochBaseAMaterial perm guides)) b :=
  fun q x y=>if q=0 then
    let flags:=texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hr EG x
    let next:=fun j=>if j=lane then true else flags j
    ⟨1,texActualRootSelectedGuidePutMaterial h0 hN hw ha hA hr EG x next,y,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texActualRootSelectedAlignmentStampMaterial {r perm guides k g b : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hr : 0<r)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (lane : Fin k)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA r (TexActualEpochBaseAMaterial perm guides)) b)
    (entry : c.state=0) (ownsA ownsB writesA : Int→Prop)
    (atA : ownsA c.headA) (atB : ownsB c.headB) (write : writesA c.headA) :
    let T:=texActualRootSelectedAlignmentStampTableMaterial h0 hN hw ha hA hr EG (b:=b) lane
    let out:=run T c 1
    TexEpochMeasuredBankCut T c 1 1 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hr EG (out.tapeA c.headA)) lane=true ∧
    (∀ z,texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hr EP (out.tapeA z)=
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hr EP (c.tapeA z) ∧
      texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hr (out.tapeA z)=
        texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hr (c.tapeA z) ∧
      ∀ j : Fin k,j≠lane → texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hr EG (out.tapeA z) j=
        texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hr EG (c.tapeA z) j) ∧
    (∀ z,z≠c.headA → out.tapeA z=c.tapeA z) ∧ writesA c.headA :=by
  intro T out
  let x:=c.tapeA c.headA
  let flags:=texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hr EG x
  let next:=fun j=>if j=lane then true else flags j
  let new:=texActualRootSelectedGuidePutMaterial h0 hN hw ha hA hr EG x next
  have row : T c.state x (c.tapeB c.headB)=⟨1,new,c.tapeB c.headB,.stay,.stay⟩:=by
    rw [entry]
    rfl
  have echo : overwrite c.tapeB c.headB (c.tapeB c.headB)=c.tapeB:=by
    funext z
    by_cases eq : z=c.headB <;> simp [overwrite,eq]
  have pose : out=⟨1,overwrite c.tapeA c.headA new,c.tapeB,c.headA,c.headB⟩:=by
    change step T c=_
    unfold step
    rw [row]
    dsimp only
    rw [echo]
    simp only [Motion.delta,Int.add_zero]
  have f:=texActualRootSelectedGuidePutFieldsMaterial h0 hN hw ha hA hr EP EG x next
  refine ⟨⟨?_,congrArg (fun q=>q.state) pose,?_⟩,congrArg (fun q=>q.headA) pose,
    congrArg (fun q=>q.headB) pose,congrArg (fun q=>q.tapeB) pose,?_,?_,?_,write⟩
  · intro t ht
    have e : t=0:=by omega
    subst t
    change c.state≠1
    rw [entry]
    decide
  · intro t ht
    have e : t=0 ∨ t=1:=by omega
    rcases e with e|e
    · subst t
      exact ⟨atA,atB⟩
    · subst t
      change ownsA out.headA∧ownsB out.headB
      rw [pose]
      exact ⟨atA,atB⟩
  · rw [pose]
    change texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hr EG (overwrite c.tapeA c.headA new c.headA) lane=true
    rw [overwrite,ite_eq_left rfl]
    exact (congrFun f.2.1 lane).trans (ite_eq_left rfl)
  · intro z
    rw [pose]
    dsimp only
    by_cases eq : z=c.headA
    · rw [eq,overwrite,ite_eq_left rfl]
      refine ⟨f.1,f.2.2,?_⟩
      intro j ne
      exact (congrFun f.2.1 j).trans (ite_eq_right ne)
    · rw [overwrite,ite_eq_right eq]
      exact ⟨rfl,rfl,fun _ _=>rfl⟩
  · intro z neq
    rw [pose]
    exact ite_eq_right neq

end TwoTapes.Physical.Preparation
