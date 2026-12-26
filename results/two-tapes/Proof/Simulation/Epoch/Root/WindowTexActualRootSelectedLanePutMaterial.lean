module
public import WindowTexActualSharedUnitRawSetterMaterial
public import WindowTexActualEpochLaneGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Write exactly one selected logical stationary lane. This is
the actual existing shared record writer with the current tuple
equivalence, every other lane copied from the scanned physical B.
The optional final-track variant consumes the temporary right cue
only when it was actually read high, after the same real write.
The independent left field and all other outer guides remain. -/
def texActualRootSelectedLanePutMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k) (consume : Bool) (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (value : Fin g×Bool) : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let get:=texActualSharedUnitLaneMaterial hp hd hh hr gr E w
  let next:=fun j=>if j=lane then value else get j
  let base:=texActualSharedUnitPutMaterial hp hd hh hr gr E w (fun j=>(next j).1) (fun j=>(next j).2)
  if consume && texEpochLaneGuideRead D hg w (Fin.last k) then
    texEpochLaneGuidePut D hg base (Fin.last k) false
  else base

theorem texActualRootSelectedLanePutFieldsMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k) (consume : Bool) (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (value : Fin g×Bool) :
    let gr:=texEpochRecordGuidePos hg
    let out:=texActualRootSelectedLanePutMaterial hp hd hh hr hg D E lane consume w value
    (∀ j,texActualSharedUnitLaneMaterial hp hd hh hr gr E out j=
      if j=lane then value else texActualSharedUnitLaneMaterial hp hd hh hr gr E w j) ∧
    texEpochRecordLeftRead hg out=texEpochRecordLeftRead hg w ∧
    texEpochLaneGuideRead D hg out (Fin.last k)=
      (if consume then false else texEpochLaneGuideRead D hg w (Fin.last k)) ∧
    (∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg out j=texEpochLaneGuideRead D hg w j) ∧
    (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr out).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr w).2 := by
  intro gr out
  let get:=texActualSharedUnitLaneMaterial hp hd hh hr gr E w
  let next:=fun j=>if j=lane then value else get j
  let base:=texActualSharedUnitPutMaterial hp hd hh hr gr E w (fun j=>(next j).1) (fun j=>(next j).2)
  let flag:=texEpochLaneGuideRead D hg w (Fin.last k)
  have fields:=texActualSharedUnitPutFieldsMaterial hp hd hh hr gr E w (fun j=>(next j).1) (fun j=>(next j).2)
  have data (j : Fin k) : texActualSharedUnitLaneMaterial hp hd hh hr gr E base j=next j :=by
    exact (fields.1 j).trans (Prod.eta _)
  have lp : texEpochRecordLeftRead hg base=texEpochRecordLeftRead hg w := by
    unfold texEpochRecordLeftRead
    rw [fields.2.1]
  have guide (j : Fin (k+1)) : texEpochLaneGuideRead D hg base j=texEpochLaneGuideRead D hg w j := by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [fields.2.1]
  have obs : (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr base).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr w).2 :=
    congrArg Prod.snd (texActualSharedUnitPutLensAndObserverMaterial hp hd hh hr gr E w
      (fun j=>(next j).1) (fun j=>(next j).2)).2.2
  by_cases clear : (consume && flag)=true
  · have coin : consume=true := (Bool.and_eq_true_iff.mp clear).1
    have eq : out=texEpochLaneGuidePut D hg base (Fin.last k) false := by
      change (if consume && flag then _ else _)=_
      rw [ite_eq_left clear]
    have clearFields:=texEpochLaneGuidePutFields D hg base (Fin.last k) false
    rw [eq]
    refine ⟨?_,clearFields.2.2.1.trans lp,?_,?_,?_⟩
    · intro j
      unfold texActualSharedUnitLaneMaterial
      rw [clearFields.2.2.2]
      exact data j
    · rw [ite_eq_left coin]
      exact clearFields.1
    · intro j ne
      exact (clearFields.2.1 j ne).trans (guide j)
    · have oldObs : (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (texEpochLaneGuidePut D hg base (Fin.last k) false)).2=
          (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr base).2 := by
        unfold texActualSharedUnitStationaryObserverMaterial
        dsimp only
        rw [clearFields.2.2.2]
      exact oldObs.trans obs
  · have eq : out=base := by
      change (if consume && flag then _ else _)=_
      rw [ite_eq_right clear]
    rw [eq]
    refine ⟨data,lp,?_,fun j _=>guide j,obs⟩
    rw [guide (Fin.last k)]
    cases hc : consume
    · rfl
    · have ff : flag=false := by
        cases h : flag
        · rfl
        · exact (clear (by simp [hc,h])).elim
      exact ff
end TwoTapes.Physical.Preparation
