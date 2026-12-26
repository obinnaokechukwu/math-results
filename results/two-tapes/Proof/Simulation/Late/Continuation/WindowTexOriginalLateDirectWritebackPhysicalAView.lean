module
public import WindowTexOriginalDirectActualAFieldOrder
public import WindowUnaryStationarySourceDrivenCopy

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact scan view for the ORIGINAL 11-state selected-stationary writer.
Its legacy outer stopping digit now reads the independently authored
physical endpoint; both original tag digits are retained below payload,
not overwritten and not used as a stopping test. -/
def texOriginalLateDirectWritebackAView {p h : Nat} (hp : 0<p) :
    Fin (2*(2*(2*(p*h)))) ≃ Fin (2*(p*(2*(2*h)))) where
  toFun x :=
    let a := texEpochActualSlotSplit (by decide : 0<2) x
    let b := texEpochActualSlotSplit (by decide : 0<2) a.1
    let c := texEpochActualSlotSplit (by decide : 0<2) b.1
    let d := texEpochActualSlotSplit hp c.1
    stationarySlotWord a.2 (stationarySlotWord d.2
      (stationarySlotWord b.2 (stationarySlotWord c.2 d.1)))
  invFun x :=
    let a := texEpochActualSlotSplit (by decide : 0<2) x
    let d := texEpochActualSlotSplit hp a.1
    let b := texEpochActualSlotSplit (by decide : 0<2) d.1
    let c := texEpochActualSlotSplit (by decide : 0<2) b.1
    stationarySlotWord a.2 (stationarySlotWord b.2
      (stationarySlotWord c.2 (stationarySlotWord d.2 c.1)))
  left_inv := by
    intro x
    let A := texEpochActualSlotSplit (b:=2*(2*(p*h))) (by decide : 0<2)
    let B := texEpochActualSlotSplit (b:=2*(p*h)) (by decide : 0<2)
    let C := texEpochActualSlotSplit (b:=p*h) (by decide : 0<2)
    let D := texEpochActualSlotSplit (b:=h) hp
    have a : stationarySlotWord (A x).2 (A x).1=x := A.symm_apply_apply x
    have b : stationarySlotWord (B (A x).1).2 (B (A x).1).1=(A x).1 := B.symm_apply_apply _
    have c : stationarySlotWord (C (B (A x).1).1).2 (C (B (A x).1).1).1=(B (A x).1).1 := C.symm_apply_apply _
    have d : stationarySlotWord (D (C (B (A x).1).1).1).2 (D (C (B (A x).1).1).1).1=(C (B (A x).1).1).1 := D.symm_apply_apply _
    change stationarySlotWord _ (stationarySlotWord _ (stationarySlotWord _ _))=x
    simp only [texEpochActualSlotSplit,Equiv.coe_fn_mk,stationarySlotPayload_word,stationarySlotOld_word]
    change stationarySlotWord (A x).2 (stationarySlotWord (B (A x).1).2
      (stationarySlotWord (C (B (A x).1).1).2
        (stationarySlotWord (D (C (B (A x).1).1).1).2 (D (C (B (A x).1).1).1).1)))=x
    rw [d,c,b,a]
  right_inv := by
    intro x
    let A := texEpochActualSlotSplit (b:=p*(2*(2*h))) (by decide : 0<2)
    let D := texEpochActualSlotSplit (b:=2*(2*h)) hp
    let B := texEpochActualSlotSplit (b:=2*h) (by decide : 0<2)
    let C := texEpochActualSlotSplit (b:=h) (by decide : 0<2)
    have a : stationarySlotWord (A x).2 (A x).1=x := A.symm_apply_apply x
    have d : stationarySlotWord (D (A x).1).2 (D (A x).1).1=(A x).1 := D.symm_apply_apply _
    have b : stationarySlotWord (B (D (A x).1).1).2 (B (D (A x).1).1).1=(D (A x).1).1 := B.symm_apply_apply _
    have c : stationarySlotWord (C (B (D (A x).1).1).1).2 (C (B (D (A x).1).1).1).1=(B (D (A x).1).1).1 := C.symm_apply_apply _
    change stationarySlotWord _ (stationarySlotWord _ (stationarySlotWord _ _))=x
    simp only [texEpochActualSlotSplit,Equiv.coe_fn_mk,stationarySlotPayload_word,stationarySlotOld_word]
    change stationarySlotWord (A x).2 (stationarySlotWord (D (A x).1).2
      (stationarySlotWord (B (D (A x).1).1).2
        (stationarySlotWord (C (B (D (A x).1).1).1).2 (C (B (D (A x).1).1).1).1)))=x
    rw [c,b,d,a]

theorem texOriginalLateDirectWritebackAViewFields {p h : Nat} (hp : 0<p)
    (x : Fin (2*(2*(2*(p*h))))) :
    let y := texOriginalLateDirectWritebackAView hp x
    let a := stationarySlotOld (by decide : 0<2) x
    let b := stationarySlotOld (by decide : 0<2) a
    let c := stationarySlotOld (by decide : 0<2) b
    stationaryTaggedSlotLast y=stationarySlotPayload (by decide : 0<2) x ∧
    stationaryTaggedSlotData hp y=stationarySlotPayload hp c ∧
    stationaryTaggedSlotOld hp y=
      stationarySlotWord (stationarySlotPayload (by decide : 0<2) a)
        (stationarySlotWord (stationarySlotPayload (by decide : 0<2) b) (stationarySlotOld hp c)) := by
  intro y a b c
  change stationarySlotPayload (by decide : 0<2) y=_ ∧
    stationarySlotPayload hp (stationarySlotOld (by decide : 0<2) y)=_ ∧
    stationarySlotOld hp (stationarySlotOld (by decide : 0<2) y)=_
  have view : y=stationarySlotWord (stationarySlotPayload (by decide : 0<2) x)
      (stationarySlotWord (stationarySlotPayload hp c)
        (stationarySlotWord (stationarySlotPayload (by decide : 0<2) a)
          (stationarySlotWord (stationarySlotPayload (by decide : 0<2) b) (stationarySlotOld hp c)))) := rfl
  rw [view]
  simp only [stationarySlotPayload_word,stationarySlotOld_word]
  exact ⟨True.intro,True.intro,True.intro⟩

end TwoTapes.Physical.Preparation
