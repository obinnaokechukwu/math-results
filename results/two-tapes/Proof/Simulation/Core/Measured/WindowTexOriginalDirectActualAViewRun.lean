module
public import WindowTexOriginalDirectActualAFieldOrder
public import WindowTexActualDetectorDonorHeaderFields

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Run a compact-view row on the actual fixed original A word. The
physical write is encoded back through the inverse of the exact radix
view, never cast by a cardinal equality. -/
def texOriginalDirectAViewTable {q a v b : Nat} (view : Fin a ≃ Fin v)
    (T : Table q v b) : Table q a b :=
  fun q x y =>
    let row := T q (view x) y
    ⟨row.state,view.symm row.writeA,row.writeB,row.moveA,row.moveB⟩

def texOriginalDirectAViewConfiguration {q a v b : Nat} (view : Fin a ≃ Fin v)
    (x : Configuration q a b) : Configuration q v b :=
  ⟨x.state,(fun z=>view (x.tapeA z)),x.tapeB,x.headA,x.headB⟩

theorem texOriginalDirectAViewStep {q a v b : Nat} (view : Fin a ≃ Fin v)
    (T : Table q v b) (x : Configuration q a b) :
    texOriginalDirectAViewConfiguration view (step (texOriginalDirectAViewTable view T) x)=
      step T (texOriginalDirectAViewConfiguration view x) := by
  let row := T x.state (view (x.tapeA x.headA)) (x.tapeB x.headB)
  have wr : (fun z=>view (overwrite x.tapeA x.headA (view.symm row.writeA) z))=
      overwrite (fun z=>view (x.tapeA z)) x.headA row.writeA := by
    funext z
    by_cases h : z=x.headA
    · subst z
      simp only [overwrite,ite_true,Equiv.apply_symm_apply]
    · simp only [overwrite,ite_eq_right h]
  exact congrArg (fun f : Int → Fin v =>
    (⟨row.state,f,overwrite x.tapeB x.headB row.writeB,x.headA+row.moveA.delta,
      x.headB+row.moveB.delta⟩ : Configuration q v b)) wr

theorem texOriginalDirectAViewRun {q a v b : Nat} (view : Fin a ≃ Fin v)
    (T : Table q v b) (x : Configuration q a b) (t : Nat) :
    texOriginalDirectAViewConfiguration view (run (texOriginalDirectAViewTable view T) x t)=
      run T (texOriginalDirectAViewConfiguration view x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change texOriginalDirectAViewConfiguration view
      (step (texOriginalDirectAViewTable view T) (run (texOriginalDirectAViewTable view T) x t))=_
    exact (texOriginalDirectAViewStep view T _).trans (congrArg (step T) ih)

/-- The corrected-exponent A writer uses the literal old donor field
under the one additional genuinely active endpoint. Both original tag
layers and the additional endpoint are held; this is one fixed word. -/
def texOriginalActualAWriteCorrectedDonor {p h : Nat} (hp : 0<p) (hh : 0<h)
    (x : Fin (2*TexOriginalDirectDonorA p h)) (first last : Bool) :
    Fin (2*TexOriginalDirectDonorA p h) :=
  stationarySlotWord (stationarySlotPayload (by decide : 0<2) x)
    (texOriginalDirectDonorPut hp hh (stationarySlotOld (by decide : 0<2) x) first last)

theorem texOriginalActualAWriteCorrectedDonorFields {p h : Nat} (hp : 0<p) (hh : 0<h)
    (x : Fin (2*TexOriginalDirectDonorA p h)) (first last : Bool) :
    let z := texOriginalActualAWriteCorrectedDonor hp hh x first last
    let raw := stationarySlotOld (by decide : 0<2) x
    let raw' := stationarySlotOld (by decide : 0<2) z
    let H := texChildHeaderPackedWriter hh
    stationarySlotPayload (by decide : 0<2) z=stationarySlotPayload (by decide : 0<2) x ∧
    texOriginalDirectEndpointBit raw'=texOriginalDirectEndpointBit raw ∧
    stationaryTaggedSlotLast (texOriginalDirectEndpointOld raw')=
      stationaryTaggedSlotLast (texOriginalDirectEndpointOld raw) ∧
    stationaryTaggedSlotData hp (texOriginalDirectEndpointOld raw')=
      stationaryTaggedSlotData hp (texOriginalDirectEndpointOld raw) ∧
    H.preserved (texOriginalDirectDonorField hp raw')=H.preserved (texOriginalDirectDonorField hp raw) ∧
    H.token (texOriginalDirectDonorField hp raw')=true ∧
    H.first (texOriginalDirectDonorField hp raw')=first ∧ H.last (texOriginalDirectDonorField hp raw')=last := by
  intro z raw raw' H
  have top : stationarySlotPayload (by decide : 0<2) z=stationarySlotPayload (by decide : 0<2) x :=
    stationarySlotPayload_word (by decide) _ _
  have old : raw'=texOriginalDirectDonorPut hp hh raw first last :=
    stationarySlotOld_word (by decide) _ _
  refine ⟨top,?_⟩
  rw [old]
  exact texOriginalDirectDonorPutFields hp hh raw first last

end TwoTapes.Physical.Preparation
