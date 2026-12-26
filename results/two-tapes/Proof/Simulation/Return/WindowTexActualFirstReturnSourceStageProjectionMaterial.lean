module
public import WindowUnaryStationarySourceDrivenCopy
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Physical B→A returned-record staging. Only the actual B record
end stops the fixed table. A's previous slot edge is not read for
control; it is reauthored to the exact returned-record edge. The
physical B word is echoed, including all raw metadata. -/
def texActualFirstReturnSourceStageTableMaterial {a b p h : Nat}
    (hp : 0<p) (viewA : Fin a≃Fin (2*(p*h)))
    (dataB : Fin b→Fin p) (endB : Fin b→Fin 2) : Table 2 a b :=
  fun q x y=>if q=0 then
    let edge:=endB y
    let w:=viewA.symm (stationaryTaggedSlotPut hp (viewA x) (dataB y) edge)
    if edge=1 then ⟨1,w,y,.stay,.stay⟩ else ⟨0,w,y,.right,.right⟩
  else ⟨q,x,y,.stay,.stay⟩

def texActualFirstReturnSourceStageProjectMaterial {a b p h : Nat}
    (viewA : Fin a≃Fin (2*(p*h))) (dataB : Fin b→Fin p) (endB : Fin b→Fin 2)
    (c : Configuration 2 a b) : Configuration 2 (2*(p*h)) (2*p) :=
  ⟨c.state,fun z=>viewA (c.tapeA z),fun z=>stationarySlotWord (endB (c.tapeB z)) (dataB (c.tapeB z)),c.headA,c.headB⟩

theorem texActualFirstReturnSourceStageProjectionMaterial {a b p h : Nat}
    (hp : 0<p) (viewA : Fin a≃Fin (2*(p*h)))
    (dataB : Fin b→Fin p) (endB : Fin b→Fin 2)
    (c : Configuration 2 a b) :
    let T:=texActualFirstReturnSourceStageTableMaterial hp viewA dataB endB
    let project:=texActualFirstReturnSourceStageProjectMaterial viewA dataB endB
    let P:=stationarySourceDrivenCopy (h:=h) hp (fun w : Fin p=>w)
    (∀ t,project (run T c t)=run P (project c) t) ∧
    (∀ t,(run T c t).tapeB=c.tapeB) := by
  intro T project P
  have echo {d : Nat} (f : Int→Fin d) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases eq:i=z
    · subst i
      simp [overwrite]
    · simp [overwrite,eq]
  have one (d : Configuration 2 a b) : project (step T d)=step P (project d) ∧ (step T d).tapeB=d.tapeB := by
    let y:=d.tapeB d.headB
    have eqA (w : Fin a) :
        (fun z=>viewA (overwrite d.tapeA d.headA w z))=
          overwrite (fun z=>viewA (d.tapeA z)) d.headA (viewA w) := by
      funext z
      by_cases e:z=d.headA
      · rw [e,overwrite,ite_eq_left rfl,overwrite,ite_eq_left rfl]
      · rw [overwrite,ite_eq_right e,overwrite,ite_eq_right e]
    by_cases live : d.state=0
    · by_cases stop : endB y=1
      · simp only [project,texActualFirstReturnSourceStageProjectMaterial,T,texActualFirstReturnSourceStageTableMaterial,
          P,stationarySourceDrivenCopy,step,live,ite_true,stop,stationarySlotOld_word,stationarySlotPayload_word,
          Equiv.apply_symm_apply,echo,Motion.delta,Int.add_zero,eqA,y]
        have stopEq : endB (d.tapeB d.headB)=1 := stop
        have packedEcho : overwrite (fun z=>stationarySlotWord (endB (d.tapeB z)) (dataB (d.tapeB z))) d.headB
            (stationarySlotWord (1:Fin 2) (dataB (d.tapeB d.headB)))=
            (fun z=>stationarySlotWord (endB (d.tapeB z)) (dataB (d.tapeB z))) := by
          rw [←stopEq]
          exact echo _ _
        refine ⟨?_,True.intro⟩
        rw [packedEcho]
      · simp only [project,texActualFirstReturnSourceStageProjectMaterial,T,texActualFirstReturnSourceStageTableMaterial,
          P,stationarySourceDrivenCopy,step,live,ite_true,stop,ite_false,stationarySlotOld_word,stationarySlotPayload_word,
          Equiv.apply_symm_apply,echo,Motion.delta,eqA,y]
        exact ⟨True.intro,True.intro⟩
    · simp only [project,texActualFirstReturnSourceStageProjectMaterial,T,texActualFirstReturnSourceStageTableMaterial,
        P,stationarySourceDrivenCopy,step,live,ite_false,echo,Motion.delta,Int.add_zero]
      exact ⟨True.intro,True.intro⟩
  constructor
  · intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change project (step T (run T c t))=step P (run P (project c) t)
      rw [(one (run T c t)).1,ih]
  · intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (step T (run T c t)).tapeB=c.tapeB
      exact (one (run T c t)).2.trans ih

end TwoTapes.Physical.Preparation
