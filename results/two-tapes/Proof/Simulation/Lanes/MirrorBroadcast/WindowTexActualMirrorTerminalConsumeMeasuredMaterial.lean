module
public import WindowTexActualMirrorTerminalConsumeRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The genuine initial mirror seek has exactly the original paid
duration and reached heads. Before its actual terminal tick, the
new consuming candidate equals the measured old read-only run at
every tick; that final already-paid row consumes only the two
temporary authored guide flags. Every other B cell is byte-identical,
all original raw B data and every logical guide are retained.
No additional row, motion, assumed return, or prior freshness is
claimed. The unique actual mirror chart is a real inlet from the
separate selected clean startup theorem. -/
theorem texActualMirrorTerminalConsumeMeasuredMaterial {a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b))
    (entry : c.state=0) (right : Int) (order : c.headB≤right)
    (chart : ∀ z,c.headB≤z → z≤right → texEpochMirrorHighMarker D hg (c.tapeB z)=decide (z=right))
    (ownsA ownsB : Int→Prop) (parked : ownsA c.headA)
    (lease : ∀ z,c.headB≤z → z≤right → ownsB z) :
    let old:=texOriginalRetainedSeekParentRight (a:=a) (texEpochMirrorHighMarker D hg)
    let T:=texActualMirrorTerminalConsumeSeekMaterial (a:=a) (b:=b) D hg
    let Q:=run old c
    let R:=run T c
    let paid:=(right-c.headB).toNat+1
    let out:=R paid
    (∀ t<paid,R t=Q t) ∧
    (∀ t<paid,(R t).state≠1) ∧
    out=⟨1,c.tapeA,overwrite c.tapeB right (texEpochTemporaryMirrorConsumeMaterial D hg (c.tapeB right)),c.headA,right⟩ ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ z,z≠right → out.tapeB z=c.tapeB z) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,∀ j,j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB z) j=
      texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    texEpochRecordLeftRead hg (out.tapeB right)=false ∧
    texEpochLaneGuideRead D hg (out.tapeB right) (Fin.last k)=false ∧
    texEpochMirrorHighMarker D hg (out.tapeB right)=false := by
  intro old T Q R paid out
  have measured:=texOriginalRetainedActualParentRight (texEpochMirrorHighMarker D hg) c entry right order chart ownsA ownsB parked lease
  have paidPos : 0<paid := Nat.succ_pos _
  have oldMode (t : Nat) (ht:t<paid) : (Q t).state=0 := by
    apply Fin.ext
    have cap: (Q t).state.val<2 := (Q t).state.isLt
    have ne:(Q t).state.val≠1 := fun h=>measured.1 t ht (Fin.ext h)
    omega
  have oldFalse (t : Nat) (ht:t+1<paid) :
      texEpochMirrorHighMarker D hg ((Q t).tapeB (Q t).headB)=false := by
    by_cases mark : texEpochMirrorHighMarker D hg ((Q t).tapeB (Q t).headB)=true
    · have hit : (Q (t+1)).state=1 := by
        change (old (Q t).state ((Q t).tapeA (Q t).headA) ((Q t).tapeB (Q t).headB)).state=1
        simp [old,texOriginalRetainedSeekParentRight,oldMode t (by omega),mark]
      exact False.elim (measured.1 (t+1) ht hit)
    · exact Bool.eq_false_of_not_eq_true mark
  have before : ∀ t<paid,R t=Q t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have previous : R t=Q t := ih (by omega)
      change step T (R t)=step old (Q t)
      rw [previous]
      have row :
          T (Q t).state ((Q t).tapeA (Q t).headA) ((Q t).tapeB (Q t).headB)=
          old (Q t).state ((Q t).tapeA (Q t).headA) ((Q t).tapeB (Q t).headB) :=
        (texActualMirrorTerminalConsumeSeekRowMaterial D hg (Q t).state
          ((Q t).tapeA (Q t).headA) ((Q t).tapeB (Q t).headB)).2.2.2.2.2.2 (Or.inr (oldFalse t ht))
      unfold step
      rw [row]
  let t:=paid-1
  have tPaid : t+1=paid := by dsimp [t]; omega
  have tLt : t<paid := by omega
  let x:=Q t
  have mode : x.state=0 := oldMode t tLt
  have oldEnd : Q (t+1)=⟨1,c.tapeA,c.tapeB,c.headA,right⟩ := by
    rw [tPaid]
    exact measured.2.1
  have mark : texEpochMirrorHighMarker D hg (x.tapeB x.headB)=true := by
    by_contra miss
    have no : texEpochMirrorHighMarker D hg (x.tapeB x.headB)=false := Bool.eq_false_of_not_eq_true miss
    have bad : (Q (t+1)).state=0 := by
      change (old x.state (x.tapeA x.headA) (x.tapeB x.headB)).state=0
      simp [old,texOriginalRetainedSeekParentRight,mode,no]
    have hit : (Q (t+1)).state=1 := congrArg Configuration.state oldEnd
    exact (by decide : (0:Fin 2)≠1) (bad.symm.trans hit)
  have echo {n : Nat} (tape : Int→Fin n) (z : Int) : overwrite tape z (tape z)=tape := by
    funext j
    by_cases atZ : j=z <;> simp [overwrite,atZ]
  have rowOld : old x.state (x.tapeA x.headA) (x.tapeB x.headB)=
      ⟨1,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
    simp [old,texOriginalRetainedSeekParentRight,mode,mark]
  have rowNew : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
      ⟨1,x.tapeA x.headA,texEpochTemporaryMirrorConsumeMaterial D hg (x.tapeB x.headB),.stay,.stay⟩ := by
    simp [T,texActualMirrorTerminalConsumeSeekMaterial,mode,mark]
  have oldStep : Q (t+1)=⟨1,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by
    change step old x=_
    unfold step
    rw [rowOld]
    dsimp only
    simp only [echo,Motion.delta,Int.add_zero]
  have oldSame :
      (⟨1,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 2 a (TexEpochRecordGuideSize r*b))=
      ⟨1,c.tapeA,c.tapeB,c.headA,right⟩ := oldStep.symm.trans oldEnd
  have aSame : x.tapeA=c.tapeA := by
    have field := congrArg (fun z : Configuration 2 a (TexEpochRecordGuideSize r*b)=>z.tapeA) oldSame
    exact field
  have bSame : x.tapeB=c.tapeB := by
    have field := congrArg (fun z : Configuration 2 a (TexEpochRecordGuideSize r*b)=>z.tapeB) oldSame
    exact field
  have atA : x.headA=c.headA := by
    have field := congrArg (fun z : Configuration 2 a (TexEpochRecordGuideSize r*b)=>z.headA) oldSame
    exact field
  have atB : x.headB=right := congrArg Configuration.headB oldSame
  have actualEnd :
      out=⟨1,c.tapeA,overwrite c.tapeB right (texEpochTemporaryMirrorConsumeMaterial D hg (c.tapeB right)),c.headA,right⟩ := by
    change R paid=_
    rw [←tPaid]
    change step T (R t)=_
    rw [before t tLt]
    change step T x=_
    unfold step
    rw [rowNew]
    dsimp only
    rw [echo,aSame,bSame,atA,atB]
    simp only [Motion.delta,Int.add_zero]
  have fields:=texEpochTemporaryMirrorConsumeFieldsMaterial D hg (c.tapeB right)
  have bFinal : out.tapeB=overwrite c.tapeB right (texEpochTemporaryMirrorConsumeMaterial D hg (c.tapeB right)) :=
    congrArg Configuration.tapeB actualEnd
  have rightWord : out.tapeB right=texEpochTemporaryMirrorConsumeMaterial D hg (c.tapeB right) := by
    rw [bFinal,overwrite,ite_eq_left rfl]
  have exterior : ∀ z,z≠right → out.tapeB z=c.tapeB z := by
    intro z outside
    rw [bFinal,overwrite,ite_eq_right outside]
  refine ⟨before,?_,actualEnd,?_,exterior,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [before t ht]
    exact measured.1 t ht
  · intro i hi
    by_cases early : i<paid
    · rw [before i early]
      exact measured.2.2 i early.le
    · have eq:i=paid := by omega
      rw [eq]
      change ownsA out.headA ∧ ownsB out.headB
      rw [actualEnd]
      exact ⟨parked,lease right order (Int.le_refl _)⟩
  · intro z
    by_cases hit : z=right
    · rw [hit,rightWord]
      exact fields.2.2.2.1
    · rw [exterior z hit]
  · intro z j other
    by_cases hit : z=right
    · rw [hit,rightWord]
      exact fields.2.2.1 j other
    · rw [exterior z hit]
  · rw [rightWord]
    exact fields.1
  · rw [rightWord]
    exact fields.2.1
  · rw [rightWord]
    exact fields.2.2.2.2

end TwoTapes.Physical.Preparation
