module
public import WindowTexOriginalHierarchyPhysicalOriginNormalizeRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The genuine generator is preceded by one actual origin
stamp and one measured phase seam. Its exact first stop
has the original output word at the physically tagged home,
with side and displacement certificates of its actual head. -/
theorem texHierarchyPhysicalOriginStampedGenMeasuredMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial p Q Γ g gp)
    (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 2) (Γ×Bool)) (entry : c.state=0)
    (input : ∀ z,(c.tape (⟨0,gp⟩,z)).1=if c.heads ⟨0,gp⟩≤z∧z<c.heads ⟨0,gp⟩+Int.ofNat n then C.mark else C.blank)
    (cold : ∀ i,i≠⟨0,gp⟩ → ∀ z,(c.tape (i,z)).1=C.blank)
    (fresh : ∀ i z,(c.tape (i,z)).2=false):
    let home:=c.heads C.output
    ∃ paid≤C.constant*g n+2,∃ genPaid≤C.constant*g n,paid=genPaid+2 ∧
      let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalOriginStampedGeneratorMaterial C.table C.entry C.output)) paid
        (texHierarchyOrdinaryRetagMaterial Sum.inl c)
      ∃ side : Bool,out.state=.inr (C.stop,side) ∧
      (∀ i≤g n,(out.tape (C.output,home+Int.ofNat i)).1=if i<g n then C.mark else C.blank) ∧
      (∀ i z,(out.tape (i,z)).2=decide (i=C.output∧z=home)) ∧
      (out.heads C.output<home → side=false) ∧ (home<out.heads C.output → side=true) ∧
      home-Int.ofNat genPaid≤out.heads C.output ∧ out.heads C.output≤home+Int.ofNat genPaid ∧
      (∀ t<paid,texHierarchyPhysicalOriginTrackedGateMaterial C.stop
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
          (texHierarchyPhysicalOriginStampedGeneratorMaterial C.table C.entry C.output)) t
          (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state=none):=by
  intro home
  let A:=texHierarchyPhysicalOriginStampTableMaterial (Γ:=Γ) C.output
  let B:=texHierarchyPhysicalOriginTrackedTableMaterial C.table C.output
  let mid:=texHierarchyOrdinaryStepMaterial A c
  obtain ⟨done,heads,symbols,tags⟩:=texHierarchyPhysicalOriginStampMaterial C.output c entry fresh
  have early : ∀ i<1,texHierarchyPhysicalOriginStampGateMaterial C.entry
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) i c).state=none:=by
    intro i hi
    have zero : i=0:=by omega
    subst i
    change texHierarchyPhysicalOriginStampGateMaterial C.entry c.state=none
    rw [entry];rfl
  have hit : texHierarchyPhysicalOriginStampGateMaterial C.entry mid.state=some (C.entry,false):=by
    rw [show mid.state=1 from done];rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Q×Bool) (Γ×Bool):=⟨(C.entry,false),mid.heads,mid.tape⟩
  let small:=texHierarchyPhysicalOriginProjectMaterial next
  have smallHead : small.heads=c.heads:=heads
  have chart : ∀ z,small.tape (⟨0,gp⟩,z)=if small.heads ⟨0,gp⟩≤z∧z<small.heads ⟨0,gp⟩+Int.ofNat n then C.mark else C.blank:=by
    intro z;rw [smallHead];exact (symbols _ z).trans (input z)
  have other : ∀ i,i≠⟨0,gp⟩ → ∀ z,small.tape (i,z)=C.blank:=fun i hi z=>(symbols i z).trans (cold i hi z)
  obtain ⟨genPaid,cost,term,marks,first⟩:=C.measured n positive small rfl chart other
  have origin : ∀ z,(next.tape (C.output,z)).2=decide (z=home):=by
    intro z
    have eq:=tags C.output z
    change (next.tape (C.output,z)).2=decide (z=home)
    simpa using eq
  have head : next.heads C.output=home:=congrFun heads C.output
  have left : next.heads C.output<home → next.state.2=false:=by rw [head];omega
  have right : home<next.heads C.output → next.state.2=true:=by rw [head];omega
  obtain ⟨proj,tagHeld,L,R,lo,hi⟩:=texHierarchyPhysicalOriginTrackedRunMaterial C.table C.output home next origin left right genPaid
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) genPaid next
  let paid:=1+1+genPaid
  let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
    (texHierarchyPhysicalOriginStampedGeneratorMaterial C.table C.entry C.output)) paid
    (texHierarchyOrdinaryRetagMaterial Sum.inl c)
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B (texHierarchyPhysicalOriginStampGateMaterial C.entry)
      c 1 genPaid (C.entry,false) early hit
  let side:=final.state.2
  have state : final.state=(C.stop,side):=by
    apply Prod.ext
    · exact (congrArg (fun x=>x.state) proj).trans term
    · rfl
  refine ⟨paid,?_,genPaid,cost,?_,side,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [paid];omega
  · dsimp only [paid];omega
  · change out.state=.inr (C.stop,side)
    rw [actual];exact congrArg Sum.inr state
  · intro i hiI
    change (out.tape (C.output,home+Int.ofNat i)).1=if i<g n then C.mark else C.blank
    rw [actual]
    have mark:=marks i hiI
    rw [smallHead] at mark
    exact (congrArg (fun x=>x.tape (C.output,home+Int.ofNat i)) proj).trans mark
  · intro i z
    change (out.tape (i,z)).2=decide (i=C.output∧z=home)
    rw [actual]
    exact (tagHeld i z).trans (tags i z)
  · change out.heads C.output<home → side=false
    rw [actual];exact L
  · change home<out.heads C.output → side=true
    rw [actual];exact R
  · change home-Int.ofNat genPaid≤out.heads C.output
    rw [actual];rw [←head];exact lo
  · change out.heads C.output≤home+Int.ofNat genPaid
    rw [actual];rw [←head];exact hi
  · intro t ht
    have noRight : ∀ j<genPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) j next).state.1≠C.stop:=by
      intro j hj bad
      have pr:=(texHierarchyPhysicalOriginTrackedRunMaterial C.table C.output home next origin left right j).1
      exact first j hj ((congrArg (fun x=>x.state) pr).symm.trans bad)
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
      (texHierarchyPhysicalOriginStampedGeneratorMaterial C.table C.entry C.output)) t
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state
    change texHierarchyPhysicalOriginTrackedGateMaterial C.stop st=none
    cases eq:st with
    | inl _=>rfl
    | inr q=>
      have neq : q.1≠C.stop:=by
        intro bad
        exact (texHierarchyOrdinaryPhaseFirstMaterial A B (texHierarchyPhysicalOriginStampGateMaterial C.entry)
          c 1 genPaid (C.entry,false) early hit (fun state=>state.1=C.stop) (fun j hj=>noRight j hj) t ht)
          ⟨q,eq,bad⟩
      simp [texHierarchyPhysicalOriginTrackedGateMaterial,neq]

end TwoTapes.Physical.Preparation
