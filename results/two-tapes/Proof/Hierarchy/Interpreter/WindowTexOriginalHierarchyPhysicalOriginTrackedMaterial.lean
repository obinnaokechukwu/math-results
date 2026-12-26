module
public import WindowTexOriginalHierarchyOrdinaryFieldLiftMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Track on which side of a physically tagged origin the
generator's actual output head lies. Only the row leaving
the origin can change the side; landing at the origin is
allowed with either stored side. -/
def texHierarchyPhysicalOriginSideUpdateMaterial (side tag : Bool) (move : Motion):Bool:=
  if tag then
    match move with
    | .left=>false
    | .stay=>side
    | .right=>true
  else side

theorem texHierarchyPhysicalOriginSideStepMaterial (home h : Int) (side : Bool) (move : Motion)
    (left : h<home → side=false) (right : home<h → side=true):
    let next:=h+move.offset
    let tag:=decide (h=home)
    let sideNext:=texHierarchyPhysicalOriginSideUpdateMaterial side tag move
    (next<home → sideNext=false) ∧ (home<next → sideNext=true):=by
  intro next tag sideNext
  by_cases atHome : h=home
  · subst h
    cases move <;> simp [next,tag,sideNext,texHierarchyPhysicalOriginSideUpdateMaterial,Motion.offset] <;> omega
  · have tagFalse : tag=false:=by simp [tag,atHome]
    have sideHeld : sideNext=side:=by simp [sideNext,texHierarchyPhysicalOriginSideUpdateMaterial,tagFalse]
    rw [sideHeld]
    constructor
    · intro below
      apply left
      cases move <;> simp only [next,Motion.offset] at below <;> omega
    · intro above
      apply right
      cases move <;> simp only [next,Motion.offset] at above <;> omega

def texHierarchyPhysicalOriginProjectMaterial {p : Nat} {Q Γ : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Q×Bool) (Γ×Bool)):
    TexHierarchyOrdinaryConfigurationMaterial p Q Γ:=
  ⟨c.state.1,c.heads,fun z=>(c.tape z).1⟩

def texHierarchyPhysicalOriginTrackedTableMaterial {p : Nat} {Q Γ : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Γ) (output : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Q×Bool) (Γ×Bool):=
  fun q xs=>
    let row:=T q.1 (fun i=>(xs i).1)
    ⟨⟨row.state,texHierarchyPhysicalOriginSideUpdateMaterial q.2 (xs output).2 (row.move output)⟩,
      fun i=>⟨row.write i,(xs i).2⟩,row.move⟩

theorem texHierarchyPhysicalOriginTrackedStepMaterial {p : Nat} {Q Γ : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Γ) (output : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Q×Bool) (Γ×Bool)):
    let out:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalOriginTrackedTableMaterial T output) c
    texHierarchyPhysicalOriginProjectMaterial out=texHierarchyOrdinaryStepMaterial T (texHierarchyPhysicalOriginProjectMaterial c) ∧
      (∀ i z,(out.tape (i,z)).2=(c.tape (i,z)).2) ∧
      out.state.2=texHierarchyPhysicalOriginSideUpdateMaterial c.state.2 (c.tape (output,c.heads output)).2
        ((T c.state.1 (fun i=>(c.tape (i,c.heads i)).1)).move output):=by
  intro out
  let row:=T c.state.1 (fun i=>(c.tape (i,c.heads i)).1)
  have full : out=⟨⟨row.state,texHierarchyPhysicalOriginSideUpdateMaterial c.state.2 (c.tape (output,c.heads output)).2 (row.move output)⟩,
    fun i=>c.heads i+(row.move i).offset,
    fun z=>if z.2=c.heads z.1 then (row.write z.1,(c.tape (z.1,c.heads z.1)).2) else c.tape z⟩:=rfl
  have small : texHierarchyOrdinaryStepMaterial T (texHierarchyPhysicalOriginProjectMaterial c)=
    ⟨row.state,fun i=>c.heads i+(row.move i).offset,
      fun z=>if z.2=c.heads z.1 then row.write z.1 else (c.tape z).1⟩:=rfl
  refine ⟨?_,?_,?_⟩
  · rw [full,small]
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · rfl
    · rfl
    · funext z
      rcases z with ⟨i,z⟩
      change (if z=c.heads i then (row.write i,(c.tape (i,c.heads i)).2) else c.tape (i,z)).1=
        if z=c.heads i then row.write i else (c.tape (i,z)).1
      by_cases here : z=c.heads i <;> simp [here]
  · intro i z
    rw [full]
    change (if z=c.heads i then (row.write i,(c.tape (i,c.heads i)).2) else c.tape (i,z)).2=(c.tape (i,z)).2
    by_cases here : z=c.heads i <;> simp [here]
  · rfl

/-- The actual generator tape contents and state project
exactly; its unique physical origin tag is preserved and
the signed side description remains valid after every tick. -/
theorem texHierarchyPhysicalOriginTrackedRunMaterial {p : Nat} {Q Γ : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Γ) (output : Fin p) (home : Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Q×Bool) (Γ×Bool))
    (origin : ∀ z,(c.tape (output,z)).2=decide (z=home))
    (left : c.heads output<home → c.state.2=false)
    (right : home<c.heads output → c.state.2=true)
    (t : Nat):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalOriginTrackedTableMaterial T output)) t c
    texHierarchyPhysicalOriginProjectMaterial out=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t (texHierarchyPhysicalOriginProjectMaterial c) ∧
    (∀ i z,(out.tape (i,z)).2=(c.tape (i,z)).2) ∧
    (out.heads output<home → out.state.2=false) ∧ (home<out.heads output → out.state.2=true) ∧
    c.heads output-Int.ofNat t≤out.heads output ∧ out.heads output≤c.heads output+Int.ofNat t:=by
  induction t generalizing c with
  | zero=>
    refine ⟨rfl,fun _ _=>rfl,left,right,?_,?_⟩
    · change c.heads output-0≤c.heads output
      simpa only [Int.sub_zero] using (Int.le_refl (c.heads output))
    · change c.heads output≤c.heads output+0
      simpa only [Int.add_zero] using (Int.le_refl (c.heads output))
  | succ t ih=>
    let next:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalOriginTrackedTableMaterial T output) c
    obtain ⟨step,tagHeld,sideUpdate⟩:=texHierarchyPhysicalOriginTrackedStepMaterial T output c
    let row:=T c.state.1 (fun i=>(c.tape (i,c.heads i)).1)
    have hNext : next.heads output=c.heads output+(row.move output).offset:=rfl
    have nextOrigin : ∀ z,(next.tape (output,z)).2=decide (z=home):=fun z=>(tagHeld output z).trans (origin z)
    have sides := texHierarchyPhysicalOriginSideStepMaterial home (c.heads output) c.state.2 (row.move output) left right
    have update : next.state.2=texHierarchyPhysicalOriginSideUpdateMaterial c.state.2 (decide (c.heads output=home)) (row.move output):=by
      rw [←origin (c.heads output)]
      exact sideUpdate
    have nextLeft : next.heads output<home → next.state.2=false:=by
      intro h
      rw [update]
      exact sides.1 (by rw [←hNext];exact h)
    have nextRight : home<next.heads output → next.state.2=true:=by
      intro h
      rw [update]
      exact sides.2 (by rw [←hNext];exact h)
    obtain ⟨prior,priorTags,L,R,lo,hi⟩:=ih next nextOrigin nextLeft nextRight
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalOriginTrackedTableMaterial T output)) t next
    have lower : c.heads output-1≤next.heads output:=by
      rw [hNext];cases row.move output <;> simp only [Motion.offset] <;> omega
    have upper : next.heads output≤c.heads output+1:=by
      rw [hNext];cases row.move output <;> simp only [Motion.offset] <;> omega
    refine ⟨?_,fun i z=>(priorTags i z).trans (tagHeld i z),L,R,?_,?_⟩
    · change texHierarchyPhysicalOriginProjectMaterial out=
        texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
          (texHierarchyOrdinaryStepMaterial T (texHierarchyPhysicalOriginProjectMaterial c))
      rw [prior,step]
    · change c.heads output-Int.ofNat (t+1)≤out.heads output
      have cast : Int.ofNat (t+1)=Int.ofNat t+1:=rfl
      have lo' : next.heads output-Int.ofNat t≤out.heads output:=lo
      calc
        _=(c.heads output-1)-Int.ofNat t:=by rw [cast];omega
        _≤next.heads output-Int.ofNat t:=by omega
        _≤_:=lo'
    · change out.heads output≤c.heads output+Int.ofNat (t+1)
      have cast : Int.ofNat (t+1)=Int.ofNat t+1:=rfl
      have hi' : out.heads output≤next.heads output+Int.ofNat t:=hi
      calc
        _≤next.heads output+Int.ofNat t:=hi'
        _≤(c.heads output+1)+Int.ofNat t:=by omega
        _=_:=by rw [cast];omega

end TwoTapes.Physical.Preparation
