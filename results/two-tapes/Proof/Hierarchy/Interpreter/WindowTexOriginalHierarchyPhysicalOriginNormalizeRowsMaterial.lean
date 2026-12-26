module
public import WindowTexOriginalHierarchyPhysicalOriginReturnMaterial
public import WindowTexOriginalHierarchyPhysicalAlphabetClockPrepMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- General output-origin convention: the original actual
finite Γ clock-maker writes its mark string beginning at
the designated original output-tape home. Its terminal
output head may be anywhere. -/
structure TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial (p : Nat) (Q Γ : Type)
    (g : Nat → Nat) (gp : 0<p) where
  table : TexHierarchyOrdinaryTableMaterial p Q Γ
  entry : Q
  stop : Q
  output : Fin p
  mark : Γ
  blank : Γ
  apart : mark≠blank
  constant : Nat
  measured : ∀ (n : Nat),0<n → ∀ c : TexHierarchyOrdinaryConfigurationMaterial p Q Γ,
    c.state=entry →
    (∀ z,c.tape (⟨0,gp⟩,z)=if c.heads ⟨0,gp⟩≤z∧z<c.heads ⟨0,gp⟩+Int.ofNat n then mark else blank) →
    (∀ i,i≠⟨0,gp⟩ → ∀ z,c.tape (i,z)=blank) →
    ∃ paid≤constant*g n,
      let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial table) paid c
      out.state=stop ∧
      (∀ i≤g n,out.tape (output,c.heads output+Int.ofNat i)=if i<g n then mark else blank) ∧
      (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial table) t c).state≠stop)

def texHierarchyPhysicalOriginStampTableMaterial {p : Nat} {Γ : Type} (output : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 2) (Γ×Bool):=
  fun q xs=>
    if q=0 then ⟨1,fun i=>if i=output then ((xs i).1,true) else xs i,fun _=>.stay⟩
    else ⟨q,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalOriginStampMaterial {p : Nat} {Γ : Type} (output : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 2) (Γ×Bool)) (entry : c.state=0)
    (fresh : ∀ i z,(c.tape (i,z)).2=false):
    let out:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalOriginStampTableMaterial output) c
    out.state=1 ∧ out.heads=c.heads ∧
    (∀ i z,(out.tape (i,z)).1=(c.tape (i,z)).1) ∧
    (∀ i z,(out.tape (i,z)).2=decide (i=output∧z=c.heads output)):=by
  intro out
  have row : texHierarchyPhysicalOriginStampTableMaterial output c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,fun i=>if i=output then ((c.tape (i,c.heads i)).1,true) else c.tape (i,c.heads i),fun _=>.stay⟩:=by
    unfold texHierarchyPhysicalOriginStampTableMaterial
    rw [entry]
    rfl
  have actual : out=⟨1,c.heads,fun z=>if z.1=output∧z.2=c.heads output then ((c.tape z).1,true) else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    rw [row]
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · rfl
    · funext i;exact Int.add_zero _
    · funext z
      rcases z with ⟨i,z⟩
      change (if z=c.heads i then if i=output then ((c.tape (i,c.heads i)).1,true) else c.tape (i,c.heads i) else c.tape (i,z))=_
      by_cases atOut : i=output
      · subst i
        by_cases atHome : z=c.heads output <;> simp [atHome]
      · by_cases here : z=c.heads i <;> simp [here,atOut]
  rw [actual]
  refine ⟨rfl,rfl,?_,?_⟩
  · intro i z
    change (if i=output∧z=c.heads output then ((c.tape (i,z)).1,true) else c.tape (i,z)).1=_
    by_cases here : i=output∧z=c.heads output <;> simp [here]
  · intro i z
    change (if i=output∧z=c.heads output then ((c.tape (i,z)).1,true) else c.tape (i,z)).2=_
    by_cases here : i=output∧z=c.heads output <;> simp [here,fresh]

def texHierarchyPhysicalOriginStampGateMaterial {Q : Type} (entry : Q) (q : Fin 2):Option (Q×Bool):=
  if q=1 then some (entry,false) else none

def texHierarchyPhysicalOriginTrackedGateMaterial {Q : Type} [DecidableEq Q] (stop : Q)
    (q : Fin 2⊕(Q×Bool)):Option (Bool⊕Unit):=
  match q with
  | .inl _=>none
  | .inr st=>if st.1=stop then some (.inl st.2) else none

abbrev TexHierarchyPhysicalOriginNormalControlMaterial (Q : Type):= (Fin 2⊕(Q×Bool))⊕(Bool⊕Unit)

def texHierarchyPhysicalOriginStampedGeneratorMaterial {p : Nat} {Q Γ : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Γ) (entry : Q) (output : Fin p):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalOriginStampTableMaterial output)
    (texHierarchyPhysicalOriginTrackedTableMaterial T output) (texHierarchyPhysicalOriginStampGateMaterial entry)

def texHierarchyPhysicalOriginNormalizedTableMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q]
    (T : TexHierarchyOrdinaryTableMaterial p Q Γ) (entry stop : Q) (output : Fin p):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalOriginStampedGeneratorMaterial T entry output)
    (texHierarchyPhysicalOriginReturnTableMaterial output) (texHierarchyPhysicalOriginTrackedGateMaterial stop)

end TwoTapes.Physical.Preparation
