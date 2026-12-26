module
public import WindowTexOriginalHierarchyOrdinaryTranslationMaterial
public import WindowTexOriginalHierarchyPhysicalOriginNormalizeRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The ordinary all-zero-head cold unary input used in the
manuscript's constructibility premise. -/
def texHierarchyPhysicalZeroUnaryMaterial {p : Nat} {Q Γ : Type}
    (gp : 0<p) (entry : Q) (mark blank : Γ) (n : Nat):
    TexHierarchyOrdinaryConfigurationMaterial p Q Γ:=
  ⟨entry,fun _=>0,fun z=>if z.1=⟨0,gp⟩∧0≤z.2∧z.2<Int.ofNat n then mark else blank⟩

/-- Conventional constructibility: a fixed finite ordinary
machine starting cold on the actual zero-origin unary input
produces g(n) marks and blank terminator at its designated
output origin, in O(g(n)) paid physical rows. No restriction
on the final output head coordinate is imposed. -/
structure TexHierarchyPhysicalConventionalClockConstructorMaterial (p : Nat) (Q Γ : Type)
    (g : Nat → Nat) (gp : 0<p) where
  table : TexHierarchyOrdinaryTableMaterial p Q Γ
  entry : Q
  stop : Q
  output : Fin p
  mark : Γ
  blank : Γ
  apart : mark≠blank
  constant : Nat
  measured : ∀ n,0<n → ∃ paid≤constant*g n,
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial table) paid
      (texHierarchyPhysicalZeroUnaryMaterial gp entry mark blank n)
    out.state=stop ∧
    (∀ i≤g n,out.tape (output,Int.ofNat i)=if i<g n then mark else blank) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial table) t
      (texHierarchyPhysicalZeroUnaryMaterial gp entry mark blank n)).state≠stop)

theorem texHierarchyPhysicalZeroUnaryTranslateMaterial {p : Nat} {Q Γ : Type}
    (gp : 0<p) (entry : Q) (mark blank : Γ) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Γ) (initial : c.state=entry)
    (input : ∀ z,c.tape (⟨0,gp⟩,z)=if c.heads ⟨0,gp⟩≤z∧z<c.heads ⟨0,gp⟩+Int.ofNat n then mark else blank)
    (cold : ∀ i,i≠⟨0,gp⟩ → ∀ z,c.tape (i,z)=blank):
    texHierarchyOrdinaryTranslateConfigurationMaterial c.heads (texHierarchyPhysicalZeroUnaryMaterial gp entry mark blank n)=c:=by
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · exact initial.symm
  · funext i
    exact Int.zero_add _
  · funext z
    rcases z with ⟨i,z⟩
    change (if i=⟨0,gp⟩∧0≤z-c.heads i∧z-c.heads i<Int.ofNat n then mark else blank)=c.tape (i,z)
    by_cases onInput : i=⟨0,gp⟩
    · subst i
      rw [input]
      by_cases inside : c.heads ⟨0,gp⟩≤z∧z<c.heads ⟨0,gp⟩+Int.ofNat n
      · have shifted : (⟨0,gp⟩:Fin p)=⟨0,gp⟩∧0≤z-c.heads ⟨0,gp⟩∧z-c.heads ⟨0,gp⟩<Int.ofNat n:=by
          exact ⟨rfl,by omega,by omega⟩
        rw [ite_eq_left shifted,ite_eq_left inside]
      · have shifted : ¬((⟨0,gp⟩:Fin p)=⟨0,gp⟩∧0≤z-c.heads ⟨0,gp⟩∧z-c.heads ⟨0,gp⟩<Int.ofNat n):=by
          intro bad
          have low:=bad.2.1
          have high:=bad.2.2
          exact inside ⟨by omega,by omega⟩
        rw [ite_eq_right shifted,ite_eq_right inside]
    · rw [ite_eq_right (fun h=>onInput h.1)]
      exact (cold i onInput z).symm

/-- Translation of the exact same finite Γ generator is
pure geometry, not a new clock-maker premise. Thus the
standard cold-zero constructibility condition suffices
for the arbitrary initial head-coordinate contract. -/
def texHierarchyPhysicalConventionalToOriginMaterial {p : Nat} {Q Γ : Type}
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalConventionalClockConstructorMaterial p Q Γ g gp):
    TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial p Q Γ g gp where
  table:=C.table
  entry:=C.entry
  stop:=C.stop
  output:=C.output
  mark:=C.mark
  blank:=C.blank
  apart:=C.apart
  constant:=C.constant
  measured:=by
    intro n positive c initial input cold
    obtain ⟨paid,bill,done,marks,first⟩:=C.measured n positive
    let seed:=texHierarchyPhysicalZeroUnaryMaterial gp C.entry C.mark C.blank n
    have same : texHierarchyOrdinaryTranslateConfigurationMaterial c.heads seed=c:=
      texHierarchyPhysicalZeroUnaryTranslateMaterial gp C.entry C.mark C.blank n c initial input cold
    have trace : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial C.table) paid c=
      texHierarchyOrdinaryTranslateConfigurationMaterial c.heads
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial C.table) paid seed):=by
      have h:=texHierarchyOrdinaryTranslateRunMaterial c.heads C.table seed paid
      rw [same] at h
      exact h
    refine ⟨paid,bill,?_,?_,?_⟩
    · rw [trace];exact done
    · intro i hi
      rw [trace]
      change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial C.table) paid seed).tape
        (C.output,c.heads C.output+Int.ofNat i-c.heads C.output)=_
      have address : c.heads C.output+Int.ofNat i-c.heads C.output=Int.ofNat i:=by omega
      rw [address]
      exact marks i hi
    · intro t ht
      have traceT : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial C.table) t c=
        texHierarchyOrdinaryTranslateConfigurationMaterial c.heads
          (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial C.table) t seed):=by
        have h:=texHierarchyOrdinaryTranslateRunMaterial c.heads C.table seed t
        rw [same] at h
        exact h
      rw [traceT]
      exact first t ht

end TwoTapes.Physical.Preparation
