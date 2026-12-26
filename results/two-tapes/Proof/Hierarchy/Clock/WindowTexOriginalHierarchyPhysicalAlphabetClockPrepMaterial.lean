module
public import WindowTexOriginalHierarchyPhysicalClockAlphabetFieldsMaterial
public import WindowTexOriginalHierarchyPhysicalConstructibleClockInputMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The physical clock-maker on arbitrary finite alphabet Γ.
Its constructibility witness is a real measured first stop
from cold unary input. A contiguous output mark word begins
at the actual output head, with its blank terminator. -/
structure TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial (p : Nat) (Q Γ : Type)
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
      (∀ i≤g n,out.tape (output,out.heads output+Int.ofNat i)=if i<g n then mark else blank) ∧
      (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial table) t c).state≠stop)

abbrev TexHierarchyPhysicalAlphabetPrepControlMaterial := Fin 4⊕(Fin 3⊕Fin 4)

def texHierarchyPhysicalAlphabetInputSourceMaterial (p : Nat):Fin (p+14):=⟨p,by omega⟩

def texHierarchyPhysicalAlphabetInputUnaryMaterial (p : Nat):Fin (p+14):=0

def texHierarchyPhysicalAlphabetPrepBankMaterial {p : Nat} {Γ : Type} (mark blank : Γ):=
  texHierarchyOrdinaryFieldLiftTableMaterial (texHierarchyPhysicalClockPrepGetMaterial (p:=p))
    (texHierarchyPhysicalClockPrepPutMaterial mark blank)
    (texHierarchyPhysicalConstructibleClockInputTableMaterial
      (texHierarchyPhysicalAlphabetInputSourceMaterial p) (texHierarchyPhysicalAlphabetInputUnaryMaterial p))

def texHierarchyPhysicalAlphabetPrepGateMaterial {Q : Type} (entry : Q) (q : TexHierarchyPhysicalAlphabetPrepControlMaterial):Option Q:=
  match q with
  | .inr (.inr j)=>if j=2 then some entry else none
  | _=>none

def texHierarchyPhysicalAlphabetGenBankMaterial {p : Nat} {Q Γ : Type} (T : TexHierarchyOrdinaryTableMaterial p Q Γ):=
  texHierarchyOrdinaryFieldLiftTableMaterial texHierarchyPhysicalClockGenGetMaterial texHierarchyPhysicalClockGenPutMaterial
    (texHierarchyPhysicalPrefixLiftTableMaterial (r:=14) T)

def texHierarchyPhysicalAlphabetReadyBankMaterial {p : Nat} {Q Γ : Type}
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalAlphabetPrepBankMaterial (p:=p) C.mark C.blank)
    (texHierarchyPhysicalAlphabetGenBankMaterial C.table) (texHierarchyPhysicalAlphabetPrepGateMaterial C.entry)

/-- The same actual physical binary-to-unary clock-input
preparation, lifted to the shared Γ×overlay alphabet, authors
the genuine Γ unary input, parks every head and preserves
the actual original binary input. -/
theorem texHierarchyPhysicalAlphabetPrepMeasuredMaterial {p : Nat} {Γ : Type}
    (gp : 0<p) (mark blank : Γ) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial (p+14) (Fin 4) (TexHierarchyPhysicalClockAlphabetMaterial Γ))
    (entry : c.state=0)
    (input : ∀ i<n,(c.tape (texHierarchyPhysicalAlphabetInputSourceMaterial p,
      c.heads (texHierarchyPhysicalAlphabetInputSourceMaterial p)+Int.ofNat i)).2.2≠none)
    (delimiter : (c.tape (texHierarchyPhysicalAlphabetInputSourceMaterial p,
      c.heads (texHierarchyPhysicalAlphabetInputSourceMaterial p)+Int.ofNat n)).2.2=none)
    (cold : ∀ i,i≠texHierarchyPhysicalAlphabetInputSourceMaterial p → ∀ z,(c.tape (i,z)).2.2=none)
    (fresh : ∀ i z,(c.tape (i,z)).2.1=false)
    (blankChart : ∀ i:Fin (p+14),i.val<p → ∀ z,(c.tape (i,z)).1=blank):
    let _source:=texHierarchyPhysicalAlphabetInputSourceMaterial p
    let u:=texHierarchyPhysicalAlphabetInputUnaryMaterial p
    let seed : TexHierarchyOrdinaryConfigurationMaterial (p+14) TexHierarchyPhysicalAlphabetPrepControlMaterial
        (TexHierarchyPhysicalClockAlphabetMaterial Γ):=texHierarchyOrdinaryRetagMaterial Sum.inl c
    let paid:=2*n+2+1+(n+1+1+(n+2))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetPrepBankMaterial (p:=p) mark blank))
      paid seed
    out.state=.inr (.inr 2) ∧ out.heads=c.heads ∧
    (∀ z,(out.tape (u,z)).1=if c.heads u≤z ∧ z<c.heads u+Int.ofNat n then mark else blank) ∧
    (∀ i:Fin (p+14),i.val<p → i≠u → ∀ z,(out.tape (i,z)).1=blank) ∧
    (∀ i,i≠u → ∀ z,(out.tape (i,z)).2.2=(c.tape (i,z)).2.2) ∧
    (∀ i z,(out.tape (i,z)).2.1=false) ∧
    paid≤4*n+7 ∧ (∀ t<paid,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetPrepBankMaterial (p:=p) mark blank)) t seed).state≠.inr (.inr 2)):=by
  intro source u seed paid out
  let get:=texHierarchyPhysicalClockPrepGetMaterial (Γ:=Γ) (p:=p)
  let put:=texHierarchyPhysicalClockPrepPutMaterial (p:=p) mark blank
  let T:=texHierarchyPhysicalConstructibleClockInputTableMaterial source u
  let small:=texHierarchyOrdinaryFieldProjectMaterial get c
  have apart : source≠u:=by intro eq;have h:=congrArg Fin.val eq;change p=0 at h;omega
  obtain ⟨done,heads,unary,echo,bill,first⟩:=
    texHierarchyPhysicalConstructibleClockInputMaterial source u apart n small entry input delimiter (cold u apart.symm)
  have proj : texHierarchyOrdinaryFieldProjectMaterial get out=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid
        (texHierarchyOrdinaryRetagMaterial Sum.inl small):=
    texHierarchyOrdinaryFieldLiftRunMaterial get put (texHierarchyPhysicalClockPrepLensMaterial (p:=p) mark blank)
      T seed paid
  have initial : ∀ i z,texHierarchyPhysicalClockPrepInvariantMaterial (p:=p) mark blank i (seed.tape (i,z)):=by
    intro i z
    refine ⟨fresh i z,?_⟩
    intro within
    have ne : i≠source:=by intro eq;have h:=congrArg Fin.val eq;change i.val=p at h;omega
    change (c.tape (i,z)).1=if (c.tape (i,z)).2.2=some true then mark else blank
    rw [cold i ne z]
    exact blankChart i within z
  have invariant:=texHierarchyOrdinaryFieldLiftInvariantMaterial get put
    (texHierarchyPhysicalClockPrepInvariantMaterial (p:=p) mark blank)
    (texHierarchyPhysicalClockPrepPreservesMaterial (p:=p) mark blank) T seed initial paid
  refine ⟨(congrArg (fun x=>x.state) proj).trans done,
    (congrArg (fun x=>x.heads) proj).trans heads,?_,?_,?_,fun i z=>(invariant i z).1,bill,?_⟩
  · intro z
    have bit : (out.tape (u,z)).2.2=if c.heads u≤z∧z<c.heads u+Int.ofNat n then some true else none:=
      (congrArg (fun x=>x.tape (u,z)) proj).trans (unary z)
    have inside : (out.tape (u,z)).1=if (out.tape (u,z)).2.2=some true then mark else blank:=
      (invariant u z).2 (show u.val<p from gp)
    rw [inside,bit]
    by_cases h : c.heads u≤z∧z<c.heads u+Int.ofNat n <;> simp [h]
  · intro i within ne z
    have notSource : i≠source:=by intro eq;have h:=congrArg Fin.val eq;change i.val=p at h;omega
    have bit : (out.tape (i,z)).2.2=(c.tape (i,z)).2.2:=
      (congrArg (fun x=>x.tape (i,z)) proj).trans (echo i ne z)
    have rel : (out.tape (i,z)).1=if (out.tape (i,z)).2.2=some true then mark else blank:=
      (invariant i z).2 within
    rw [rel,bit,cold i notSource z]
    rfl
  · intro i ne z
    exact (congrArg (fun x=>x.tape (i,z)) proj).trans (echo i ne z)
  · intro t ht impossible
    have trace:=texHierarchyOrdinaryFieldLiftRunMaterial get put
      (texHierarchyPhysicalClockPrepLensMaterial (p:=p) mark blank) T seed t
    exact first t ht ((congrArg (fun x=>x.state) trace).symm.trans impossible)

end TwoTapes.Physical.Preparation
