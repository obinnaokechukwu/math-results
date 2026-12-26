module
public import WindowTexOriginalHierarchyPhysicalDescriptionValidatorCycleMaterial
public import WindowTexOriginalHierarchyPhysicalLabeledSearchFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def TexHierarchyPhysicalValidatedFieldsMaterial (a : Nat):Fin 8 → List Nat → Prop
  | _,[]=>True
  | j,v::tail=>
    (texHierarchyDescriptionFieldBoundedMaterial j=true → v<a) ∧
    (texHierarchyDescriptionFieldMotionMaterial j=true → v≤2) ∧
    TexHierarchyPhysicalValidatedFieldsMaterial a (texHierarchyDescriptionFieldNextMaterial j) tail

def texHierarchyDescriptionValidatorFieldsPaidMaterial : Fin 8 → List Nat → Nat
  | _,[]=>0
  | j,v::tail=>texHierarchyPhysicalDescriptionValidatorFieldPaidMaterial j v+
    texHierarchyDescriptionValidatorFieldsPaidMaterial (texHierarchyDescriptionFieldNextMaterial j) tail

def texHierarchyDescriptionValidatorFieldsNextMaterial : Fin 8 → List Nat → Fin 8
  | j,[]=>j
  | j,_::tail=>texHierarchyDescriptionValidatorFieldsNextMaterial (texHierarchyDescriptionFieldNextMaterial j) tail

/-- True physical validation of every unary field, using the
same finite row-position controller. The description head
advances exactly its actual encoded bit length. The real
width head and entire tapes are unchanged. -/
theorem texHierarchyPhysicalDescriptionValidatorFieldsMaterial (a : Nat) (fields : List Nat) (j : Fin 8)
    (valid : TexHierarchyPhysicalValidatedFieldsMaterial a j fields)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 TexHierarchyPhysicalDescriptionValidatorControlMaterial (Option Bool))
    (entry : c.state=.inl j)
    (chart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0) fields)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    let paid:=texHierarchyDescriptionValidatorFieldsPaidMaterial j fields
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorTableMaterial) paid c
    out.state=.inl (texHierarchyDescriptionValidatorFieldsNextMaterial j fields) ∧
    out.heads 0=c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields) ∧
    out.heads 1=c.heads 1 ∧ out.tape=c.tape ∧
    (∀ t<paid,∀ b,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorTableMaterial) t c).state≠.inr (.inr (.inr b))):=by
  induction fields generalizing j c with
  | nil=>
    intro paid out
    exact ⟨entry,(Int.add_zero _).symm,rfl,rfl,fun t ht=>False.elim (Nat.not_lt_zero t ht)⟩
  | cons v fields ih=>
    intro paid out
    let T:=texHierarchyPhysicalDescriptionValidatorTableMaterial
    let cut:=texHierarchyPhysicalDescriptionValidatorFieldPaidMaterial j v
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut c
    obtain ⟨bounded,motion,tailValid⟩:=valid
    obtain ⟨marks,delimiter,tailChart⟩:=chart
    obtain ⟨done,h0,h1,echo,first⟩:=texHierarchyPhysicalDescriptionValidatorCycleMaterial a v j bounded motion c entry marks delimiter width
    have nextChart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>mid.tape (0,z)) (mid.heads 0) fields:=by
      rw [h0,echo];exact tailChart
    have nextWidth : TexHierarchyPhysicalUnaryOperandMaterial mid 1 (mid.heads 1) a:=by
      rw [h1]
      unfold TexHierarchyPhysicalUnaryOperandMaterial at width ⊢
      rw [echo];exact width
    obtain ⟨term,k0,k1,held,later⟩:=ih (texHierarchyDescriptionFieldNextMaterial j) tailValid mid done nextChart nextWidth
    let tailPaid:=texHierarchyDescriptionValidatorFieldsPaidMaterial (texHierarchyDescriptionFieldNextMaterial j) fields
    let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) tailPaid mid
    have actual : out=final:=by
      change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (cut+tailPaid) c=_
      rw [texHierarchyPrimitiveRunAppendMaterial]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [actual];exact term
    · rw [actual,k0,h0]
      change c.heads 0+Int.ofNat v+1+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields)=
        c.heads 0+Int.ofNat (v+1+texHierarchyUnaryFieldsLengthMaterial fields)
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · rw [actual];exact k1.trans h1
    · rw [actual];exact held.trans echo
    · intro t ht b bad
      by_cases before : t<cut
      · exact first t before b bad
      · let i:=t-cut
        have date : t=cut+i:=by dsimp [i];omega
        have short : i<tailPaid:=by
          have clock : paid=cut+tailPaid:=rfl
          rw [clock] at ht
          dsimp [i];omega
        have same : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c=
            texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i mid:=by
          rw [date,texHierarchyPrimitiveRunAppendMaterial]
        rw [same] at bad
        exact later i short b bad

theorem texHierarchyDescriptionValidatorAppendValidMaterial (a : Nat) (left right : List Nat) (j : Fin 8):
    TexHierarchyPhysicalValidatedFieldsMaterial a j (left++right)↔
      TexHierarchyPhysicalValidatedFieldsMaterial a j left ∧
      TexHierarchyPhysicalValidatedFieldsMaterial a (texHierarchyDescriptionValidatorFieldsNextMaterial j left) right:=by
  induction left generalizing j with
  | nil=>simp [TexHierarchyPhysicalValidatedFieldsMaterial,texHierarchyDescriptionValidatorFieldsNextMaterial]
  | cons n left ih=>
    simp only [List.cons_append,TexHierarchyPhysicalValidatedFieldsMaterial,texHierarchyDescriptionValidatorFieldsNextMaterial]
    rw [ih]
    constructor
    · rintro ⟨bound,motion,tail,rightValid⟩
      exact ⟨⟨bound,motion,tail⟩,rightValid⟩
    · rintro ⟨⟨bound,motion,tail⟩,rightValid⟩
      exact ⟨bound,motion,tail,rightValid⟩

theorem texHierarchyDescriptionValidatorAppendNextMaterial (left right : List Nat) (j : Fin 8):
    texHierarchyDescriptionValidatorFieldsNextMaterial j (left++right)=
      texHierarchyDescriptionValidatorFieldsNextMaterial (texHierarchyDescriptionValidatorFieldsNextMaterial j left) right:=by
  induction left generalizing j with
  | nil=>rfl
  | cons n left ih=>
    change texHierarchyDescriptionValidatorFieldsNextMaterial (texHierarchyDescriptionFieldNextMaterial j) (left++right)=_
    exact ih (texHierarchyDescriptionFieldNextMaterial j)

end TwoTapes.Physical.Preparation
