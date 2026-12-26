module
public import WindowTexOriginalHierarchyOrdinaryFieldInvariantMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A fixed clock-maker may have arbitrary finite Γ. A single
actual physical glyph holds its Γ field, one overlay flag,
and the independently retained optional Boolean field used
by the ordinary interpreter. -/
abbrev TexHierarchyPhysicalClockAlphabetMaterial (Γ : Type):=Γ×(Bool×Option Bool)

/-- The input preparation writes the fixed unary alphabet into
the generator prefix, retaining the independent binary field.
A tape outside the generator prefix never has its Γ field
changed by the preparation. -/
def texHierarchyPhysicalClockPrepGetMaterial {Γ : Type} {p : Nat}
    (_i : Fin (p+14)) (x : TexHierarchyPhysicalClockAlphabetMaterial Γ):Option Bool:=x.2.2

def texHierarchyPhysicalClockPrepPutMaterial {Γ : Type} {p : Nat}
    (mark blank : Γ) (i : Fin (p+14)) (x : TexHierarchyPhysicalClockAlphabetMaterial Γ) (y : Option Bool):
    TexHierarchyPhysicalClockAlphabetMaterial Γ:=
  ⟨if i.val<p then if y=some true then mark else blank else x.1,x.2.1,y⟩

theorem texHierarchyPhysicalClockPrepLensMaterial {Γ : Type} {p : Nat} (mark blank : Γ):
    ∀ i x y,texHierarchyPhysicalClockPrepGetMaterial i
      (texHierarchyPhysicalClockPrepPutMaterial (p:=p) mark blank i x y)=y:=
  fun _ _ _=>rfl

def texHierarchyPhysicalClockPrepInvariantMaterial {Γ : Type} {p : Nat}
    (mark blank : Γ) (i : Fin (p+14)) (x : TexHierarchyPhysicalClockAlphabetMaterial Γ):Prop:=
  x.2.1=false ∧ (i.val<p → x.1=if x.2.2=some true then mark else blank)

theorem texHierarchyPhysicalClockPrepPreservesMaterial {Γ : Type} {p : Nat} (mark blank : Γ):
    ∀ i x y,texHierarchyPhysicalClockPrepInvariantMaterial (p:=p) mark blank i x →
      texHierarchyPhysicalClockPrepInvariantMaterial (p:=p) mark blank i
        (texHierarchyPhysicalClockPrepPutMaterial mark blank i x y):=by
  intro i x y old
  refine ⟨old.1,?_⟩
  intro within
  unfold texHierarchyPhysicalClockPrepPutMaterial
  rw [ite_eq_left within]

def texHierarchyPhysicalClockGenGetMaterial {Γ : Type} {tapes : Nat} (_i : Fin tapes)
    (x : TexHierarchyPhysicalClockAlphabetMaterial Γ):Γ:=x.1

def texHierarchyPhysicalClockGenPutMaterial {Γ : Type} {tapes : Nat} (_i : Fin tapes)
    (x : TexHierarchyPhysicalClockAlphabetMaterial Γ) (y : Γ):TexHierarchyPhysicalClockAlphabetMaterial Γ:=
  ⟨y,x.2⟩

theorem texHierarchyPhysicalClockGenLensMaterial {Γ : Type} {tapes : Nat}:
    ∀ (i:Fin tapes) (x:TexHierarchyPhysicalClockAlphabetMaterial Γ) (y:Γ),texHierarchyPhysicalClockGenGetMaterial i
      (texHierarchyPhysicalClockGenPutMaterial i x y)=y:=fun _ _ _=>rfl

theorem texHierarchyPhysicalClockGenOtherMaterial {Γ : Type} {tapes : Nat}:
    ∀ (i:Fin tapes) (x:TexHierarchyPhysicalClockAlphabetMaterial Γ) (y:Γ),
      (texHierarchyPhysicalClockGenPutMaterial i x y).2=x.2:=fun _ _ _=>rfl

/-- At the clock tape, a fresh cell reads the physical Γ
mark. Every actual interpreter write sets the overlay flag.
Consequently the ordinary optional-Boolean projection has
a total exact right inverse, even on the clock tape. No Γ
cell is changed by the interpreter. -/
def texHierarchyPhysicalClockRigGetMaterial {Γ : Type} [DecidableEq Γ] {tapes : Nat}
    (mark : Γ) (clock i : Fin tapes) (x : TexHierarchyPhysicalClockAlphabetMaterial Γ):Option Bool:=
  if i=clock ∧ x.2.1=false then some (decide (x.1=mark)) else x.2.2

def texHierarchyPhysicalClockRigPutMaterial {Γ : Type} {tapes : Nat} (_i : Fin tapes)
    (x : TexHierarchyPhysicalClockAlphabetMaterial Γ) (y : Option Bool):TexHierarchyPhysicalClockAlphabetMaterial Γ:=
  ⟨x.1,true,y⟩

theorem texHierarchyPhysicalClockRigLensMaterial {Γ : Type} [DecidableEq Γ] {tapes : Nat}
    (mark : Γ) (clock : Fin tapes):
    ∀ i x y,texHierarchyPhysicalClockRigGetMaterial mark clock i (texHierarchyPhysicalClockRigPutMaterial i x y)=y:=by
  intro i x y
  simp [texHierarchyPhysicalClockRigGetMaterial,texHierarchyPhysicalClockRigPutMaterial]

theorem texHierarchyPhysicalClockRigFreshMarkMaterial {Γ : Type} [DecidableEq Γ] {tapes : Nat}
    (mark blank : Γ) (apart : mark≠blank) (clock : Fin tapes) (x : TexHierarchyPhysicalClockAlphabetMaterial Γ)
    (fresh : x.2.1=false) (b : Bool) (value : x.1=if b then mark else blank):
    texHierarchyPhysicalClockRigGetMaterial mark clock clock x=some b:=by
  unfold texHierarchyPhysicalClockRigGetMaterial
  rw [ite_eq_left ⟨rfl,fresh⟩,value]
  cases b
  · simp [Ne.symm apart]
  · simp

theorem texHierarchyPhysicalClockRigOtherMaterial {Γ : Type} [DecidableEq Γ] {tapes : Nat}
    (mark : Γ) (clock i : Fin tapes) (apart : i≠clock) (x : TexHierarchyPhysicalClockAlphabetMaterial Γ):
    texHierarchyPhysicalClockRigGetMaterial mark clock i x=x.2.2:=by
  unfold texHierarchyPhysicalClockRigGetMaterial
  rw [ite_eq_right (fun matchEq=>apart matchEq.1)]

end TwoTapes.Physical.Preparation
