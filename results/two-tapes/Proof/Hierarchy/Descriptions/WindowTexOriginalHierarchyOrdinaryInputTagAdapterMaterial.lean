module
public import WindowTexOriginalHierarchyOrdinaryPhysicalRowsMaterial
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial
public import WindowTexOriginalHierarchyPrimitiveClockMaterial
public import WindowTexActualSelectedFixedFiniteControlMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- One common ordinary physical alphabet: three cold symbols
(blank, input 0, input 1) plus the actual live work words. Initial
untouched blank cells can decode to different track blanks on
the two tapes without a scan. Every later row writes a live word. -/
abbrev TexHierarchyOrdinaryTaggedInputAlphabetMaterial (Sym : Type):=Fin 3⊕Sym

def texHierarchyOrdinaryInputTagFinEquivMaterial {Sym : Type} {a : Nat} (e : Sym≃Fin a):
    TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym≃Fin (3+a):=
  (Equiv.sumCongr (Equiv.refl (Fin 3)) e).trans finSumFinEquiv

/-- Decode an ordinary cold binary-input symbol as a virtual input
letter at exactly its original coordinate; out-of-range cells
are blank. The entire original word is retained, never just its
description suffix. -/
def texHierarchyOrdinaryBinaryInputAtMaterial {g : Nat} (blank zero one : Fin g)
    (x : List Bool) (z : Int):Fin g :=
  if 0≤z then
    match x[z.toNat]? with
    | none=>blank
    | some false=>zero
    | some true=>one
  else blank

def texHierarchyOrdinaryPhysicalInputTagsMaterial {Sym : Type} (x : List Bool):
    Cell 2→TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym:=
  fun z=>if z.1=0 then
    if 0≤z.2 then
      match x[z.2.toNat]? with
      | none=>.inl 0
      | some false=>.inl 1
      | some true=>.inl 2
    else .inl 0
  else .inl 0

/-- Tape-indexed interpretation of the three cold ordinary input
tags. Tape A installs the actual ordinary-input encoder; tape B
decodes its untouched common blank to the actual cold B word.
Live writes decode identically on both tapes. -/
def texHierarchyTwoTapeInputTagDecodeMaterial {a b g : Nat} (inputA : Fin g→Fin a) (coldB : Fin b)
    (blank zero one : Fin g) (i : Fin 2):
    TexHierarchyOrdinaryTaggedInputAlphabetMaterial (TexTwoTapeOriginalWord a b)→TexTwoTapeOriginalWord a b
  | .inr w=>w
  | .inl tag=>if i=0 then .inl (inputA (if tag=1 then zero else if tag=2 then one else blank)) else .inr coldB

/-- The initial ordinary single binary word and common blank
symbols decode pointwise into the exact cold selected A encoding
and constant B blank. No preprocessing scan is charged or assumed. -/
theorem texHierarchyTwoTapeInputTagDecodeColdMaterial {a b g : Nat}
    (inputA : Fin g→Fin a) (coldB : Fin b) (blank zero one : Fin g) (x : List Bool) (i : Fin 2) (z : Int):
    texHierarchyTwoTapeInputTagDecodeMaterial inputA coldB blank zero one i
        (texHierarchyOrdinaryPhysicalInputTagsMaterial x (i,z))=
      (if i=0 then .inl (inputA (texHierarchyOrdinaryBinaryInputAtMaterial blank zero one x z)) else .inr coldB) :=by
  by_cases onA : i=0
  · rw [ite_eq_left onA]
    by_cases positive : 0≤z
    · cases seen : x[z.toNat]? with
      | none=>simp [texHierarchyTwoTapeInputTagDecodeMaterial,texHierarchyOrdinaryPhysicalInputTagsMaterial,
          texHierarchyOrdinaryBinaryInputAtMaterial,onA,positive,seen]
      | some bit=>cases bit <;> simp [texHierarchyTwoTapeInputTagDecodeMaterial,texHierarchyOrdinaryPhysicalInputTagsMaterial,
          texHierarchyOrdinaryBinaryInputAtMaterial,onA,positive,seen]
    · simp [texHierarchyTwoTapeInputTagDecodeMaterial,texHierarchyOrdinaryPhysicalInputTagsMaterial,
        texHierarchyOrdinaryBinaryInputAtMaterial,onA,positive]
  · simp [texHierarchyTwoTapeInputTagDecodeMaterial,texHierarchyOrdinaryPhysicalInputTagsMaterial,onA]

/-- A fixed ordinary row acts on decoded live symbols and writes
only live tags. This changes no control, head movement or actual
physical write count compared to the decoded original controller. -/
def texHierarchyOrdinaryInputTagTableMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (decode : Fin p→TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym→Sym):
    TexHierarchyOrdinaryTableMaterial p Q (TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym):=
  fun q xs=>
    let row:=T q (fun j=>decode j (xs j))
    ⟨row.state,fun j=>.inr (row.write j),row.move⟩

def texHierarchyOrdinaryInputTagConfigurationMaterial {p : Nat} {Q Sym : Type}
    (decode : Fin p→TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym→Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q (TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym)):
    TexHierarchyOrdinaryConfigurationMaterial p Q Sym :=
  ⟨c.state,c.heads,fun z=>decode z.1 (c.tape z)⟩

/-- Actual primitive steps commute with the cold/live interpretation
at every tape coordinate. The adapter is an alphabet interpretation
inside the fixed finite row, not an extra preprocessing transition. -/
theorem texHierarchyOrdinaryInputTagStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (decode : Fin p→TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym→Sym)
    (live : ∀ i w,decode i (.inr w)=w)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q (TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym)):
    texHierarchyOrdinaryInputTagConfigurationMaterial decode
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryInputTagTableMaterial T decode) c)=
    texHierarchyOrdinaryStepMaterial T (texHierarchyOrdinaryInputTagConfigurationMaterial decode c) :=by
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    change decode z.1 (if z.2=c.heads z.1 then
      .inr ((T c.state (fun j=>decode j (c.tape (j,c.heads j)))).write z.1) else c.tape z)=
      (if z.2=c.heads z.1 then (T c.state (fun j=>decode j (c.tape (j,c.heads j)))).write z.1 else decode z.1 (c.tape z))
    by_cases atHead : z.2=c.heads z.1 <;> simp [atHead,live]

/-- Thus an ordinary cold-input tag computation has exactly the
same measured TICKS as the actual decoded physical computation,
with the same finite controls and all head positions. -/
theorem texHierarchyOrdinaryInputTagRunMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (decode : Fin p→TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym→Sym)
    (live : ∀ i w,decode i (.inr w)=w)
    (n : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p Q (TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym)):
    texHierarchyOrdinaryInputTagConfigurationMaterial decode
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryInputTagTableMaterial T decode)) n c)=
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n (texHierarchyOrdinaryInputTagConfigurationMaterial decode c) :=by
  induction n generalizing c with
  | zero=>rfl
  | succ n ih=>
    simp only [texHierarchyPrimitiveRunMaterial,ih,texHierarchyOrdinaryInputTagStepMaterial T decode live]

end TwoTapes.Physical.Preparation
