module
public import WindowTexOriginalHierarchyCompleteDescriptionMaterial
public import WindowTexOriginalHierarchyOrdinaryInputTagAdapterMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Transport an actual fixed ordinary table to explicit finite
numeric state and word alphabets. No step, movement or scanned
symbol is added or removed by this finite relabelling. -/
def texHierarchyOrdinaryRecodeTableMaterial {p q a : Nat} {Q Sym : Type}
    (control : Q≃Fin q) (words : Sym≃Fin a)
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym):
    TexHierarchyOrdinaryTableMaterial p (Fin q) (Fin a):=
  fun state xs=>
    let row:=T (control.symm state) (fun i=>words.symm (xs i))
    ⟨control row.state,fun i=>words (row.write i),row.move⟩

def texHierarchyOrdinaryRecodeConfigurationMaterial {p q a : Nat} {Q Sym : Type}
    (control : Q≃Fin q) (words : Sym≃Fin a)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    TexHierarchyOrdinaryConfigurationMaterial p (Fin q) (Fin a):=
  ⟨control c.state,c.heads,fun z=>words (c.tape z)⟩

/-- The actual physically relabelled row has the same state code,
head movements and every tape value as recoding the old ordinary
endpoint. -/
theorem texHierarchyOrdinaryRecodeStepMaterial {p q a : Nat} {Q Sym : Type}
    (control : Q≃Fin q) (words : Sym≃Fin a)
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryRecodeTableMaterial control words T)
      (texHierarchyOrdinaryRecodeConfigurationMaterial control words c)=
    texHierarchyOrdinaryRecodeConfigurationMaterial control words (texHierarchyOrdinaryStepMaterial T c) :=by
  let r:=T c.state (texHierarchyOrdinaryScanMaterial c)
  have scan : (fun i=>words.symm (texHierarchyOrdinaryScanMaterial
        (texHierarchyOrdinaryRecodeConfigurationMaterial control words c) i))=texHierarchyOrdinaryScanMaterial c:=by
    funext i
    exact words.symm_apply_apply (texHierarchyOrdinaryScanMaterial c i)
  have row : texHierarchyOrdinaryRecodeTableMaterial control words T
      (texHierarchyOrdinaryRecodeConfigurationMaterial control words c).state
      (texHierarchyOrdinaryScanMaterial (texHierarchyOrdinaryRecodeConfigurationMaterial control words c))=
      ⟨control r.state,fun i=>words (r.write i),r.move⟩:=by
    have stateEq : control.symm (texHierarchyOrdinaryRecodeConfigurationMaterial control words c).state=c.state:=
      control.symm_apply_apply c.state
    unfold texHierarchyOrdinaryRecodeTableMaterial
    rw [stateEq,scan]
  unfold texHierarchyOrdinaryStepMaterial
  rw [row]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    change (if z.2=c.heads z.1 then words (r.write z.1) else words (c.tape z))=
      words (if z.2=c.heads z.1 then r.write z.1 else c.tape z)
    by_cases atHead : z.2=c.heads z.1 <;> simp [atHead]

/-- Recoding preserves the entire measured ordinary primitive work
prefix, for every finite number of physical instructions. -/
theorem texHierarchyOrdinaryRecodeRunMaterial {p q a : Nat} {Q Sym : Type}
    (control : Q≃Fin q) (words : Sym≃Fin a)
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (n : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryRecodeTableMaterial control words T))
      n (texHierarchyOrdinaryRecodeConfigurationMaterial control words c)=
    texHierarchyOrdinaryRecodeConfigurationMaterial control words
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c) :=by
  induction n generalizing c with
  | zero=>rfl
  | succ n ih=>
    simp only [texHierarchyPrimitiveRunMaterial,texHierarchyOrdinaryRecodeStepMaterial control words T,ih]

/-- The actual compiled ordinary binary-input program is a typed
finite two-tape machine in the description grammar. Its ordinary
blank and both input bits are distinct cold tags; live words use
the disjoint other tag. -/
def texHierarchyOrdinaryTaggedBinaryMachineMaterial {Q Sym : Type} {q a : Nat}
    (control : Q≃Fin q) (words : TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym≃Fin a)
    (T : TexHierarchyOrdinaryTableMaterial 2 Q (TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym))
    (answer : Q→Option Bool) (start : Q):
    TexHierarchyTwoTapeMachineMaterial q a where
  start:=control start
  blank:=words (.inl 0)
  inputZero:=words (.inl 1)
  inputOne:=words (.inl 2)
  zeroOne:=by intro eq;have tag:=(Sum.inl.inj (words.injective eq)); exact (show (1:Fin 3)≠2 by decide) tag
  blankZero:=by intro eq;have tag:=(Sum.inl.inj (words.injective eq)); exact (show (0:Fin 3)≠1 by decide) tag
  blankOne:=by intro eq;have tag:=(Sum.inl.inj (words.injective eq)); exact (show (0:Fin 3)≠2 by decide) tag
  answer:=fun state=>answer (control.symm state)
  table:=texHierarchyOrdinaryRecodeTableMaterial control words T

/-- Conventional binary ordinary input on tape 0, with common blank
everywhere else and both actual heads at the origin. -/
def texHierarchyOrdinaryBinaryStartMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a) (x : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a):=
  ⟨M.start,fun _=>0,fun z=>if z.1=0 then
    texHierarchyOrdinaryBinaryInputAtMaterial M.blank M.inputZero M.inputOne x z.2 else M.blank⟩

/-- The genuine tagged initial binary input, recoded into the
machine's finite description alphabet, is exactly the conventional
ordinary start on the whole x (not its descriptor suffix). -/
theorem texHierarchyOrdinaryTaggedBinaryStartMaterial {Q Sym : Type} {q a : Nat}
    (control : Q≃Fin q) (words : TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym≃Fin a)
    (T : TexHierarchyOrdinaryTableMaterial 2 Q (TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym))
    (answer : Q→Option Bool) (start : Q) (x : List Bool):
    texHierarchyOrdinaryRecodeConfigurationMaterial control words
      (⟨start,fun _=>0,texHierarchyOrdinaryPhysicalInputTagsMaterial x⟩:
        TexHierarchyOrdinaryConfigurationMaterial 2 Q (TexHierarchyOrdinaryTaggedInputAlphabetMaterial Sym))=
      texHierarchyOrdinaryBinaryStartMaterial (texHierarchyOrdinaryTaggedBinaryMachineMaterial control words T answer start) x :=by
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    rcases z with ⟨i,z⟩
    by_cases onA : i=0
    · by_cases positive : 0≤z
      · cases seen : x[z.toNat]? with
        | none=>simp [texHierarchyOrdinaryRecodeConfigurationMaterial,texHierarchyOrdinaryPhysicalInputTagsMaterial,
            texHierarchyOrdinaryBinaryStartMaterial,texHierarchyOrdinaryTaggedBinaryMachineMaterial,
            texHierarchyOrdinaryBinaryInputAtMaterial,onA,positive,seen]
        | some bit=>cases bit <;> simp [texHierarchyOrdinaryRecodeConfigurationMaterial,texHierarchyOrdinaryPhysicalInputTagsMaterial,
            texHierarchyOrdinaryBinaryStartMaterial,texHierarchyOrdinaryTaggedBinaryMachineMaterial,
            texHierarchyOrdinaryBinaryInputAtMaterial,onA,positive,seen]
      · simp [texHierarchyOrdinaryRecodeConfigurationMaterial,texHierarchyOrdinaryPhysicalInputTagsMaterial,
          texHierarchyOrdinaryBinaryStartMaterial,texHierarchyOrdinaryTaggedBinaryMachineMaterial,
          texHierarchyOrdinaryBinaryInputAtMaterial,onA,positive]
    · simp [texHierarchyOrdinaryRecodeConfigurationMaterial,texHierarchyOrdinaryPhysicalInputTagsMaterial,
        texHierarchyOrdinaryBinaryStartMaterial,texHierarchyOrdinaryTaggedBinaryMachineMaterial,onA]

end TwoTapes.Physical.Preparation
