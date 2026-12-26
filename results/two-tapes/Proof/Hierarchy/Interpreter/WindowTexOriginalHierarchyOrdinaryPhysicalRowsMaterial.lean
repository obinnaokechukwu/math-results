module
public import StagedDecoderReplay

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Ordinary deterministic multitape instruction. A row sees finite
control and one scanned word per work tape, never a numeric head
position, a source schedule or any random bit. Q and Sym will be
chosen finite alphabets of the fixed ordinary machine. -/
structure TexHierarchyOrdinaryInstructionMaterial (p : Nat) (Q Sym : Type) where
  state : Q
  write : Fin p→Sym
  move : Fin p→TwoTapes.StagedDecoder.Motion

abbrev TexHierarchyOrdinaryTableMaterial (p : Nat) (Q Sym : Type):=
  Q→(Fin p→Sym)→TexHierarchyOrdinaryInstructionMaterial p Q Sym

/-- All tape addresses carry a symbol; uninitialized cells are
represented by the chosen ordinary blank, not by missing reads. -/
structure TexHierarchyOrdinaryConfigurationMaterial (p : Nat) (Q Sym : Type) where
  state : Q
  heads : Fin p→Int
  tape : Cell p→Sym

def texHierarchyOrdinaryScanMaterial {p : Nat} {Q Sym : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):Fin p→Sym:=
  fun i=>c.tape (i,c.heads i)

/-- Exactly one primitive physical work tick. Only old scanned cells
are overwritten and each head advances by its single permitted move. -/
def texHierarchyOrdinaryStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    TexHierarchyOrdinaryConfigurationMaterial p Q Sym:=
  let r:=T c.state (texHierarchyOrdinaryScanMaterial c)
  ⟨r.state,fun i=>c.heads i+(r.move i).offset,
    fun z=>if z.2=c.heads z.1 then r.write z.1 else c.tape z⟩

/-- The ordinary physical row is a special case of the already
verified staged decoder work primitive, with no incoming command,
no coin request and no external reply on a work instruction. -/
def texHierarchyOrdinaryReplayMachineMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym):Machine p Q Unit Sym Unit where
  requestsCoin:=fun _ _ _=>false
  transition:=fun q _ xs _ =>
    let r:=T q xs
    ⟨r.state,r.write,r.move,none⟩

def texHierarchyOrdinaryReplayStateMaterial {p : Nat} {Q Sym : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):ReplayState p Q Sym:=
  ⟨⟨c.state,c.heads,0,0⟩,fun z=>some (c.tape z)⟩

/-- Exact native advance correspondence, including every address
on every tape, the actual control/heads, and no reply. Thus the
primitive steps used by the hierarchy clock are genuine ordinary
multitape physical work instructions, not an abstract cost per
simulated transition. -/
theorem texHierarchyOrdinaryReplayStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    let r:=advance (texHierarchyOrdinaryReplayMachineMaterial T) (fun _ _=>false)
      (texHierarchyOrdinaryReplayStateMaterial c) () (texHierarchyOrdinaryScanMaterial c)
    let out:=texHierarchyOrdinaryReplayStateMaterial (texHierarchyOrdinaryStepMaterial T c)
    r.1.header=out.header ∧ (∀ z,r.1.tape z=out.tape z) ∧ r.2=none :=by
  intro r out
  refine ⟨rfl,?_,rfl⟩
  intro z
  change (if z.2=c.heads z.1 then some ((T c.state (texHierarchyOrdinaryScanMaterial c)).write z.1)
    else some (c.tape z))=
    some (if z.2=c.heads z.1 then (T c.state (texHierarchyOrdinaryScanMaterial c)).write z.1 else c.tape z)
  by_cases atHead : z.2=c.heads z.1 <;> simp [atHead]

end TwoTapes.Physical.Preparation
