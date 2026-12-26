module
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Sum-tagged finite-control composition. A real stationary
echo row crosses from one bank to a second bank when the first
bank's control denotes a specified terminal. The extra paid
seam is explicit; no cost-free operation or callback is hidden. -/
def texHierarchyOrdinaryPhaseTableMaterial {p : Nat} {Q R Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (U : TexHierarchyOrdinaryTableMaterial p R Sym) (gate : Q → Option R):
    TexHierarchyOrdinaryTableMaterial p (Q⊕R) Sym :=
  fun st xs=>match st with
  | .inl q=>match gate q with
    | none=>let row:=T q xs
            ⟨.inl row.state,row.write,row.move⟩
    | some r=>⟨.inr r,xs,fun _=>.stay⟩
  | .inr r=>
    let row:=U r xs
    ⟨.inr row.state,row.write,row.move⟩

def texHierarchyOrdinaryRetagMaterial {p : Nat} {Q R Sym : Type} (f : Q → R)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    TexHierarchyOrdinaryConfigurationMaterial p R Sym:=⟨f c.state,c.heads,c.tape⟩

theorem texHierarchyOrdinaryPhaseLeftStepMaterial {p : Nat} {Q R Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (U : TexHierarchyOrdinaryTableMaterial p R Sym) (gate : Q → Option R)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (live : gate c.state=none):
    texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate)
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryStepMaterial T c):=by
  simp only [texHierarchyOrdinaryStepMaterial,texHierarchyOrdinaryRetagMaterial,
    texHierarchyOrdinaryPhaseTableMaterial,live]
  rfl

theorem texHierarchyOrdinaryPhaseRightStepMaterial {p : Nat} {Q R Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (U : TexHierarchyOrdinaryTableMaterial p R Sym) (gate : Q → Option R)
    (c : TexHierarchyOrdinaryConfigurationMaterial p R Sym):
    texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate)
      (texHierarchyOrdinaryRetagMaterial Sum.inr c)=
    texHierarchyOrdinaryRetagMaterial Sum.inr (texHierarchyOrdinaryStepMaterial U c):=by
  rfl

theorem texHierarchyOrdinaryPhaseGateStepMaterial {p : Nat} {Q R Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (U : TexHierarchyOrdinaryTableMaterial p R Sym) (gate : Q → Option R)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym)
    (r : R) (ready : gate c.state=some r):
    texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate)
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)=⟨.inr r,c.heads,c.tape⟩:=by
  unfold texHierarchyOrdinaryStepMaterial
  simp only [texHierarchyOrdinaryRetagMaterial,texHierarchyOrdinaryPhaseTableMaterial,ready]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i
    change c.heads i+0=c.heads i
    exact Int.add_zero _
  · funext z
    rcases z with ⟨i,z⟩
    change (if z=c.heads i then c.tape (i,c.heads i) else c.tape (i,z))=c.tape (i,z)
    by_cases here : z=c.heads i <;> simp [here]

end TwoTapes.Physical.Preparation
