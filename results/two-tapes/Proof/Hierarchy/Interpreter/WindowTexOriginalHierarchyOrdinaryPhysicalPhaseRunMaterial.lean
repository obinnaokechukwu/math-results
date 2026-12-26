module
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- If the measured left bank has not reached a gate on any
strict prior actual prefix, the sum-tagged run is exactly the
same physical run through the specified clock, at every prefix. -/
theorem texHierarchyOrdinaryPhaseLeftRunMaterial {p : Nat} {Q R Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (U : TexHierarchyOrdinaryTableMaterial p R Sym) (gate : Q → Option R)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym)
    (t : Nat)
    (first : ∀ j<t,gate (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j c).state=none):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate)) t
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)=
    texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    have ready : gate c.state=none:=first 0 (Nat.zero_lt_succ _)
    have rest : ∀ j<t,gate (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j
        (texHierarchyOrdinaryStepMaterial T c)).state=none:=by
      intro j hj
      exact first (j+1) (Nat.succ_lt_succ hj)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate)) t
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate) (texHierarchyOrdinaryRetagMaterial Sum.inl c))=_
    rw [texHierarchyOrdinaryPhaseLeftStepMaterial T U gate c ready]
    exact ih (texHierarchyOrdinaryStepMaterial T c) rest

theorem texHierarchyOrdinaryPhaseRightRunMaterial {p : Nat} {Q R Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (U : TexHierarchyOrdinaryTableMaterial p R Sym) (gate : Q → Option R)
    (c : TexHierarchyOrdinaryConfigurationMaterial p R Sym) (t : Nat):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate)) t
      (texHierarchyOrdinaryRetagMaterial Sum.inr c)=
    texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate)) t
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate) (texHierarchyOrdinaryRetagMaterial Sum.inr c))=_
    rw [texHierarchyOrdinaryPhaseRightStepMaterial T U gate c]
    exact ih (texHierarchyOrdinaryStepMaterial U c)

/-- The attained gate is crossed by its one real physical work
row, then the same fixed table executes the actual second bank.
The time is the two measured clocks plus that explicit seam. -/
theorem texHierarchyOrdinaryPhaseMeasuredMaterial {p : Nat} {Q R Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (U : TexHierarchyOrdinaryTableMaterial p R Sym) (gate : Q → Option R)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym)
    (t u : Nat) (r : R)
    (first : ∀ j<t,gate (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j c).state=none)
    (hit : gate (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=some r):
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c
    let next : TexHierarchyOrdinaryConfigurationMaterial p R Sym:=⟨r,mid.heads,mid.tape⟩
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate))
      (t+1+u) (texHierarchyOrdinaryRetagMaterial Sum.inl c)=
    texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) u next):=by
  intro mid next
  rw [texHierarchyPrimitiveRunAppendMaterial _ (t+1) u,texHierarchyPrimitiveRunAppendMaterial _ t 1,
    texHierarchyOrdinaryPhaseLeftRunMaterial T U gate c t first]
  change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate)) u
    (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate) (texHierarchyOrdinaryRetagMaterial Sum.inl mid))=_
  rw [texHierarchyOrdinaryPhaseGateStepMaterial T U gate mid r hit]
  exact texHierarchyOrdinaryPhaseRightRunMaterial T U gate next u

end TwoTapes.Physical.Preparation
