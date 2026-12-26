module
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact strict prefix exclusion for an ordinary physical
phase composition. The actual right bank's terminal predicate
cannot be reached in the left bank, or at any strict earlier
right-bank prefix. The explicit seam tick is included. -/
theorem texHierarchyOrdinaryPhaseFirstMaterial {p : Nat} {Q R Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (U : TexHierarchyOrdinaryTableMaterial p R Sym) (gate : Q→Option R)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym)
    (t u : Nat) (r : R)
    (first : ∀ j<t,gate (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j c).state=none)
    (hit : gate (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=some r)
    (bad : R→Prop)
    (noRight : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c
      let next : TexHierarchyOrdinaryConfigurationMaterial p R Sym:=⟨r,mid.heads,mid.tape⟩
      ∀ j<u,¬bad (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j next).state)
    (date : Nat) (within : date<t+1+u):
    let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U gate))
      date (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    ¬ (∃ r',reached.state=.inr r'∧bad r') :=by
  intro reached possible
  obtain ⟨r',state,tripped⟩:=possible
  by_cases left : date≤t
  · have prior:=texHierarchyOrdinaryPhaseLeftRunMaterial T U gate c date (fun j hj=>first j (by omega))
    have stateEq : reached.state=.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) date c).state:=
      congrArg (fun x=>x.state) prior
    exact Sum.inl_ne_inr (stateEq.symm.trans state)
  · let j:=date-(t+1)
    have count : date=t+1+j:=by dsimp [j];omega
    have short : j<u:=by dsimp [j];omega
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c
    let next : TexHierarchyOrdinaryConfigurationMaterial p R Sym:=⟨r,mid.heads,mid.tape⟩
    have later:=texHierarchyOrdinaryPhaseMeasuredMaterial T U gate c t j r first hit
    have same : reached=texHierarchyOrdinaryRetagMaterial Sum.inr
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j next):=by
      unfold reached
      rw [count]
      exact later
    have stateEq : reached.state=.inr (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j next).state:=
      congrArg (fun x=>x.state) same
    have rightState : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j next).state=r':=
      Sum.inr.inj (stateEq.symm.trans state)
    exact noRight j short (rightState.symm ▸ tripped)

end TwoTapes.Physical.Preparation
