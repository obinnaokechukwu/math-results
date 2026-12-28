module

public import DoubleCritical.PhaseFixed96OuterInputs
public import DoubleCritical.ExplicitBaseHeadline

/-! Exact unmarked Appendix A headline: the local inputs now come from
the explicitly constructed unmarked realization, not a new premise. -/

@[expose] public section
namespace DoubleCritical

theorem explicit96_main_counterexample : MainCounterexampleClaim := by
  classical
  obtain ⟨V,enumV,J,Q,enumQ,X,Nbit,Aline,enumA,NX,
    hJ,hno,hbit,hX,hcost,hcount,hlist⟩ := SpecialForms.explicit96_edge_outer_inputs
  let _ : Fintype V := enumV
  let _ : Fintype Q := enumQ
  let _ : ∀ q,Fintype (Aline q) := enumA
  exact headline_of_exact_outer_inputs J X Nbit NX hJ hno hbit hX hcost hcount hlist

end DoubleCritical
