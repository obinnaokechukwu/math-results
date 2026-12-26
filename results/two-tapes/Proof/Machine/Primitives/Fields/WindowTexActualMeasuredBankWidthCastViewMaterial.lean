module
public import WindowTexActualEpochMeasuredBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Merely equal finite control widths do not change a measured
physical bank. This is transport by exact equality (used for
the original sign width expression and 19+k), not a replacement
of a historical program or an inferred simulation. -/
theorem texActualMeasuredBankWidthCastMaterial {n m a b : Nat}
    (eq : n=m) (T : Table n a b) (c : Configuration n a b)
    (paid : Nat) (stop : Fin n) (ownsA ownsB : Int→Prop)
    (measured : TexEpochMeasuredBankCut T c paid stop ownsA ownsB) :
    let U:=cast (congrArg (fun s=>Table s a b) eq) T
    let seed:=cast (congrArg (fun s=>Configuration s a b) eq) c
    TexEpochMeasuredBankCut U seed paid (Fin.cast eq stop) ownsA ownsB ∧
    ∀ t,run U seed t=cast (congrArg (fun s=>Configuration s a b) eq) (run T c t) := by
  subst m
  exact ⟨measured,fun _=>rfl⟩


/-- Exact equality cast of a measured signed bank's finite control
width, launched on the preceding real reached physical tape. The
following bank sees exactly the same physical configuration even
when its state width is different. This is the literal cast used
in the selected original sign table and not a table replacement. -/
theorem texActualMeasuredBankWidthCastViewMaterial {n m q a b : Nat}
    (eq : n=m) (T : Table n a b) (c : Configuration q a b)
    (launch stop : Fin n) (paid : Nat) (ownsA ownsB : Int→Prop)
    (measured : TexEpochMeasuredBankCut T (phaseSpliceView launch c) paid stop ownsA ownsB) :
    let U:=cast (congrArg (fun s=>Table s a b) eq) T
    let seed:=phaseSpliceView (Fin.cast eq launch) c
    TexEpochMeasuredBankCut U seed paid (Fin.cast eq stop) ownsA ownsB ∧
    ∀ (j t : Nat) (next : Fin j),
      phaseSpliceView next (run U seed t)=phaseSpliceView next (run T (phaseSpliceView launch c) t) := by
  subst m
  exact ⟨measured,fun _ _ _=>rfl⟩

end TwoTapes.Physical.Preparation
