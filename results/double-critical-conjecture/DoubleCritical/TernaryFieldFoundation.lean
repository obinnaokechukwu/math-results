module

public import Mathlib.Algebra.Field.ZMod

/-! # The exact three-element field used in §5.1.
The stock field is admitted only through exact isolated ModuleSetup
artifacts; this tiny first consumer proves the literal cardinality and
records the field instance, rather than assuming a finite field model. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

@[instance_reducible]
noncomputable def ternary_field : Field (ZMod 3) := inferInstance

theorem ternary_card : Fintype.card (ZMod 3)=3 := ZMod.card 3

end DoubleCritical.SpecialForms
