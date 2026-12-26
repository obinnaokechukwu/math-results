module
public import WindowTexOriginalHierarchyOrdinaryFieldLiftMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal cell invariant maintained by every write of the
lifted field table, with no assumption about future runs. -/
theorem texHierarchyOrdinaryFieldLiftInvariantMaterial {p : Nat} {Q X Y : Type}
    (get : Fin p → X → Y) (put : Fin p → X → Y → X)
    (R : Fin p → X → Prop) (preserve : ∀ i x y,R i x → R i (put i x y))
    (T : TexHierarchyOrdinaryTableMaterial p Q Y) (c : TexHierarchyOrdinaryConfigurationMaterial p Q X)
    (initial : ∀ i z,R i (c.tape (i,z))) (t : Nat):
    ∀ i z,R i ((texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T)) t c).tape (i,z)):=by
  induction t generalizing c with
  | zero=>exact initial
  | succ t ih=>
    let next:=texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T) c
    have nextHeld : ∀ i z,R i (next.tape (i,z)):=by
      intro i z
      let row:=T c.state (fun j=>get j (c.tape (j,c.heads j)))
      change R i (if z=c.heads i then put i (c.tape (i,c.heads i)) (row.write i) else c.tape (i,z))
      by_cases here : z=c.heads i
      · rw [ite_eq_left here]
        exact preserve i _ _ (initial i _)
      · rw [ite_eq_right here]
        exact initial i z
    intro i z
    change R i ((texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T)) t next).tape (i,z))
    exact ih next nextHeld i z

end TwoTapes.Physical.Preparation
