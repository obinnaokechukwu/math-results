module

public import DoubleCritical.JoinExtension
public import DoubleCritical.ExtensionTransport
import Mathlib.Basic.Finite.Sum
import Lean.Elab.Tactic.Omega

/-! Exact Definition 2.3 join formulation, including an empty other factor. -/
@[expose] public section
namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

theorem bit_property_vertex_critical_join_extension
    (P : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (β : V→Bool)
    (hbit : BitProperty P β) (hJ : VertexCritical (join P H)) :
    IsExtension (join P H) (joinExtensionNeighborhood (bitNeighborhood β)) := by
  classical
  by_cases hW : Nonempty W
  · have hH : VertexCritical H := by
      refine ⟨hW,?_⟩
      intro x
      have hx := hJ.2 (Sum.inr x)
      rw [chi_delete_join_singleton_right,chi_join] at hx
      omega
    exact bit_property_join_extension P H β hbit hH
  · let e : P ≃g join P H :=
      { toEquiv := {
          toFun := Sum.inl
          invFun := fun z => match z with
            | Sum.inl x => x
            | Sum.inr y => (hW ⟨y⟩).elim
          left_inv := fun _ => rfl
          right_inv := by
            intro z
            cases z with
            | inl x => rfl
            | inr y => exact (hW ⟨y⟩).elim }
        map_rel_iff' := by intro x y; rfl }
    have hN : transportNeighborhood e (bitNeighborhood β) =
        joinExtensionNeighborhood (W:=W) (bitNeighborhood β) := by
      funext b
      ext z
      cases z with
      | inl x =>
        constructor
        · rintro ⟨y,hy,he⟩
          have he' : Sum.inl y = (Sum.inl x : V⊕W) := he
          exact (Sum.inl.inj he') ▸ hy
        · intro hz
          exact ⟨x,hz,rfl⟩
      | inr y => exact (hW ⟨y⟩).elim
    have hExt := isExtension_transport e (bitNeighborhood β) (bitProperty_extension P β hbit)
    rw [hN] at hExt
    exact hExt

end DoubleCritical
