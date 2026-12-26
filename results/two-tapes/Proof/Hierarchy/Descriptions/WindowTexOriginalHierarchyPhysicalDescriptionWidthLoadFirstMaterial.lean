module
public import WindowTexOriginalHierarchyPhysicalDescriptionWidthLoadMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalDescriptionHeaderClearFirstMaterial {p : Nat} (d : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool)) (entry : c.state=0):
    ∀ t<2,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionHeaderClearTableMaterial d)) t c).state≠2:=by
  intro t ht bad
  have values : t=0∨t=1:=by omega
  rcases values with rfl|rfl
  · exact (by decide : (0:Fin 3)≠2) (entry.symm.trans bad)
  · have state : (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionHeaderClearTableMaterial d) c).state=1:=by
      unfold texHierarchyOrdinaryStepMaterial
      rw [entry]
      rfl
    exact (by decide : (1:Fin 3)≠2) (state.symm.trans bad)

theorem texHierarchyPhysicalDescriptionWidthLoadFirstMaterial {p : Nat} (d w : Fin p) (apart : d≠w) (a : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool)) (entry : c.state=0)
    (marks : ∀ i<a,c.tape (d,c.heads d+Int.ofNat i)=some true)
    (delimiter : c.tape (d,c.heads d+Int.ofNat a)=some false)
    (sentinel : c.tape (w,c.heads w-1)=none):
    ∀ t<a+1+1+(a+2)+1+2,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionWidthLoadTableMaterial d w)) t
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr 2:=by
  let T:=texHierarchyPhysicalPayloadCopyHomeTableMaterial d w
  let U:=texHierarchyPhysicalDescriptionHeaderClearTableMaterial d
  let cut:=a+1+1+(a+2)
  let seed : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3⊕Fin 4) (Option Bool):=texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut seed
  obtain ⟨done,_hd,_hw,_desc,_marksW,_delimiterW,_homeW,_exterior,_park,_echo,first⟩:=
    texHierarchyPhysicalPayloadCopyHomeMaterial d w apart a c entry marks delimiter sentinel
  have early : ∀ t<cut,texHierarchyPhysicalDescriptionWidthLoadGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    change texHierarchyPhysicalDescriptionWidthLoadGateMaterial st=none
    have ne : st≠.inr 2:=first t ht
    cases eq : st with
    | inl _=>rfl
    | inr j=>
      have neq : j≠2:=by intro same;exact ne (by rw [eq,same])
      simp [texHierarchyPhysicalDescriptionWidthLoadGateMaterial,neq]
  have hit : texHierarchyPhysicalDescriptionWidthLoadGateMaterial mid.state=some 0:=by rw [show mid.state=.inr 2 from done] <;> rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  intro t ht impossible
  exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalDescriptionWidthLoadGateMaterial seed cut 2 0 early hit
    (fun st=>st=2) (fun j hj=>texHierarchyPhysicalDescriptionHeaderClearFirstMaterial d next rfl j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
