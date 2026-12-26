module
public import WindowTexOriginalHierarchyPhysicalEncodedBlocksInvariantMaterial
public import WindowTexOriginalHierarchyOrdinaryInputTagAdapterMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual physically loaded contiguous source blocks,
plus their measured unchanged blank exterior, prove the
entire encoded ordinary work tape for the full original
binary input. Every out-of-range block is independently
established blank, including negative addresses. -/
theorem texHierarchyPhysicalLoadedInputTapeChartMaterial (a : Nat) (room : 3≤a)
    (input : List Bool) (base : Int) (before after : Int → Option Bool)
    (cold : ∀ z,before z=none)
    (words : ∀ i,(hi:i<input.length) → TexHierarchyPhysicalEncodedSymbolMaterial after
      (base+Int.ofNat (a*i)) (if input[i] then 2 else 1))
    (outside : ∀ z,z<base∨base+Int.ofNat (a*input.length)≤z → after z=before z):
    TexHierarchyPhysicalEncodedTapeMaterial (a:=a) after base
      (texHierarchyOrdinaryBinaryInputAtMaterial
        (⟨0,by omega⟩:Fin a) ⟨1,by omega⟩ ⟨2,by omega⟩ input):=by
  intro z
  let addr:=texHierarchyPhysicalBlockAddressMaterial base a z
  have apos : 0<(Int.ofNat a):=by simp only [Int.ofNat_eq_natCast];omega
  by_cases nonneg : 0≤z
  · let i:=z.toNat
    have zEq : Int.ofNat i=z:=Int.toNat_of_nonneg nonneg
    have addrEq : addr=base+Int.ofNat (a*i):=by
      dsimp [addr,texHierarchyPhysicalBlockAddressMaterial]
      rw [←zEq]
      simp only [Int.ofNat_eq_natCast]
    by_cases inside : i<input.length
    · have bitEq : input[i]?=some input[i]:=List.getElem?_eq_getElem inside
      cases bit : input[i] with
      | false=>
        have symbol : (texHierarchyOrdinaryBinaryInputAtMaterial
            (⟨0,by omega⟩:Fin a) ⟨1,by omega⟩ ⟨2,by omega⟩ input z).val=1:=by
          unfold texHierarchyOrdinaryBinaryInputAtMaterial
          rw [ite_eq_left nonneg]
          change (match input[i]? with | none=>(⟨0,by omega⟩:Fin a) | some false=>⟨1,by omega⟩ | some true=>⟨2,by omega⟩).val=1
          rw [bitEq,bit]
        change TexHierarchyPhysicalEncodedSymbolMaterial after addr _
        rw [symbol,addrEq]
        have h:=words i inside
        rw [bit] at h
        exact h
      | true=>
        have symbol : (texHierarchyOrdinaryBinaryInputAtMaterial
            (⟨0,by omega⟩:Fin a) ⟨1,by omega⟩ ⟨2,by omega⟩ input z).val=2:=by
          unfold texHierarchyOrdinaryBinaryInputAtMaterial
          rw [ite_eq_left nonneg]
          change (match input[i]? with | none=>(⟨0,by omega⟩:Fin a) | some false=>⟨1,by omega⟩ | some true=>⟨2,by omega⟩).val=2
          rw [bitEq,bit]
        change TexHierarchyPhysicalEncodedSymbolMaterial after addr _
        rw [symbol,addrEq]
        have h:=words i inside
        rw [bit] at h
        exact h
    · have absent : input[i]?=none:=List.getElem?_eq_none (by omega)
      have symbol : (texHierarchyOrdinaryBinaryInputAtMaterial
          (⟨0,by omega⟩:Fin a) ⟨1,by omega⟩ ⟨2,by omega⟩ input z).val=0:=by
        unfold texHierarchyOrdinaryBinaryInputAtMaterial
        rw [ite_eq_left nonneg]
        change (match input[i]? with | none=>(⟨0,by omega⟩:Fin a) | some false=>⟨1,by omega⟩ | some true=>⟨2,by omega⟩).val=0
        rw [absent]
      have far : a*input.length≤a*i:=Nat.mul_le_mul_left _ (by omega)
      have blank : after addr=none:=by
        apply (outside addr (Or.inr ?_)).trans (cold addr)
        rw [addrEq]
        have castFar : Int.ofNat (a*input.length)≤Int.ofNat (a*i):=Int.ofNat_le.mpr far
        omega
      change TexHierarchyPhysicalEncodedSymbolMaterial after addr _
      rw [symbol]
      exact ⟨fun j hj=>False.elim (Nat.not_lt_zero j hj),by simpa using (show after addr≠some true from by rw [blank];decide)⟩
  · have symbol : (texHierarchyOrdinaryBinaryInputAtMaterial
        (⟨0,by omega⟩:Fin a) ⟨1,by omega⟩ ⟨2,by omega⟩ input z).val=0:=by
      unfold texHierarchyOrdinaryBinaryInputAtMaterial
      rw [ite_eq_right nonneg]
    have left : addr<base:=by
      have lt : z<0:=by omega
      have neg : Int.ofNat a*z< Int.ofNat a*0:=Int.mul_lt_mul_of_pos_left lt apos
      dsimp [addr,texHierarchyPhysicalBlockAddressMaterial]
      rw [Int.mul_zero] at neg
      simp only [Int.ofNat_eq_natCast] at neg
      omega
    have blank : after addr=none:=(outside addr (Or.inl left)).trans (cold addr)
    change TexHierarchyPhysicalEncodedSymbolMaterial after addr _
    rw [symbol]
    exact ⟨fun j hj=>False.elim (Nat.not_lt_zero j hj),by simpa using (show after addr≠some true from by rw [blank];decide)⟩

end TwoTapes.Physical.Preparation
