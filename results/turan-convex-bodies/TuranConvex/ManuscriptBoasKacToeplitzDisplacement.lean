module
public import Mathlib.Data.Finset.Prod

namespace TuranConvex
open scoped Finset

public theorem manuscript_toeplitz_displacement_right_card (N k : ℕ) :
    (((Finset.range N) ×ˢ (Finset.range N)).filter
      (fun p : ℕ × ℕ => p.1 = p.2 + k)).card = N - k := by
  let S := ((Finset.range N) ×ˢ (Finset.range N)).filter
    (fun p : ℕ × ℕ => p.1 = p.2 + k)
  change S.card = N - k
  rw [← Finset.card_range (N - k)]
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    have h := Finset.mem_filter.mp hp
    have h₁ := Finset.mem_range.mp (Finset.mem_product.mp h.1).1
    have hrel : p.1 = p.2 + k := h.2
    apply Finset.mem_range.mpr
    omega
  · intro p hp q hq he
    have h₁ := (Finset.mem_filter.mp hp).2
    have h₂ := (Finset.mem_filter.mp hq).2
    exact Prod.ext (h₁.trans ((congrArg (fun n : ℕ => n + k) he).trans h₂.symm)) he
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨(j + k, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)

public theorem manuscript_toeplitz_displacement_left_card (N k : ℕ) :
    (((Finset.range N) ×ˢ (Finset.range N)).filter
      (fun p : ℕ × ℕ => p.2 = p.1 + k)).card = N - k := by
  rw [← manuscript_toeplitz_displacement_right_card]
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, he⟩
  · intro p _ q _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro q hq
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hq
    exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂, h₁⟩, he⟩, rfl⟩

end TuranConvex
