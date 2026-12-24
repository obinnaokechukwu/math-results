module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max

open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_fejer_trim_to_true_hermitian_outer_degree
    (m : ℕ) (a : ℤ → ℂ)
    (hSupp : ∀ k ∉ Finset.Icc (-(m : ℤ)) (m : ℤ), a k = 0)
    (hSym : ∀ k, a (-k) = conj (a k)) :
    (∀ k, a k = 0) ∨
      ∃ n ≤ m, a (-(n : ℤ)) ≠ 0 ∧ a (n : ℤ) ≠ 0 ∧
        ∀ k ∉ Finset.Icc (-(n : ℤ)) (n : ℤ), a k = 0 := by
  classical
  by_cases hz : ∀ k, a k = 0
  · exact Or.inl hz
  have hNZ : ∃ k, a k ≠ 0 := not_forall.mp hz
  let U := (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun k => a k ≠ 0)
  let V := U.image Int.natAbs
  have hU (k : ℤ) (hk : a k ≠ 0) : k ∈ U :=
    Finset.mem_filter.mpr ⟨by
      by_contra hx
      exact hk (hSupp k hx), hk⟩
  have hV : V.Nonempty := by
    obtain ⟨k,hk⟩ := hNZ
    exact ⟨k.natAbs, Finset.mem_image.mpr ⟨k,hU k hk,rfl⟩⟩
  let n := V.max' hV
  obtain ⟨k,hk,hkn⟩ := Finset.mem_image.mp (V.max'_mem hV)
  have hk' := Finset.mem_filter.mp hk
  have hkB := Finset.mem_Icc.mp hk'.1
  have hn : n ≤ m := by
    cases k with
    | ofNat k =>
      rw [Int.natAbs_ofNat'] at hkn
      rw [Int.ofNat_eq_natCast] at hkB
      omega
    | negSucc k =>
      rw [Int.natAbs_negSucc] at hkn
      rw [Int.negSucc_eq] at hkB
      omega
  have hflip (j : ℤ) (hj : a j ≠ 0) : a (-j) ≠ 0 := by
    intro h
    rw [hSym j] at h
    let σ : ℂ ≃+* ℂ := starRingAut
    have h' : σ (a j) = σ 0 := h.trans (map_zero σ).symm
    exact hj (σ.injective h')
  have hkSign : k = (n : ℤ) ∨ k = -(n : ℤ) := by
    cases k with
    | ofNat k =>
      rw [Int.natAbs_ofNat'] at hkn
      rw [Int.ofNat_eq_natCast]
      omega
    | negSucc k =>
      rw [Int.natAbs_negSucc] at hkn
      rw [Int.negSucc_eq]
      omega
  have hSignBoth : a (-(n : ℤ)) ≠ 0 ∧ a (n : ℤ) ≠ 0 := by
    rcases hkSign with h | h
    · have hp : a (n : ℤ) ≠ 0 := h ▸ hk'.2
      exact ⟨hflip _ hp,hp⟩
    · have hp : a (-(n : ℤ)) ≠ 0 := h ▸ hk'.2
      exact ⟨hp,by simpa only [neg_neg] using hflip _ hp⟩
  refine Or.inr ⟨n,hn,hSignBoth.1,hSignBoth.2,?_⟩
  intro j hj
  by_contra hnz
  have hjV : j.natAbs ∈ V := Finset.mem_image.mpr ⟨j,hU j hnz,rfl⟩
  have hb : j.natAbs ≤ n := V.le_max' _ hjV
  apply hj
  apply Finset.mem_Icc.mpr
  cases j with
  | ofNat j =>
    rw [Int.natAbs_ofNat'] at hb
    rw [Int.ofNat_eq_natCast]
    omega
  | negSucc j =>
    rw [Int.natAbs_negSucc] at hb
    rw [Int.negSucc_eq]
    omega

end TuranConvex
