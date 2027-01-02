module
public import Erdos1189.Basic
public import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Distinct powers of two, even the full range through height a, leave an
integer uncovered under any simultaneous assignment of residues. -/
theorem pure_binary_escape (a : ℕ) (c : ℕ → ℤ) :
    ∃ z : ℤ, ∀ j : ℕ, 1 ≤ j → j ≤ a → ¬((2^j : ℕ):ℤ) ∣ z-c (2^j) := by
  induction a with
  | zero => exact ⟨0, fun j hj hja => by omega⟩
  | succ a ih =>
    obtain ⟨z,hz⟩ := ih
    have hd : ∀ j : ℕ, j≤a → (2^j : ℕ) ∣ 2^a :=
      fun j hj => pow_dvd_pow _ hj
    by_cases h : ((2^(a+1) : ℕ):ℤ) ∣ z-c (2^(a+1))
    · refine ⟨z+((2^a : ℕ):ℤ),?_⟩
      intro j hj hja hh
      by_cases hsmall : j ≤ a
      · apply hz j hj hsmall
        have hp := (modulus_hit_periodic (hd j hsmall) (c (2^j)) z 1).mp
        apply hp
        simpa only [one_mul] using hh
      · have he : j=a+1 := by omega
        subst j
        have hdiff := dvd_sub hh h
        have hnot : ¬((2^(a+1) : ℕ):ℤ) ∣ ((2^a : ℕ):ℤ) := by
          intro hh'
          have hnat := Int.natCast_dvd_natCast.mp hh'
          have hpos : 0 < (2:ℕ)^a := pow_pos (by decide) _
          have hle := Nat.le_of_dvd hpos hnat
          rw [pow_succ] at hle
          omega
        apply hnot
        have he : z+((2^a : ℕ):ℤ)-c (2^(a+1))-(z-c (2^(a+1))) =
            ((2^a : ℕ):ℤ) := by omega
        rwa [he] at hdiff
    · exact ⟨z,fun j hj hja => by
        by_cases hsmall : j≤a
        · exact hz j hj hsmall
        · have he : j=a+1 := by omega
          subst j
          exact h⟩

theorem not_coverable_of_binary_period (S : Finset ℕ) (a : ℕ)
    (hdiv : ∀ n∈S,n∣2^a) : ¬Coverable S := by
  rintro ⟨hv,c,hc⟩
  obtain ⟨z,hz⟩ := pure_binary_escape a c
  obtain ⟨n,hn,hh⟩ := hc z
  obtain ⟨j,hja,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (hdiv n hn)
  have hj : 1≤j := by
    by_contra h
    have hj0 : j=0 := by omega
    have hv' := hv n hn
    simp [hj0] at he
    omega
  subst n
  exact hz j hj hja hh

end Erdos1189
