module

public import DoubleCritical.LabelPadding
public import DoubleCritical.AppendixAConstants
import Lean.Elab.Tactic.Omega

/-! Section 7 noncircular uniform copy budget. Both bounds are functions
of a SINGLE factor's cardinality, number of phases and deletion cap h.
The width budget is proved from the actual §4 odd exponent bound and
Lemma 3.1 per-block dimensions. Increasing R adds targets but does not
increase any bound used to choose R. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators

def requestLabelBound (n h : ℕ) := n+h
def requestBlockBound (P h : ℕ) := P+h*(P+h+1)

def uniformCopyCount (n P h : ℕ) :=
  2+96*requestBlockBound P h*(12*requestLabelBound n h*(requestBlockBound P h+3))

theorem width_sum_le {b j : ℕ} (width : Fin b→ℕ) (hw : ∀ g,width g≤96*j) :
    (∑ g,width g)≤96*b*j := by
  calc
    _ ≤ ∑ _g : Fin b,96*j := Finset.sum_le_sum (fun g _ => hw g)
    _ = 96*b*j := by simp [Nat.mul_comm,Nat.mul_left_comm]

theorem uniform_width_fits {n P h s0 b j : ℕ} (width : Fin b→ℕ)
    (hs : s0≤requestLabelBound n h) (hb : b≤requestBlockBound P h)
    (hj : 2^j<12*s0*(b+3)) (hw : ∀ g,width g≤96*j) :
    (∑ g,width g)+1≤uniformCopyCount n P h := by
  have hb' : b+3≤requestBlockBound P h+3 := Nat.add_le_add_right hb _
  have hjmax : j≤12*requestLabelBound n h*(requestBlockBound P h+3) := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 12 hs) hb'
    have hjlt : j < 2^j := Nat.lt_two_pow_self
    exact hjlt.le.trans (hj.le.trans hh)
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 96 hb) hjmax
  have hsum := width_sum_le width hw
  unfold uniformCopyCount
  omega

/-- The least odd exponent in §4 has this exact upper bound, for every
nonempty actual finite request system. -/
theorem uniform_odd_exponent (s0 b : ℕ) (hs : 0<s0) (hb : 0<b) :
    ∃ j, 3≤j ∧ j%2=1 ∧ 3*s0*(b+3)≤2^j ∧ 2^j<12*s0*(b+3) := by
  have hN : 2<3*s0*(b+3) := by
    have h1 : 3≤3*s0 := by omega
    have h2 : 4≤b+3 := by omega
    have hn := Nat.mul_le_mul h1 h2
    omega
  obtain ⟨j,h3,ho,hl,hu,_⟩ := exists_least_odd_power (3*s0*(b+3)) hN
  have he : 4*(3*s0*(b+3))=12*s0*(b+3) := by
    calc
      4*(3*s0*(b+3)) = (4*(3*s0))*(b+3) := (Nat.mul_assoc 4 (3*s0) (b+3)).symm
      _ = ((4*3)*s0)*(b+3) := congrArg (fun k : ℕ => k*(b+3)) (Nat.mul_assoc 4 3 s0).symm
      _ = 12*s0*(b+3) := rfl
  exact ⟨j,h3,ho,hl,he ▸ hu⟩

/-- For the d=96, h=3 instance, the actual manuscript R is sufficient,
using the tighter Appendix A logarithmic estimate instead of the
general coarse bound above. -/
theorem appendixA_uniform_width_fits {s0 b j : ℕ} (width : Fin b→ℕ)
    (hs : s0≤ExplicitConstants.n96+3)
    (hb : b≤4*ExplicitConstants.P96+12)
    (hj : 2^j<12*s0*(b+3)) (hw : ∀ g,width g≤96*j) :
    (∑ g,width g)+1≤ExplicitConstants.R96 := by
  have ha := (ExplicitConstants.appendixA_bit_budget s0 b j hs hb hj).2
  have hbnd := width_sum_le width hw
  omega

theorem requestBlockBound_three (P : ℕ) : requestBlockBound P 3=4*P+12 := by
  simp [requestBlockBound,Nat.mul_add]
  omega

end DoubleCritical.ProductIsolation
