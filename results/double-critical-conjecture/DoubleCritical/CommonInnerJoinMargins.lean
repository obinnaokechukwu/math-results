module

public import DoubleCritical.CommonBitNeighborhoodDegree
public import DoubleCritical.ProductGraph
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Numeric margins for the actual common inner join. Each common bit
neighborhood contains all copies except the distinguished one. -/

@[expose] public section
namespace DoubleCritical.ProductIsolation

theorem common_inner_join_margins {V : Type*} [Fintype V]
    (F : SimpleGraph V) (β : V→Bool) {p R : ℕ} (i₀ : Fin R)
    (hp : 1≤p) (hR : 2≤R) (hchi : chi F=10*p)
    (hV : 40*p≤Fintype.card V) :
    1≤R*p ∧ chi (copyJoin (I:=Fin R) F)=10*(R*p) ∧
    4*(10*(R*p))≤Fintype.card (Fin R×V) ∧
    (∀ b : Bool,18*(R*p)≤(commonBitNeighborhood F i₀ β b).ncard) := by
  refine ⟨Nat.mul_le_mul (show 1≤R by omega) hp,?_,?_,?_⟩
  · rw [chi_copyJoin,Fintype.card_fin,hchi]
    ring
  · rw [Fintype.card_prod,Fintype.card_fin]
    calc
      4*(10*(R*p))=R*(40*p) := by ring
      _ ≤ R*Fintype.card V := Nat.mul_le_mul_left _ hV
  · intro b
    have hb := commonBitNeighborhood_card_lower F β i₀ b
    rw [Fintype.card_fin] at hb
    have hn : 18*R≤(R-1)*40 := by omega
    calc
      18*(R*p)=(18*R)*p := by ring
      _ ≤ ((R-1)*40)*p := Nat.mul_le_mul_right _ hn
      _ = (R-1)*(40*p) := by ring
      _ ≤ (R-1)*Fintype.card V := Nat.mul_le_mul_left _ hV
      _ ≤ _ := hb

end DoubleCritical.ProductIsolation
