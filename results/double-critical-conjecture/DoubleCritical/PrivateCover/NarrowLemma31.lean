module

public import DoubleCritical.PrivateCover.Assembly
public import DoubleCritical.PrivateCover.NarrowField

/-! Literal Lemma 3.1, with no field or covering hypotheses left over. -/

@[expose] public section
namespace DoubleCritical.PrivateCover

theorem lemma31_narrow (j : ℕ) (hj : 3≤j) (hodd : Odd j)
    (U : Type*) [Fintype U]
    (hlo : 2^j/2≤Fintype.card U) (hhi : Fintype.card U≤2^j) :
    Lemma31Conclusion j U := by
  classical
  have hj0 : j≠0 := by omega
  let : Fintype (Narrow.RootField j) := Fintype.ofFinite _
  have hcard : Fintype.card (Narrow.RootField j)=2^j := by
    rw [← Nat.card_eq_fintype_card,Narrow.rootField_card j hj0]
  refine lemma31_from_field (K:=Narrow.RootField j) (U:=U) j hj
    ?_ hcard (Narrow.cube_bijective j hodd hj0) hlo hhi
  apply Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
  change (2 : ℕ) ^ _ = 2 ^ j
  rw [← Narrow.rootField_card j hj0]
  symm
  conv_rhs =>
    arg 1
    rw [← Nat.card_zmod 2]
  let kf : Field (ZMod 2) := inferInstance
  let vf : Field (Narrow.RootField j) := inferInstance
  let m := @Algebra.toModule (ZMod 2) (Narrow.RootField j) _ _ (Narrow.rootAlgebra j)
  exact @Module.natCard_eq_pow_finrank (ZMod 2) (Narrow.RootField j)
    kf.toDivisionRing vf.toCommRing.toRing.toAddCommGroup m
    (@Module.Finite.of_finite (ZMod 2) (Narrow.RootField j) _ _ m inferInstance)

end DoubleCritical.PrivateCover
