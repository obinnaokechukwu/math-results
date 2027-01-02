module
public import Erdos1189.FreeSupportWeight
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

private theorem sum_geom_le_add_one_pow (b h:ℕ) :
    (∑ j∈Finset.range (h+1),b^j)≤(b+1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ]
    have hb:b^(h+1)≤b*(b+1)^h := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    calc
      _ ≤ (b+1)^h+b*(b+1)^h := Nat.add_le_add ih hb
      _ = (b+1)^(h+1) := by rw [pow_succ'];ring

/-- Number of ways to restore at most h fixed large-prime coordinates
from the actual fixed prime roster. No ordering or repeated choice
of a prime is counted. -/
theorem restored_subsets_card {P:Type*} [DecidableEq P] (F:Finset P) (h:ℕ) :
    (F.powerset.filter fun S=>S.card≤h).card ≤ (F.card+1)^h := by
  let C := (Finset.range (h+1)).biUnion (fun j=>F.powersetCard j)
  have hC:(F.powerset.filter fun S=>S.card≤h)⊆C := by
    intro S hs
    obtain ⟨hS,hcard⟩:=Finset.mem_filter.mp hs
    exact Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hS,rfl⟩⟩
  calc
    _ ≤ C.card := Finset.card_le_card hC
    _ ≤ ∑ j∈Finset.range (h+1),(F.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j∈Finset.range (h+1),F.card.choose j := by simp only [Finset.card_powersetCard]
    _ ≤ ∑ j∈Finset.range (h+1),F.card^j := Finset.sum_le_sum (fun j _=>Nat.choose_le_pow _ _)
    _ ≤ _ := sum_geom_le_add_one_pow _ _

/-- Actual multiplicity of a remaining free support after erasing fixed
large coordinates. Every compatible retained labelled pattern is
counted in its original large-part fibre. Restoring its fixed
coordinates has at most (1+b*)^h possibilities. -/
theorem restored_support_multiplicity {P R:Type*} [DecidableEq P] [DecidableEq R]
    (A:Finset R) (J:R → Finset P) (F:Finset P) (E:Finset P) (h N:ℕ)
    (hJ:∀ r∈A,(J r).card≤h)
    (hN:∀ T:Finset P,(A.filter fun r=>J r=T).card≤N) :
    (A.filter fun r=>(J r)\F=E).card≤(F.card+1)^h*N := by
  let B := A.filter (fun r=>(J r)\F=E)
  let C := F.powerset.filter (fun S=>S.card≤h)
  let g:R → Finset P:=fun r=>J r∩F
  have hg:∀ r∈B,g r∈C := by
    intro r hr
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      (Finset.card_le_card Finset.inter_subset_left).trans (hJ r (Finset.mem_filter.mp hr).1)⟩
  have hrow (S:Finset P) :
      (B.filter fun r=>g r=S).card≤N := by
    apply le_trans (Finset.card_le_card (t:=A.filter fun r=>J r=E∪S) ?_) (hN _)
    intro r hr
    obtain ⟨hb,hg⟩:=Finset.mem_filter.mp hr
    obtain ⟨ha,he⟩:=Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨ha,?_⟩
    have hD:J r=(J r\F)∪(J r∩F) := by
      ext q
      simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
      by_cases hq:q∈F <;> simp [hq]
    rw [hD,he,←hg]
  calc
    _ = B.card := rfl
    _ = ∑ S∈C,(B.filter fun r=>g r=S).card := Finset.card_eq_sum_card_fiberwise hg
    _ ≤ ∑ _S∈C,N := Finset.sum_le_sum (fun S _=>hrow S)
    _ = C.card*N := by simp only [Finset.sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (restored_subsets_card F h)

end Erdos1189
