module
public import Erdos1189.PatternPrimeRosters
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Type/copy tags are counted by the exact sum of w_A. -/
theorem construction_tag_card {I:Type*} [Fintype I] [DecidableEq I]
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) :
    Fintype.card (Σ A:ConstructionType large u x,Fin (w A))=∑ A,w A := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem construction_tag_card_le {I:Type*} [Fintype I] [DecidableEq I]
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (M:ℕ) (hw:∀ A,w A≤M) :
    Fintype.card (Σ A:ConstructionType large u x,Fin (w A))≤
      Fintype.card (ConstructionType large u x)*M := by
  rw [construction_tag_card]
  exact (Finset.sum_le_sum (fun A _=>hw A)).trans (by simp)

/-- Distinct actual prime values identify their finite support via
divisibility of its product. This is the unique factorization fact
used to count the possible actual large parts J. -/
theorem prime_support_dvd_iff {P:Type*} [DecidableEq P] (p:P → ℕ)
    (hp:∀ q,(p q).Prime) (hinj:Function.Injective p) (q:P) (S:Finset P) :
    p q∣∏ r∈S,p r ↔ q∈S := by
  induction S using Finset.induction_on with
  | empty =>
    have hn:¬p q∣1:=fun h=>(hp q).ne_one (Nat.dvd_one.mp h)
    simp [hn]
  | insert r S hr ih =>
    rw [Finset.prod_insert hr,(hp q).dvd_mul,ih,Finset.mem_insert]
    have hqr:p q∣p r ↔ q=r := by
      constructor
      · intro he
        exact hinj (((Nat.dvd_prime (hp r)).mp he).resolve_left (hp q).ne_one)
      · rintro rfl
        exact dvd_rfl
    rw [hqr]

theorem prime_support_product_injective {P:Type*} [DecidableEq P] (p:P → ℕ)
    (hp:∀ q,(p q).Prime) (hinj:Function.Injective p) :
    Function.Injective (fun S:Finset P=>∏ q∈S,p q) := by
  intro S T he
  change (∏ q∈S,p q)=(∏ q∈T,p q) at he
  ext q
  rw [←prime_support_dvd_iff p hp hinj q S,←prime_support_dvd_iff p hp hinj q T,he]

/-- The actual large parts have distinct positive integer products ≤x,
hence at most x of them, not merely a bound on types. -/
theorem bounded_prime_supports_card {P:Type*} [DecidableEq P] (p:P → ℕ)
    (hp:∀ q,(p q).Prime) (hinj:Function.Injective p)
    (J:Finset (Finset P)) (x:ℕ) (hJ:∀ S∈J,(∏ q∈S,p q)≤x) :
    J.card≤x := by
  have hsub:J.image (fun S=>∏ q∈S,p q)⊆Finset.Icc 1 x:=by
    intro n hn
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hn
    have hpos:0<∏ q∈S,p q:=Finset.prod_pos (fun q _=>(hp q).pos)
    exact Finset.mem_Icc.mpr ⟨hpos,hJ S hS⟩
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (prime_support_product_injective p hp hinj).injOn] at hcard
  simpa using hcard

end Erdos1189
