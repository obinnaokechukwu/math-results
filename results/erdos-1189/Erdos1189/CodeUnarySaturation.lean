module
public import Erdos1189.ControlBlockSaturation
public import Erdos1189.CodeWordCount
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- A product of positive integer factors all at least l attains
l^h only if each factor is exactly l. -/
theorem positive_product_saturated {I:Type*} [Fintype I] [DecidableEq I]
    (l:ℕ) (hl:0<l) (f:I → ℕ) (hf:∀ i,l≤f i)
    (hprod:(∏ i,f i)=l^(Fintype.card I)) : ∀ i,f i=l := by
  intro i
  have hrest:∏ _j∈(Finset.univ:Finset I).erase i,l≤∏ j∈(Finset.univ:Finset I).erase i,f j :=
    Finset.prod_le_prod (fun j _=>hf j)
  have hpos:0<∏ _j∈(Finset.univ:Finset I).erase i,l:=by
    rw [Finset.prod_const]
    exact Nat.pow_pos hl
  have htotal: (∏ j:I,f j)=f i*(∏ j∈(Finset.univ:Finset I).erase i,f j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hconst:l^(Fintype.card I)=l*(∏ _j∈(Finset.univ:Finset I).erase i,l) := by
    calc
      l^(Fintype.card I) = (∏ _j:I,l) := by simp
      _ = _ := (Finset.mul_prod_erase (Finset.univ:Finset I) (fun _=>l) (Finset.mem_univ i)).symm
  by_contra hn
  have hi:l<f i:=lt_of_le_of_ne (hf i) (Ne.symm hn)
  have hlt:l*(∏ _j∈(Finset.univ:Finset I).erase i,l)<
      f i*(∏ _j∈(Finset.univ:Finset I).erase i,l):=Nat.mul_lt_mul_of_pos_right hi hpos
  have hle:=Nat.mul_le_mul_left (f i) hrest
  rw [htotal,hconst] at hprod
  omega

/-- The exact bin codeword cardinal l^h forces every actual
one-coordinate row in all h code blocks. -/
theorem code_unary_budget_saturated {R:Type*} [DecidableEq R] {h:ℕ}
    {m:Fin h → ℕ} (A:Finset R) (B:Fin h → Finset R)
    (a:R → ∀ i,Fin (m i)) (l:ℕ) (hl:0<l) (hm:∀ i,l≤m i)
    (hB:∀ i,(B i).card=m i-l)
    (hcard:Fintype.card (SurvivingCodeword A B a)=l^h) :
    ∀ i,B i⊆A := by
  let f:=fun i:Fin h=>(unaryCodeSurvivors A B a i).card
  have hp:(∏ i,f i)=l^Fintype.card (Fin h):=by
    rw [Fintype.card_fin]
    rw [Fintype.card_pi] at hcard
    simpa only [Fintype.card_coe,f] using hcard
  have hge:∀ i,l≤f i:=fun i=>unaryCodeSurvivors_card_ge A B a l i (hm i) (le_of_eq (hB i))
  have he:=positive_product_saturated l hl f hge hp
  intro i
  exact unary_budget_saturated A (B i) (fun r=>a r i) (hm i) (hB i) (he i)

end Erdos1189
