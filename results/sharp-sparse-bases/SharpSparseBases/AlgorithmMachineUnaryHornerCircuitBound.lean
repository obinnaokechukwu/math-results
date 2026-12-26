module
public import SharpSparseBases.AlgorithmMachineDescriptorArithmeticCircuit
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryHornerCircuit
open UnaryHornerGate (words result price)
def growth : ℕ→ℕ→ℕ
 | 0,U=>U
 | n+1,U=>growth n (U*U+U)
def clock : ℕ→ℕ→ℕ
 | 0,_=>1
 | n+1,U=>2*U*U+13*U+23+clock n (U*U+U)
/-- Every gate has three real copy scans, a real Horner run, and two
charged drains; the bound includes all those transitions. -/
theorem gate_bound {S:ℕ} (g:Gate S) (v:Fin S→ℕ) (U:ℕ) (h:∀ i,v i≤U):
    price g.route v≤2*U*U+13*U+23:=by
  have h0:=h (g.route 0)
  have h1:=h (g.route 1)
  have h2:=h (g.route 2)
  have hp:v (g.route 0)*(2*v (g.route 1)+3)≤U*(2*U+3):=Nat.mul_le_mul h0 (by omega)
  unfold price
  rw [LocalRouteCopy.priceFrom]
  simp only [words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,List.length_replicate]
  rw [dite_eq_left (by decide),LocalRouteCopy.priceFrom]
  simp only [words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,List.length_replicate]
  rw [dite_eq_left (by decide),LocalRouteCopy.priceFrom]
  simp only [words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,List.length_replicate]
  rw [dite_eq_right (by decide)]
  change (2*v (g.route 0)+4+(2*v (g.route 1)+4+(2*v (g.route 2)+4+1)))+1+
    (v (g.route 0)*(2*v (g.route 1)+3)+2*v (g.route 2)+4)+(v (g.route 1)+v (g.route 2)+3)+1 ≤ 2*U*U+13*U+23
  have he:U*(2*U+3)=2*U*U+3*U:=by ring
  rw [he] at hp
  omega
theorem update_bound {S:ℕ} (g:Gate S) (v:Fin S→ℕ) (U:ℕ) (h:∀ i,v i≤U):
    ∀ i,update g v i≤U*U+U:=by
  intro i;by_cases hi:i=g.dst
  · subst i;rw [update,Function.update_self]
    exact Nat.add_le_add (Nat.mul_le_mul (h _) (h _)) (h _)
  · rw [update,Function.update_of_ne hi];exact (h i).trans (Nat.le_add_left U _)
theorem price_bound {S L:ℕ} (g:Fin L→Gate S) (i:ℕ) (v:Fin S→ℕ) (U:ℕ) (h:∀ j,v j≤U):
    priceFrom g i v≤clock (L-i) U:=by
  by_cases hi:i<L
  · rw [priceFrom,dite_eq_left hi,show L-i=(L-(i+1))+1 by omega,clock]
    apply Nat.add_le_add (gate_bound _ _ U h)
    exact price_bound g (i+1) (update (g ⟨i,hi⟩) v) (U*U+U) (update_bound _ _ U h)
  · rw [priceFrom,dite_eq_right hi,show L-i=0 by omega];rfl
termination_by L-i
theorem value_bound {S L:ℕ} (g:Fin L→Gate S) (i:ℕ) (v:Fin S→ℕ) (U:ℕ) (h:∀ j,v j≤U):
    ∀ j,evalFrom g i v j≤growth (L-i) U:=by
  by_cases hi:i<L
  · rw [evalFrom,dite_eq_left hi,show L-i=(L-(i+1))+1 by omega,growth]
    exact value_bound g (i+1) (update (g ⟨i,hi⟩) v) (U*U+U) (update_bound _ _ U h)
  · rw [evalFrom,dite_eq_right hi,show L-i=0 by omega];exact h
termination_by L-i
end SharpSparseBases.Algorithm.Binary.UnaryHornerCircuit
namespace SharpSparseBases.Algorithm.Binary.DescriptorArithmeticCircuit
open UnaryHornerCircuit
theorem seed_bound (R C N B g k U:ℕ) (hR:R≤U) (hC:C≤U) (hN:N≤U) (hB:B≤U) (hg:g≤U) (hk:k≤U) (hU:1≤U):
    ∀ i,seed R C N B g k i≤U:=by
  intro i;fin_cases i <;> simp [seed] <;> omega
theorem encoded_price_bound (R C N B g k U:ℕ) (hR:R≤U) (hC:C≤U) (hN:N≤U) (hB:B≤U) (hg:g≤U) (hk:k≤U) (hU:1≤U):
    priceFrom gates 0 (seed R C N B g k)≤clock L U:=
  price_bound gates 0 _ U (seed_bound R C N B g k U hR hC hN hB hg hk hU)
theorem encoded_value_bound (R C N B g k U:ℕ) (hR:R≤U) (hC:C≤U) (hN:N≤U) (hB:B≤U) (hg:g≤U) (hk:k≤U) (hU:1≤U):
    ∀ i,values R C N B g k i≤growth L U:=
  value_bound gates 0 _ U (seed_bound R C N B g k U hR hC hN hB hg hk hU)
end SharpSparseBases.Algorithm.Binary.DescriptorArithmeticCircuit
