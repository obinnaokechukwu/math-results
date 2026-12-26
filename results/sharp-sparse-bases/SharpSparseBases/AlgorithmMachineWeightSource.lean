module
public import SharpSparseBases.AlgorithmMachineWeightScan
public import SharpSparseBases.AlgorithmMachineRoundSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightScan
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

def labelCost (costMid:Fin d→ℚ) (costLast:ℚ):Recount.Label R N Z→ℚ
  | .inl _=>1 | .inr (.inl q)=>costMid q.1 | .inr (.inr _)=>costLast

theorem dot_map {A:Type} (l:List A) (f:A→Bool) (g:A→ℕ) :
    dot (l.map f) (l.map g)=(l.map fun x=>term (f x) (g x)).sum := by
  induction l with
  | nil=>rfl
  | cons x l ih=>simp [dot] at *

theorem cost_sum (costMid:Fin d→ℚ) (costLast:ℚ) (box:GridBox R N Z) :
    ∑ q:Recount.Label R N Z, (if Recount.labelHit box q then labelCost costMid costLast q else 0)
      =gridBoxCost costMid costLast box := by
  classical
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Recount.labelHit,labelCost,decide_eq_true_eq,gridBoxCost]
  have hrow:(∑ x:Fin R,if x∈box.rows then (1:ℚ) else 0)=box.rows.card:=by simp
  have hm (i:Fin d):(∑ z:Z i,if z∈box.middle i then costMid i else 0)=costMid i*(box.middle i).card:=by
    rw [←Finset.sum_filter]
    simp [Finset.sum_const,mul_comm]
  have hl:(∑ y:Fin N,if y∈box.last then costLast else 0)=costLast*box.last.card:=by
    rw [←Finset.sum_filter]
    simp [Finset.sum_const,mul_comm]
  rw [hrow,hl,Finset.sum_congr rfl (fun i _=>hm i)]
  ring

def clearedDot (order:List (Recount.Label R N Z)) (box:GridBox R N Z)
    (weight:Recount.Label R N Z→ℕ):ℕ :=
  dot (Recount.sourceRow order box) (order.map weight)

theorem clearedDot_exact (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hn:order.Nodup)
    (box:GridBox R N Z) (weight:Recount.Label R N Z→ℕ) (D:ℕ) (_hD:0<D)
    (costMid:Fin d→ℚ) (costLast:ℚ)
    (hw:∀q,(weight q:ℚ)/D=labelCost costMid costLast q) :
    (clearedDot order box weight:ℚ)/D=gridBoxCost costMid costLast box := by
  classical
  have he:order.toFinset=Finset.univ:=by ext q;simp [ho q]
  rw [clearedDot,Recount.sourceRow,dot_map,←List.sum_toFinset _ hn,he]
  push_cast
  rw [Finset.sum_div,←cost_sum costMid costLast box]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h:Recount.labelHit box q=true
  · simp [term,h,hw]
  · have hb:Recount.labelHit box q=false:=Bool.eq_false_of_not_eq_true h
    simp [term,hb]

def sourceFraction (order:List (Recount.Label R N Z)) (weight:Recount.Label R N Z→ℕ)
    (D:ℕ) (hD:0<D) (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z))
    (hmarks:0<(newlyServed remaining t).card):Fraction :=
  ⟨clearedDot order t.box weight,D*(newlyServed remaining t).card,Nat.mul_pos hD hmarks⟩

theorem sourceFraction_exact (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hn:order.Nodup)
    (weight:Recount.Label R N Z→ℕ) (D:ℕ) (hD:0<D)
    (costMid:Fin d→ℚ) (costLast:ℚ)
    (hw:∀q,(weight q:ℚ)/D=labelCost costMid costLast q)
    (remaining:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z))
    (hmarks:0<(newlyServed remaining t).card)
    (hcost:t.cost=gridBoxCost costMid costLast t.box) :
    (sourceFraction order weight D hD remaining t hmarks).value=ratio remaining t := by
  unfold sourceFraction Fraction.value ratio
  push_cast
  rw [←div_div,clearedDot_exact order ho hn t.box weight D hD costMid costLast hw,←hcost]


def commonDen (frac:Recount.Label R N Z→Fraction):ℕ:=∏ q,(frac q).denominator

def clearedWeight (frac:Recount.Label R N Z→Fraction) (q:Recount.Label R N Z):ℕ:=
  (frac q).numerator.toNat * ∏ v∈Finset.univ.erase q,(frac v).denominator

omit [∀i,DecidableEq (Z i)] in
theorem commonDen_pos (frac:Recount.Label R N Z→Fraction):0<commonDen frac := by
  unfold commonDen
  exact Finset.prod_pos fun q _=>(frac q).positive

theorem clearedWeight_exact (frac:Recount.Label R N Z→Fraction) (q:Recount.Label R N Z)
    (h:0≤(frac q).numerator) :
    (clearedWeight frac q:ℚ)/commonDen frac=(frac q).value := by
  have hprod:(frac q).denominator*(∏v∈Finset.univ.erase q,(frac v).denominator)=commonDen frac:=
    Finset.mul_prod_erase (Finset.univ : Finset (Recount.Label R N Z)) (fun v=>(frac v).denominator) (Finset.mem_univ q)
  have hp:0<(∏v∈Finset.univ.erase q,(frac v).denominator : ℕ):=
    Finset.prod_pos fun v _=>(frac v).positive
  rw [clearedWeight,←hprod,TrialBest.fraction_value_nat _ h]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hp.ne')]

theorem actual_cleared_table (frac:Recount.Label R N Z→Fraction)
    (costMid:Fin d→ℚ) (costLast:ℚ)
    (hn:∀q,0≤(frac q).numerator) (hv:∀q,(frac q).value=labelCost costMid costLast q) :
    0<commonDen frac ∧
      ∀q,(clearedWeight frac q:ℚ)/commonDen frac=labelCost costMid costLast q := by
  exact ⟨commonDen_pos frac,fun q=>(clearedWeight_exact frac q (hn q)).trans (hv q)⟩

end SharpSparseBases.Algorithm.Binary.WeightScan
