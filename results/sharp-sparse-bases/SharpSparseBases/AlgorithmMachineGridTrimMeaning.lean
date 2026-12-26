module
public import SharpSparseBases.AlgorithmMachineGridTrimMask
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridTrimMask

def decode {α:Type} (order:List α) (bits:List Bool):List α :=
  (order.zip bits).filterMap fun (x,b)=>if b then some x else none

theorem decode_take {α:Type} (order:List α) (p:α→Bool) (n:ℕ):
    decode order (takeMask n (order.map p))=(order.filter p).take n := by
  induction order generalizing n with
  | nil=>simp [decode,takeMask]
  | cons x xs ih=>
    cases h:p x <;> cases n <;>
      simp only [List.map_cons,h,takeMask,decode,List.zip_cons_cons,List.filterMap_cons,
        Bool.false_eq_true,ite_false,ite_true,List.filter_cons,List.take_zero,List.take_succ_cons] at ih ⊢
    all_goals simp [ih]

theorem count_mask {α:Type} (order:List α) (p:α→Bool):
    (order.map p).count true=(order.filter p).length := by
  induction order with
  | nil=>rfl
  | cons x xs ih=>cases h:p x <;> simp [h,ih]

theorem decode_false {α:Type} (order:List α) (bits:List Bool):
    decode order (bits.map fun _=>false)=[] := by
  induction order generalizing bits with
  | nil=>simp [decode]
  | cons x xs ih=>
    cases bits with
    | nil=>rfl
    | cons b bs=>
      simp only [List.map_cons,decode,List.zip_cons_cons,List.filterMap_cons,Bool.false_eq_true,ite_false] at ih ⊢
      exact ih bs

theorem decode_exact {α:Type} [DecidableEq α] (order:List α) (S:Finset α)
    (ho:∀x∈S,x∈order) (hn:order.Nodup) (n:ℕ):
    (decode order (mask n (order.map fun x=>decide (x∈S)))).toFinset=
      (if n≤S.card then trimTo order S n else ∅) := by
  let p:=fun x:α=>decide (x∈S)
  have he:(order.filter p).toFinset=S:=by
    ext x
    simp only [List.mem_toFinset,List.mem_filter,p,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun h=>⟨ho x h,h⟩⟩
  have hcard:(order.filter p).length=S.card:=by
    rw [←he,List.toFinset_card_of_nodup (hn.filter p)]
  have hleft:remaining n (order.map p)=n-S.card:=by rw [remaining_eq,count_mask,hcard]
  change (decode order (mask n (order.map p))).toFinset=_
  unfold mask
  rw [hleft]
  by_cases h:n≤S.card
  · have hh:n-S.card=0:=Nat.sub_eq_zero_of_le h
    rw [hh,ite_eq_left h]
    simp [decode_take,trimTo,p]
  · have hh:n-S.card≠0:=by omega
    rw [ite_eq_right h]
    simp only [hh,decide_false,Bool.false_and]
    rw [decode_false]
    rfl

end SharpSparseBases.Algorithm.Binary.GridTrimMask
