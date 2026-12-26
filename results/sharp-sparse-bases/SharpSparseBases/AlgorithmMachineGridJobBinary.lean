module
public import SharpSparseBases.AlgorithmMachineGridOccurrenceJobCount
public import SharpSparseBases.AlgorithmMachineGridOccurrenceBinary
public import SharpSparseBases.AlgorithmMachineGridScoreBounds
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open GridLocalPlan GridOccurrenceBinary
universe u
variable {d a n m:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
omit [Fintype X] [Fintype Y] in
theorem encoded_source_job_binary (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i))
    (base:SupportAssignment S) (q:Job X Y b a) (h:FullOrSingleton S) (rx:X≃Fin n) (ry:Y≃Fin m)
    (hj:0<arity q) (U w:ℕ) (hU:0<U) (hsize:∀i,sizes i≤U)
    (hslots:∀i,b i≤U) (hn:n≤U) (hm:m≤U) (hw:U^(2*(a+1)*d)<2^w):
    let p:=jobPlan S alphabet base q h
    let L:=arity q*d
    let K:=d+2
    let R:=occRadix p
    let P:=Fintype.card (OccPair q)
    let constants:=occConstants p rx ry
    let rad:=LocalGridLookup.rad d n m sizes
    let data:=LocalDense.table (LocalGridMembership.predicate rx alphabet ry F) (List.ofFn rad)
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState R)
    ∃ t≤U^L*GridOccurrenceLoop.stepBound L P (arity q) K U+
      2*U^(2*(a+1)*d)*(2*w+3)+6,
      ConditionalTM2.Ticks (Turing.TM2.step (machine hj (by omega) (occRoute p) (geometry q) (pairs q))) t
        (cfg (some (.loop (.entry (GridOccurrenceLoop.first P (arity q) K)))) none
          (LocalOdometer.initialState R) (slots q) constants rad data 0 0 w 0 0)
        (cfg none none (LocalOdometer.iterate (LocalOdometer.initialState R) cap) (slots q) constants rad data
          0 0 w (num F S base q) (den S q)) := by
  dsimp only
  let p:=jobPlan S alphabet base q h
  let L:=arity q*d
  let P:=Fintype.card (OccPair q)
  let rad:=LocalGridLookup.rad d n m sizes
  let data:=LocalDense.table (LocalGridMembership.predicate rx alphabet ry F) (List.ofFn rad)
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
  have hs (s:GridSlot b):(S s).card≤U:=by
    have hcard:Fintype.card (Z s.1)=sizes s.1:=by simpa using Fintype.card_congr (alphabet s.1)
    exact (Finset.card_le_univ _).trans (hcard.symm ▸ hsize _)
  have hden:=den_bound S q U hU hs
  have hnum: num F S base q≤U^(2*(a+1)*d):=(num_le_den F S base q).trans hden
  obtain ⟨t,ht,hc⟩:=encoded_source_job F S alphabet base q h rx ry hj U hU hsize hslots hn hm
  have hh:=encoded_binary_of_loop hj (by omega) (occRoute p) (geometry q) (pairs q)
    (LocalOdometer.initialState (occRadix p)) (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap)
    (slots q) (occConstants p rx ry) rad data t (num F S base q) (den S q) w hc (hnum.trans_lt hw) (hden.trans_lt hw)
  refine ⟨_,?_,hh⟩
  have hmul:=Nat.mul_le_mul_right (2*w+3) (Nat.add_le_add hnum hden)
  rw [←Nat.two_mul] at hmul
  omega
end SharpSparseBases.Algorithm.Binary.GridJobs
