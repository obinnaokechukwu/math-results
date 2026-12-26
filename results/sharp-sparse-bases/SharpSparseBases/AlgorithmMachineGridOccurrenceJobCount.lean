module
public import SharpSparseBases.AlgorithmMachineGridOccurrenceSourcePlan
public import SharpSparseBases.AlgorithmMachineGridOccurrenceLoop
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open scoped BigOperators
open GridLocalPlan GridOccurrenceLoop
universe u
variable {d a n m:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
variable (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i))
  (base:SupportAssignment S) (q:Job X Y b a) (h:FullOrSingleton S)
  (rx:X≃Fin n) (ry:Y≃Fin m)

abbrev jobPlan:=sourceOccPlan S alphabet base q h
def jobGood (hj:0<arity q) (x:∀j,Fin (occRadix (jobPlan S alphabet base q h) j)):Bool:=
  GridOccurrenceStep.goodBit hj (occRoute (jobPlan S alphabet base q h)) (geometry q) (fun i=>(x i).val)
    (occConstants (jobPlan S alphabet base q h) rx ry) (LocalGridMembership.predicate rx alphabet ry F)
noncomputable def jobOK (x:∀j,Fin (occRadix (jobPlan S alphabet base q h) j)):Bool:=
  GridPairLoop.all (pairs q) (slots q) (fun i=>(x i).val)

omit [Fintype X] [Fintype Y] in
theorem jobGood_true (hj:0<arity q) (x:∀j,Fin (occRadix (jobPlan S alphabet base q h) j)):
    jobGood F S alphabet base q h rx ry hj x=true ↔
      occGood F S q (occEquiv (jobPlan S alphabet base q h) x):=by
  classical
  unfold jobGood GridOccurrenceStep.goodBit
  rw [LocalConjunction.andFrom_true]
  simp only [zero_le,forall_const]
  change geometry q=true ∧ (∀j,LocalGridMembership.predicate rx alphabet ry F
    (List.ofFn (LocalRoutedAtom.routed (occRoute (jobPlan S alphabet base q h))
      (occSourceValues (jobPlan S alphabet base q h) rx ry x) j))=true) ↔ _
  have he (j:Fin (arity q)):
      LocalGridMembership.predicate rx alphabet ry F
        (List.ofFn (LocalRoutedAtom.routed (occRoute (jobPlan S alphabet base q h))
          (occSourceValues (jobPlan S alphabet base q h) rx ry x) j))=true ↔
      (((cells q j).1,fun i=>(occDecode (jobPlan S alphabet base q h) x (j,i)).val,(cells q j).2.2)∈F):=by
    rw [occ_routed_key]
    let c:GridCell X Y Z:=((cells q j).1,fun i=>(occDecode (jobPlan S alphabet base q h) x (j,i)).val,(cells q j).2.2)
    change LocalGridMembership.predicate rx alphabet ry F (LocalGridMembership.key rx alphabet ry c)=true ↔ c∈F
    rw [LocalGridMembership.predicate_exact]
    simp
  simp only [he,occGood,occEquiv_eval]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem jobOK_true (x:∀j,Fin (occRadix (jobPlan S alphabet base q h) j)):
    jobOK S alphabet base q h x=true ↔ Consistent (occurrence q) (fun p=>↥(S p.val)) (occEquiv (jobPlan S alphabet base q h) x):=by
  rw [←ord_pair_consistent q (encodeSupport S alphabet base h)]
  unfold jobOK
  have he:(fun i=>(x i).val)=ordinalValues q (encodeSupport S alphabet base h) (occEquiv (jobPlan S alphabet base q h) x):=by
    funext i;exact (occurrence_ordinal S alphabet base h x i).symm
  rw [he]

omit [Fintype X] [Fintype Y] in
theorem job_count (hj:0<arity q):
    (∑ x:(∀j,Fin (occRadix (jobPlan S alphabet base q h) j)),bitNat (jobGood F S alphabet base q h rx ry hj x&&jobOK S alphabet base q h x))=
      num F S base q ∧
    (∑ x:(∀j,Fin (occRadix (jobPlan S alphabet base q h) j)),bitNat (jobOK S alphabet base q h x))=den S q :=by
  classical
  rw [←goodConsistentCount_eq F S base q,←consistentCount_eq S q]
  constructor
  · unfold goodConsistentCount
    rw [Finset.card_filter]
    apply Fintype.sum_equiv (occEquiv (jobPlan S alphabet base q h))
    intro x
    unfold bitNat GridOccurrenceStep.bitNat
    simp only [Bool.and_eq_true,jobGood_true,jobOK_true]
    by_cases hh:Consistent (occurrence q) (fun p=>↥(S p.val)) (occEquiv (jobPlan S alphabet base q h) x)
    · simp only [hh,and_true,true_and]
    · simp only [hh,and_false,false_and,ite_false]
  · unfold consistentCount
    rw [Finset.card_filter]
    apply Fintype.sum_equiv (occEquiv (jobPlan S alphabet base q h))
    intro x
    unfold bitNat GridOccurrenceStep.bitNat
    simp only [jobOK_true]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem job_radix_pos (i:Fin (arity q*d)):0<occRadix (jobPlan S alphabet base q h) i:=by
  change 0<rankRadix (sizes (finProdFinEquiv.symm i).2) (fixedFor S base (occurrence q (finProdFinEquiv.symm i)).val)
  change 0<rankRadix (sizes (occurrence q (finProdFinEquiv.symm i)).val.1) (fixedFor S base (occurrence q (finProdFinEquiv.symm i)).val)
  rw [support_radix_card S alphabet base h]
  exact Finset.card_pos.mpr ⟨_,(base _).property⟩

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem job_radix_bound (U:ℕ) (hU:0<U) (hsize:∀i,sizes i≤U) (i:Fin (arity q*d)):
    occRadix (jobPlan S alphabet base q h) i≤U:=by
  change rankRadix (sizes (finProdFinEquiv.symm i).2) ((jobPlan S alphabet base q h).fixed (finProdFinEquiv.symm i))≤U
  unfold rankRadix
  split
  · omega
  · exact hsize _

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem job_const_bound (U:ℕ) (hsize:∀i,sizes i≤U) (hn:n≤U) (hm:m≤U)
    (i:Fin (constCount (arity q*d) (arity q))):
    occConstants (jobPlan S alphabet base q h) rx ry i≤U:=by
  refine Fin.addCases (m:=arity q*d) (n:=arity q*2) ?_ ?_ i
  · intro i
    unfold occConstants
    rw [Fin.addCases_left]
    dsimp only
    split
    · omega
    · exact (Fin.isLt _).le.trans (hsize _)
  · intro i
    unfold occConstants
    rw [Fin.addCases_right]
    dsimp only
    split
    · exact (Fin.isLt _).le.trans hn
    · exact (Fin.isLt _).le.trans hm

omit [Fintype X] [Fintype Y] in
theorem encoded_source_job (hj:0<arity q) (U:ℕ) (hU:0<U) (hsize:∀i,sizes i≤U)
    (hslots:∀i,b i≤U) (hn:n≤U) (hm:m≤U):
    let p:=jobPlan S alphabet base q h
    let L:=arity q*d
    let K:=d+2
    let R:=occRadix p
    let P:=Fintype.card (OccPair q)
    let constants:=occConstants p rx ry
    let rad:=LocalGridLookup.rad d n m sizes
    let data:=LocalDense.table (LocalGridMembership.predicate rx alphabet ry F) (List.ofFn rad)
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState R)
    ∃ t≤U^L*stepBound L P (arity q) K U+1,
      ConditionalTM2.Ticks (Turing.TM2.step (machine hj (by omega) (occRoute p) (geometry q) (pairs q))) t
        (cfg (some (.entry (first P (arity q) K))) none (LocalOdometer.initialState R) (slots q) constants rad data 0 0)
        (cfg none none (LocalOdometer.iterate (LocalOdometer.initialState R) cap) (slots q) constants rad data
          (num F S base q) (den S q)) := by
  dsimp only
  let p:=jobPlan S alphabet base q h
  let L:=arity q*d
  let P:=Fintype.card (OccPair q)
  let rad:=LocalGridLookup.rad d n m sizes
  let Fp:=LocalGridMembership.predicate rx alphabet ry F
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
  have hv (x:∀j,Fin (occRadix p j)) (j:Fin (arity q)):
      LocalDense.Valid (List.ofFn rad)
        (List.ofFn (LocalRoutedAtom.routed (occRoute p) (GridOccurrenceStep.vals (fun i=>(x i).val) (occConstants p rx ry)) j)):=by
    rw [LocalGridLookup.rad_list]
    change LocalDense.Valid (LocalGridMembership.dims d n m sizes)
      (List.ofFn (LocalRoutedAtom.routed (occRoute p) (occSourceValues p rx ry x) j))
    rw [occ_routed_key]
    exact LocalGridMembership.key_valid rx alphabet ry _
  have hs (i:Fin L):slots q i≤U:=by unfold slots;exact (Fin.isLt _).le.trans (hslots _)
  obtain ⟨t,ht,hticks⟩:=encoded_occurrence_count hj (by omega) (occRoute p) (geometry q)
    (pairs q) (occRadix p) (job_radix_pos S alphabet base q h) U (job_radix_bound S alphabet base q h U hU hsize)
    (slots q) (occConstants p rx ry) rad Fp hs (job_const_bound S alphabet base q h rx ry U hsize hn hm)
    (rad_bound U hn hm hsize) hv
  obtain ⟨hnum,hden⟩:=job_count F S alphabet base q h rx ry hj
  change ConditionalTM2.Ticks _ t _ (cfg none none (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap)
    (slots q) (occConstants p rx ry) rad (LocalDense.table Fp (List.ofFn rad))
    (∑ x:(∀j,Fin (occRadix p j)),bitNat (jobGood F S alphabet base q h rx ry hj x&&jobOK S alphabet base q h x))
    (∑ x:(∀j,Fin (occRadix p j)),bitNat (jobOK S alphabet base q h x))) at hticks
  rw [hnum,hden] at hticks
  have hc:cap≤U^L:=by
    have he:cap=Fintype.card (∀j,Fin (occRadix p j)):=by
      simpa [cap] using Fintype.card_congr (LocalAtomLoop.digitEquiv (occRadix p) (job_radix_pos S alphabet base q h))
    rw [he,Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∏ _i:Fin L,U:=Finset.prod_le_prod fun i _=>job_radix_bound S alphabet base q h U hU hsize i
      _ = _:=by simp
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _),hticks⟩

end SharpSparseBases.Algorithm.Binary.GridJobs
