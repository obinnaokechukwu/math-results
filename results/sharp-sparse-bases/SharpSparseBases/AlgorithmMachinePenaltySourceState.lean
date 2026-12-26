module
public import SharpSparseBases.AlgorithmMachinePenaltyTupleLoop
public import SharpSparseBases.AlgorithmMachineDescriptorCanonicalRanks
import Mathlib.Tactic

/-! Source state for the dynamic penalty family. Between records the
five rank owners and selected numerator are empty, all shared context
words remain physical, and only the cumulative job stream and
descending index change. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PenaltySourceState
open DescriptorCanonicalRanks DescriptorTupleLoad
def baseContext {R C N B:ℕ} (y:Fin R) (c:Fin C) (k:ℕ) (pre:List (ColumnToken B N)) (V:ℕ):Fin 20→List Bool:=
  DescriptorContext.context false (B-pre.length) N C 0 y.val c.val 0 0 0 0
    k (k+2) (B*(N+4)+1) V 0 0
def context {R C N B:ℕ} (y:Fin R) (c:Fin C) (k:ℕ) (pre:List (ColumnToken B N)) (V idx num:ℕ)
    (p:PenaltyTuple R B N):Fin 20→List Bool:=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (baseContext y c k pre V) 4 (List.replicate p.1.val false)) 7 (List.replicate p.2.1.val false)) 8
    (List.replicate p.2.2.1.val false)) 9 (List.replicate p.2.2.2.1.val false)) 10 (List.replicate p.2.2.2.2.val false))
    18 ((bits V num).reverse)) 19 (List.replicate idx false)
theorem context_exact {R C N B:ℕ} (y:Fin R) (c:Fin C) (k:ℕ) (pre:List (ColumnToken B N)) (V idx num:ℕ)
    (p:PenaltyTuple R B N):
    context y c k pre V idx num p=DescriptorContext.context false (B-pre.length) N C p.1.val y.val c.val
      p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.val k (k+2) (B*(N+4)+1) V num idx:=by
  funext q;fin_cases q <;> rfl
def blank {R C N B:ℕ} (y:Fin R) (c:Fin C) (k:ℕ) (pre:List (ColumnToken B N)) (V idx:ℕ):Fin 20→List Bool:=
  Function.update (Function.update (baseContext y c k pre V) 18 []) 19 (List.replicate idx false)
def state {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k:ℕ) (pre:List (ColumnToken B N)) (V idx:ℕ) (wire:List Bool):
    DescriptorEmitJob.Bank→List Bool:=
  FiniteFanout.owners (DescriptorContext.persistent (pre.map fun t=>t.2.val)
    (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire) (blank y c k pre V idx)
theorem rank_slots (q:Fin 20):(∃ i:Fin 5,q=penaltyMap i)↔q=4∨q=7∨q=8∨q=9∨q=10:=by
  constructor
  · rintro ⟨i,e⟩;fin_cases i <;> simp_all [penaltyMap]
  · intro h;rcases h with h|h|h|h|h <;> subst q
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
theorem input_state {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k:ℕ) (pre:List (ColumnToken B N)) (V idx num:ℕ) (p:PenaltyTuple R B N) (wire:List Bool):
    DescriptorTupleEmit.emptyRanks penaltyMap (FiniteFanout.owners (DescriptorContext.persistent (pre.map fun t=>t.2.val)
      (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire) (Function.update (context y c k pre V idx num p) 18 []))=
    state I marks y c k pre V idx wire:=by
  funext q
  cases q with
  | child b=>simp [DescriptorTupleEmit.emptyRanks,state,FiniteFanout.owners]
  | work=>simp [DescriptorTupleEmit.emptyRanks,state,FiniteFanout.owners]
  | source q=>
    by_cases h:q=4∨q=7∨q=8∨q=9∨q=10
    · obtain ⟨i,e⟩:=(rank_slots q).mpr h
      have he:∃ a:Fin 5,(FiniteFanout.Bank.source q:DescriptorEmitJob.Bank)=.source (penaltyMap a):=⟨i,congrArg FiniteFanout.Bank.source e⟩
      rw [DescriptorTupleEmit.emptyRanks,ite_eq_left he]
      rcases h with h|h|h|h|h <;> rw [h] <;> rfl
    · have hno:¬∃ a:Fin 5,(FiniteFanout.Bank.source q:DescriptorEmitJob.Bank)=.source (penaltyMap a):=by
        rintro ⟨a,e⟩;exact h ((rank_slots q).mp ⟨a,FiniteFanout.Bank.source.inj e⟩)
      have h4:q≠4:=fun h' =>h (Or.inl h')
      have h7:q≠7:=fun h' =>h (Or.inr (Or.inl h'))
      have h8:q≠8:=fun h' =>h (Or.inr (Or.inr (Or.inl h')))
      have h9:q≠9:=fun h' =>h (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      have h10:q≠10:=fun h' =>h (Or.inr (Or.inr (Or.inr (Or.inr h'))))
      simp only [DescriptorTupleEmit.emptyRanks,ite_eq_right hno,state,FiniteFanout.owners,context,blank]
      by_cases h18:q=18
      · subst q;simp
      · by_cases h19:q=19
        · subst q;simp
        · simp only [Function.update_of_ne h18,Function.update_of_ne h19,Function.update_of_ne h4,
            Function.update_of_ne h7,Function.update_of_ne h8,Function.update_of_ne h9,Function.update_of_ne h10]

theorem output_state {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k:ℕ) (pre:List (ColumnToken B N)) (V idx num:ℕ) (p:PenaltyTuple R B N) (wire:List Bool):
    Function.update (Function.update (DescriptorTupleEmit.emptyRanks penaltyMap (FiniteFanout.owners (DescriptorContext.persistent (pre.map fun t=>t.2.val)
      (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) wire) (context y c k pre V idx num p))) (.source 19) (List.replicate (idx-1) false))
      (.source 18) []=state I marks y c k pre V (idx-1) wire:=by
  funext q
  cases q with
  | child b=>simp [DescriptorTupleEmit.emptyRanks,state,FiniteFanout.owners]
  | work=>simp [DescriptorTupleEmit.emptyRanks,state,FiniteFanout.owners]
  | source q=>
    by_cases h18:q=18
    · subst q;rfl
    · rw [Function.update_of_ne (fun e=>h18 (FiniteFanout.Bank.source.inj e))]
      by_cases h19:q=19
      · subst q;rfl
      · rw [Function.update_of_ne (fun e=>h19 (FiniteFanout.Bank.source.inj e))]
        by_cases h:q=4∨q=7∨q=8∨q=9∨q=10
        · obtain ⟨i,e⟩:=(rank_slots q).mpr h
          have he:∃ a:Fin 5,(FiniteFanout.Bank.source q:DescriptorEmitJob.Bank)=.source (penaltyMap a):=⟨i,congrArg FiniteFanout.Bank.source e⟩
          rw [DescriptorTupleEmit.emptyRanks,ite_eq_left he]
          rcases h with h|h|h|h|h <;> rw [h] <;> rfl
        · have hno:¬∃ a:Fin 5,(FiniteFanout.Bank.source q:DescriptorEmitJob.Bank)=.source (penaltyMap a):=by
            rintro ⟨a,e⟩;exact h ((rank_slots q).mp ⟨a,FiniteFanout.Bank.source.inj e⟩)
          have h4:q≠4:=fun h' =>h (Or.inl h')
          have h7:q≠7:=fun h' =>h (Or.inr (Or.inl h'))
          have h8:q≠8:=fun h' =>h (Or.inr (Or.inr (Or.inl h')))
          have h9:q≠9:=fun h' =>h (Or.inr (Or.inr (Or.inr (Or.inl h'))))
          have h10:q≠10:=fun h' =>h (Or.inr (Or.inr (Or.inr (Or.inr h'))))
          simp only [DescriptorTupleEmit.emptyRanks,ite_eq_right hno,state,FiniteFanout.owners,context,blank,
            Function.update_of_ne h18,Function.update_of_ne h19,Function.update_of_ne h4,
            Function.update_of_ne h7,Function.update_of_ne h8,Function.update_of_ne h9,Function.update_of_ne h10]
end SharpSparseBases.Algorithm.Binary.PenaltySourceState
