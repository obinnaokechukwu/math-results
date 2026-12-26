module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixRearm
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep
open DescriptorAllCandidates DescriptorCandidateCycle CountedStackCompiler
open DescriptorRankConsumer (initialRank)
theorem remaining_word {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (full:List (ColumnToken B N)) (V idx:ℕ) (wire:List Bool)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool) (q:DescriptorRankStream.Bank 5→List Bool):
    DescriptorFamilies.state I marks y c k common J full V idx wire h p q remainingBank=List.replicate (B-full.length) false:=rfl
theorem remaining_keep:DescriptorCandidateRearm.keep remainingBank=true:=rfl
theorem frame_remaining {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ) (pre:List (ColumnToken B N)) (hlen:pre.length<B) (col:Fin N)
    (old:GBank→List Bool) (hf:frame I marks y c g k pre hlen old):
    old remainingBank=List.replicate (B-(pre.length+1)) false:=by
  rw [hf col remainingBank remaining_keep,remaining_word]
  simp
theorem base_other {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (oldFull full:List (ColumnToken B N)) (V:ℕ) (b:PenaltyTupleCore.Bank)
    (hp:DescriptorFamilyLayout.Bank.base b≠DescriptorCandidateRearm.prefixBank)
    (hi:DescriptorFamilyLayout.Bank.base b≠DescriptorCandidateRearm.indexBank)
    (hw:DescriptorFamilyLayout.Bank.base b≠DescriptorCandidateRearm.jobBank)
    (hl:DescriptorFamilyLayout.Bank.base b≠remainingBank):
    DescriptorFamilies.baseState I marks y c k common J oldFull V 0 [false] b=
      DescriptorFamilies.baseState I marks y c k common J full V 0 [false] b:=by
  cases b with
  | base b=>cases b with
    | none=>rfl
    | some b=>cases b with
      | work=>rfl
      | child b=>cases b with
        | writer b=>cases b with
          | none=>rfl
          | some _=>rfl
        | core b=>cases b with
          | raw b=>cases b <;> first | rfl | exact (hp rfl).elim
          | desc b=>cases b <;> rfl
          | _=>rfl
      | source b=>
        have hb:b≠1:=fun e=>hl (by subst b;rfl)
        by_cases h19:b=19
        · subst b;rfl
        by_cases h18:b=18
        · subst b;rfl
        simp only [DescriptorFamilies.baseState,PenaltyTupleLoop.cfg,PenaltyTupleCore.owners,DescriptorTupleLoad.owners,
          PenaltySourceState.state,FiniteFanout.owners,PenaltySourceState.blank,Function.update_of_ne h19,Function.update_of_ne h18,
          PenaltySourceState.baseContext,DescriptorContext.context]
        -- only coordinate 1 depends on the prefix length
        fin_cases b <;> first | rfl | exact (hb rfl).elim
  | _=>rfl
theorem next_frame {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ) (pre:List (ColumnToken B N)) (hlen:pre.length<B) (col:Fin N)
    (hnext:(pre++[xAt pre hlen col]).length<B)
    (old:GBank→List Bool) (hf:frame I marks y c g k pre hlen old):
    frame I marks y c g k (pre++[xAt pre hlen col]) hnext
      (Function.update old remainingBank (List.replicate (B-((pre++[xAt pre hlen col]).length+1)) false)):=by
  intro col' b hb
  by_cases he:b=remainingBank
  · subst b;rw [Function.update_self,remaining_word];simp
  · rw [Function.update_of_ne he,hf col b hb]
    cases b with
    | dim _ | pairCap | pairQuery=>rfl
    | base b=>
      have hp:DescriptorFamilyLayout.Bank.base b≠DescriptorCandidateRearm.prefixBank:=by intro e;rw [e] at hb;contradiction
      have hi:DescriptorFamilyLayout.Bank.base b≠DescriptorCandidateRearm.indexBank:=by intro e;rw [e] at hb;contradiction
      have hw:DescriptorFamilyLayout.Bank.base b≠DescriptorCandidateRearm.jobBank:=by intro e;rw [e] at hb;contradiction
      exact base_other I marks y c k _ _ _ _ _ b hp hi hw he
    | _=>contradiction
theorem next_bound (B p U:ℕ) (hB:B≤U) (old:GBank→List Bool) (ho:Bounded old U):
    Bounded (Function.update old remainingBank (List.replicate (B-p) false)) U:=by
  intro b;by_cases h:b=remainingBank
  · subst b;simp only [Function.update_self,List.length_replicate];omega
  · rw [Function.update_of_ne h];exact ho b
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep
