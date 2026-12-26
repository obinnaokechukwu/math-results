module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep
open DescriptorAllCandidates DescriptorCandidateCycle CountedStackCompiler
def remainingBank:GBank:=.base (.base (some (.source 1)))
theorem parked_ready (free:Bool) (V:ℕ) (ds:List ℕ) (pre:List ℕ):
    parked (PrefixSelect.output free V ds pre).stk=ready V ds:=by
  funext b
  by_cases hp:b=.pre ∨ b=stream
  · simp [parked,ready,hp]
  · simp only [parked,ready,hp,ite_false]
    have hn:b≠.pre:=fun h=>hp (Or.inl h)
    have hs:b≠stream:=fun h=>hp (Or.inr h)
    cases b with
    | pre=>exact (hn rfl).elim
    | temp=>rfl
    | argmax b=>
      have h:b≠RawArgmax.streamBank:=fun h=>by subst b;exact hs rfl
      cases free <;> cases b with
      | raw b=>cases b with
        | inl b=>rfl
        | inr b=>cases b <;> rename_i b <;> cases b <;> first | rfl | exact (h rfl).elim
      | cmp b=>cases b <;> rfl
      | token b=>cases b <;> rfl
      | _=>rfl
theorem transfer_state (free:Bool) (V:ℕ) (ds:List ℕ) (g:GBank→List Bool) (oldPre newPre idx out:List Bool) (ranks:List ℕ)
    (h:newPre=PrefixRankAppend.wire ranks):
    transfer (DescriptorAllCandidates.state none g oldPre idx 0 out).stk (PrefixSelect.output free V ds ranks).stk=
      (DescriptorAllCandidates.state none g newPre idx 0 []).stk:=by
  funext b;cases b with
  | core b=>cases b <;> simp [transfer,prefixTemplate,stream,DescriptorAllCandidates.state,DescriptorCandidateCycle.owners,DescriptorCandidateRearm.owners,h,PrefixSelect.output,PrefixCommit.output,PrefixCommit.owners]
  | out=>cases free <;> rfl
  | _=>rfl
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep
