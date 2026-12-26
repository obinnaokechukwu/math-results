module
public import SharpSparseBases.AlgorithmMachineDescriptorRankFamilies
import Mathlib.Tactic

/-! Physical bank aliases for the three actual descriptor families.
The paired and nonpaired shape words occupy distinct owners. Hit and
paired static numerator banks alias the persistent common/J magnitude
owners of the dynamic penalty machine. A separate penalty scratch
numerator is still used and drained. The prefix, tables, index and
cumulative packet stream occupy precisely one common owner each. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilyLayout
open Turing StackLinker
open DescriptorRankConsumer (RB)
inductive Bank
 | base (b:PenaltyTupleCore.Bank)
 | pairCap | pairQuery
 | dim (i:Fin 4)
 | hitRank (b:UnaryTupleLoop.Bank 1)
 | hitWork
 | pairRank (b:UnaryTupleLoop.Bank 3)
 | pairWork
 | penaltyRank (b:UnaryTupleLoop.Bank 5)
 | penaltyWork
 deriving DecidableEq
abbrev Alphabet (_:Bank):=Bool
def hitChild (b:DescriptorTupleLoad.Bank):Bank:=
  if b=some (.source 18) then .base (.mag .common) else .base (.base b)
def pairChild (b:DescriptorTupleLoad.Bank):Bank:=
  if b=some (.source 18) then .base (.mag .jmag) else
  if b=some (.source 14) then .pairCap else
  if b=some (.source 16) then .pairQuery else .base (.base b)
theorem hitChild_inj:Function.Injective hitChild:=by
  intro a b h
  by_cases ha:a=some (.source 18) <;> by_cases hb:b=some (.source 18)
  · exact ha.trans hb.symm
  · simp [hitChild,ha,hb] at h
  · simp [hitChild,ha,hb] at h
  · simpa [hitChild,ha,hb] using h
def pairBack:Bank→DescriptorTupleLoad.Bank
 | .base (.mag .jmag)=>some (.source 18)
 | .pairCap=>some (.source 14)
 | .pairQuery=>some (.source 16)
 | .base (.base b)=>b
 | _=>none
theorem pairChild_inj:Function.Injective pairChild:=by
  apply Function.LeftInverse.injective (g:=pairBack)
  intro a
  unfold pairChild
  split
  · rename_i h; exact h.symm
  · split
    · rename_i h; exact h.symm
    · split
      · rename_i h; exact h.symm
      · rfl
def hitSlot:DescriptorRankConsumer.Bank 1 (none:DescriptorTupleLoad.Bank)→Bank
 | .inl (.source i)=>.dim i
 | .inl .work=>.hitWork
 | .inl (.child b)=>.hitRank b
 | .inr b=>hitChild b.val
def pairSlot:DescriptorRankConsumer.Bank 3 (none:DescriptorTupleLoad.Bank)→Bank
 | .inl (.source i)=>.dim i
 | .inl .work=>.pairWork
 | .inl (.child b)=>.pairRank b
 | .inr b=>pairChild b.val
def penaltySlot:DescriptorRankConsumer.Bank 5 PenaltyTupleLoop.streamBank→Bank
 | .inl (.source i)=>.dim i
 | .inl .work=>.penaltyWork
 | .inl (.child b)=>.penaltyRank b
 | .inr b=>.base b.val
theorem hitSlot_inj:Function.Injective hitSlot:=by
  intro a b h
  cases a with
  | inl a=>cases b with
    | inl b=>cases a <;> cases b <;> simp_all [hitSlot]
    | inr b=>cases a <;> simp only [hitSlot] at h <;> unfold hitChild at h <;> split at h <;> cases h
  | inr a=>cases b with
    | inl b=>cases b <;> simp only [hitSlot] at h <;> unfold hitChild at h <;> split at h <;> cases h
    | inr b=>exact congrArg Sum.inr (Subtype.ext (hitChild_inj h))
theorem pairSlot_inj:Function.Injective pairSlot:=by
  intro a b h
  cases a with
  | inl a=>cases b with
    | inl b=>cases a <;> cases b <;> simp_all [pairSlot]
    | inr b=>cases a <;> simp only [pairSlot] at h <;> unfold pairChild at h <;> split at h <;> (try split at h) <;> (try split at h) <;> cases h
  | inr a=>cases b with
    | inl b=>cases b <;> simp only [pairSlot] at h <;> unfold pairChild at h <;> split at h <;> (try split at h) <;> (try split at h) <;> cases h
    | inr b=>exact congrArg Sum.inr (Subtype.ext (pairChild_inj h))
theorem penaltySlot_inj:Function.Injective penaltySlot:=by
  intro a b h
  cases a with
  | inl a=>cases b with
    | inl b=>cases a <;> cases b <;> simp_all [penaltySlot]
    | inr b=>cases a <;> simp_all [penaltySlot]
  | inr a=>cases b with
    | inl b=>cases b <;> simp_all [penaltySlot]
    | inr b=>exact congrArg Sum.inr (Subtype.ext (Bank.base.inj h))
def hitLayout:Layout (@DescriptorRankConsumer.Alphabet 1 DescriptorTupleLoad.Bank none) Alphabet:=
  ⟨⟨hitSlot,hitSlot_inj⟩,fun _=>Equiv.refl Bool⟩
def pairLayout:Layout (@DescriptorRankConsumer.Alphabet 3 DescriptorTupleLoad.Bank none) Alphabet:=
  ⟨⟨pairSlot,pairSlot_inj⟩,fun _=>Equiv.refl Bool⟩
def penaltyLayout:Layout (@DescriptorRankConsumer.Alphabet 5 PenaltyTupleLoop.Bank PenaltyTupleLoop.streamBank) Alphabet:=
  ⟨⟨penaltySlot,penaltySlot_inj⟩,fun _=>Equiv.refl Bool⟩
end SharpSparseBases.Algorithm.Binary.DescriptorFamilyLayout
