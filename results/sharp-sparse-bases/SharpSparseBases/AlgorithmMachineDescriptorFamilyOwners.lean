module
public import SharpSparseBases.AlgorithmMachineDescriptorFamilies
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open Turing StackLinker CountedStackCompiler
open DescriptorFamilyLayout
open DescriptorRankConsumer (initialRank finalRank outBank)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
def owners (base:PenaltyTupleCore.Bank→List Bool) (cap query:List Bool) (D:Fin 4→ℕ)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (k:DescriptorRankStream.Bank 5→List Bool):Bank→List Bool
 | .base b=>base b
 | .pairCap=>cap
 | .pairQuery=>query
 | .dim i=>DescriptorRadixInit.words D i
 | .hitRank b=>h (.child b)
 | .hitWork=>h .work
 | .pairRank b=>p (.child b)
 | .pairWork=>p .work
 | .penaltyRank b=>k (.child b)
 | .penaltyWork=>k .work
def rankDone {K:ℕ} (route:Fin K→Fin 4) (D:Fin 4→ℕ):DescriptorRankStream.Bank K→List Bool:=
 Function.update (finalRank route D).stk outBank []
theorem initial_dim {K:ℕ} (D:Fin 4→ℕ) (i:Fin 4):
    (initialRank (K:=K) D).stk (.source i)=DescriptorRadixInit.words D i:=rfl
theorem final_dim {K:ℕ} (route:Fin K→Fin 4) (D:Fin 4→ℕ) (i:Fin 4):
    rankDone route D (.source i)=DescriptorRadixInit.words D i:=by simp [rankDone,outBank,finalRank,DescriptorRankStream.cfg,FiniteFanout.owners]

/-- The child view of the actual host does not re-encode any bank. -/
theorem pair_view (base:PenaltyTupleCore.Bank→List Bool) (cap query:List Bool) (D:Fin 4→ℕ)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (k:DescriptorRankStream.Bank 5→List Bool)
    (hp:∀ i,p (.source i)=DescriptorRadixInit.words D i)
    (cs:DescriptorTupleLoad.Bank→List Bool)
    (hc:∀ b,b≠none→ owners base cap query D h p k (pairChild b)=cs b):
    project pairLayout (owners base cap query D h p k)=DescriptorRankConsumer.owners none p cs:=by
  funext b
  change (owners base cap query D h p k (pairSlot b)).map id=_
  rw [List.map_id]
  cases b with
  | inl b=>cases b <;> first | rfl | exact (hp _).symm
  | inr b=>exact hc b.val b.property
theorem hit_view (base:PenaltyTupleCore.Bank→List Bool) (cap query:List Bool) (D:Fin 4→ℕ)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (k:DescriptorRankStream.Bank 5→List Bool)
    (hp:∀ i,h (.source i)=DescriptorRadixInit.words D i)
    (cs:DescriptorTupleLoad.Bank→List Bool)
    (hc:∀ b,b≠none→ owners base cap query D h p k (hitChild b)=cs b):
    project hitLayout (owners base cap query D h p k)=DescriptorRankConsumer.owners none h cs:=by
  funext b
  change (owners base cap query D h p k (hitSlot b)).map id=_
  rw [List.map_id]
  cases b with
  | inl b=>cases b <;> first | rfl | exact (hp _).symm
  | inr b=>exact hc b.val b.property
theorem penalty_view (base:PenaltyTupleCore.Bank→List Bool) (cap query:List Bool) (D:Fin 4→ℕ)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (k:DescriptorRankStream.Bank 5→List Bool)
    (hp:∀ i,k (.source i)=DescriptorRadixInit.words D i):
    project penaltyLayout (owners base cap query D h p k)=DescriptorRankConsumer.owners PenaltyTupleLoop.streamBank k base:=by
  funext b
  change (owners base cap query D h p k (penaltySlot b)).map id=_
  rw [List.map_id]
  cases b with
  | inl b=>cases b <;> first | rfl | exact (hp _).symm
  | inr b=>rfl
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
