module
public import SharpSparseBases.AlgorithmMachineDescriptorCandidateBounds
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open DescriptorFamilyLayout DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound
open DescriptorRankConsumer (initialRank rankPrice)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
theorem rank_bounds (R C N B X:ℕ) (hR:0<R) (hC:0<C) (hN:0<N) (hB:0<B)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hBX:B≤X):
    (∀ q,0<hitRad R q) ∧ (∀ q,0<pairedRad R C q) ∧ (∀ q,0<penaltyRad R B N q) ∧
    (∀ q,hitRad R q≤X) ∧ (∀ q,pairedRad R C q≤X) ∧ (∀ q,penaltyRad R B N q≤X):=by
  constructor
  · intro q;fin_cases q;exact hR
  constructor
  · intro q;fin_cases q <;> assumption
  constructor
  · intro q;fin_cases q <;> assumption
  constructor
  · intro q;fin_cases q;exact hRX
  constructor
  · intro q;fin_cases q <;> assumption
  · intro q;fin_cases q <;> assumption
theorem output_wire {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx:ℕ) (wire:List Bool)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool) (q:DescriptorRankStream.Bank 5→List Bool):
    state I marks y c k common J pre V idx wire h p q (.base wireBank)=wire:=rfl

/-- All three actual source family clocks are discharged from the exact
candidate width and source term validity. The output physical packet
bank is the source candidate's literal job list, in the verified
permuted term order. -/
theorem encoded_candidate {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (pre:List (ColumnToken B N)) (x:ColumnToken B N)
    (hp:∀ j (hj:j<(pre++[x]).length),(pre++[x])[j].1.val=j) (hlen:pre.length<B)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let D:=DescriptorRadixInit.dim R C N B
    let full:=pre++[x]
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let common:=DescriptorActualTerms.common B g k I marks
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let ks:=pairs R C hK
    let ix:=hs.length+ps.length+ks.length-1
    let ts:=DescriptorActualTerms.terms g k I marks hR hP hK
    let candidate:=RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop full.length) ts PrefixSelect.rankToken x
    let ini:=state I marks y c k common J full V ix [false] (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
    let fin:=state I marks y c k common J full V 0 (candidate.jobs.flatMap RawScoreLoop.Job.wire++[false]) (rankDone hitRoute D) (rankDone pairRoute D) (rankDone penaltyRoute D)
    let clock:=rankPrice (by decide : 0<3) pairRoute D X+ks.length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+3+
      (rankPrice (by decide : 0<5) penaltyRoute D X+ps.length*(PenaltySourceState.cycleClock (P X)+1)+3)+
      (rankPrice (by decide : 0<1) hitRoute D X+hs.length*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3)+1
    ∃ n≤clock,Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
      (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) n (cfg (some (.pair (startRank 3 _))) ini) (cfg none fin):=by
  intro D full V common J hs ps ks ix ts candidate ini fin clock
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  have hD:=context_dims R C N B g k X hRX hCX hNX hX
  obtain ⟨hcount,hJobs⟩:=candidate_dims hN g k I marks pre x hlen X hX hR hP hK
  have hf:full.length≤B:=by simp [full];omega
  obtain ⟨hPair,hPenalty,hHit⟩:=bounds_from_jobs X I marks y c i j a d g k full V hR hP hK _ hD hf hcount hJobs
  obtain ⟨_,_,_,hRU,hKU,hPU⟩:=rank_bounds R C N B X (Nat.zero_lt_of_lt y.isLt) (Nat.zero_lt_of_lt c.isLt) hN (Nat.zero_lt_of_lt i.isLt)
    hRX hCX hNX hD.2.2.2.1
  obtain ⟨n,hn,ht⟩:=encoded_families (P X) X I marks y c i j a d k common J full hp hf V hy hc hi hj ha hd hR hP hK hRU hPU hKU hPair hPenalty hHit
  have he:=DescriptorActualTerms.generated_jobs g k I marks hR hP hK full V
  dsimp only at he
  change DescriptorHitLoop.emit I k (common:ℚ) full V hs (hs.length-1)
    (PenaltySourceState.emit I marks k common J full V ps (hs.length+ps.length-1)
      (DescriptorPairedLoop.emit I marks k (-(J:ℚ)) full V ks ix [false]))=candidate.jobs.flatMap RawScoreLoop.Job.wire++[false] at he
  change Ticks _ n _ (cfg none (state I marks y c k common J full V 0 _ (rankDone hitRoute D) (rankDone pairRoute D) (rankDone penaltyRoute D))) at ht
  rw [he] at ht
  exact ⟨n,hn,ht⟩
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
