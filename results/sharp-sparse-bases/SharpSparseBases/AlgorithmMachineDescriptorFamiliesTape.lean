module
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesClock
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open ConditionalTM2 (Ticks)
open DescriptorFamilyLayout DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound
open DescriptorRankConsumer (initialRank rankPrice)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
theorem encoded_candidate_one_tape {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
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
    let _clock:=rankPrice (by decide : 0<3) pairRoute D X+ks.length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+3+
      (rankPrice (by decide : 0<5) penaltyRoute D X+ps.length*(PenaltySourceState.cycleClock (P X)+1)+3)+
      (rankPrice (by decide : 0<1) hitRoute D X+hs.length*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3)+1
    let M:=machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
      (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num))
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤tapeClock (contextP X) (familyP X),
      TrCfg (cfg none fin) z ∧ Ticks (TM1.step (tr M)) t (packedTape (contextP X) (cfg (some (.pair (startRank 3 _))) ini)) z:=by
  intro D full V common J hs ps ks ix ts candidate ini fin clock M
  obtain ⟨n,hn,ht⟩:=encoded_candidate X I marks y c i j a d g k pre x hp hlen hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  have hdims:=context_dims R C N B g k X hRX hCX hNX hX
  have hcount:hs.length+ps.length+ks.length≤X:=by
    have h:=(candidate_dims hN g k I marks pre x hlen X hX hR hP hK).1
    simpa [DescriptorActualTerms.terms,hs,ps,ks,Nat.add_assoc] using h
  have hidx:ix≤X:=by unfold ix;omega
  have hfull:full.length≤B:=by simp [full];omega
  have hB:Bounded ini (contextP X):=context_input_bound X k common J I marks y c full V ix hdims hfull hidx
  have hcP:clock≤familyP X:=candidate_clock_bound X g k I marks pre x hlen hN hR hP hK hRX hCX hNX hX
  exact ordinary_run _ _ _ _ _ _ _ n _ _ ht (hn.trans hcP) hB
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
