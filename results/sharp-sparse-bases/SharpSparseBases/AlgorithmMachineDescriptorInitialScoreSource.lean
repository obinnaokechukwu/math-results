module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialScoreLink
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialScoreLink
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open DescriptorCanonicalRanks DescriptorDataBound
open DescriptorRankConsumer (initialRank rankPrice)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
open DescriptorInitialTerms
def magnitudeBank:Bank:=scoreSlot (.mag .out)

theorem encoded_initial_k {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let D:=DescriptorRadixInit.dim R C N B
    let V:=RawScoreLoop.initialWidth R C N B g k
    let ks:=pairs R C hK
    let ts:=kterms (B:=B) k I marks hK
    let jobs:=RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V ([]:List (ColumnToken B N)) (columnSupports B N) ts
    let ds:=List.replicate ts.length 1
    let ini:=DescriptorFamilies.state I marks y c k 0 (-1) ([]:List (ColumnToken B N)) V (ks.length-1) [false] (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
    let out:=jobs.flatMap RawScoreLoop.Job.wire++[false]
    let fin:=DescriptorFamilies.state I marks y c k 0 (-1) ([]:List (ColumnToken B N)) V 0 out (initialRank (K:=1) D).stk (DescriptorFamilies.rankDone pairRoute D) (initialRank (K:=5) D).stk
    let pos:=(scoreParts (clearedTerms ts) [] (columnSupports B N)).1
    let neg:=(scoreParts (clearedTerms ts) [] (columnSupports B N)).2
    let res:=cfg none (some (decide (neg≤pos))) (Function.update fin wire []) (ScoreMagnitude.output V pos neg ds).stk (OnesWire.output V ts.length).stk
    ∃ n≤rankPrice (by decide : 0<3) pairRoute D X+ks.length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+4+
        (2*V+2+ts.length*(2*(OnesWire.oneRecord V).length+4)+2)+(RawScoreLoop.price ds jobs+5*V+8),
      Ticks (TM2.step (machine kMachine)) n (cfg (some (.gen (.pair (DescriptorFamilies.startRank 3 _)))) none ini (scoreStart V) (OnesWire.input V ts.length).stk) res ∧
      res.var=some (decide (0≤WeightedIntegerScore.Knum B k I marks)) ∧
      res.stk magnitudeBank=(bits V (WeightedIntegerScore.Knum B k I marks).natAbs).reverse:=by
  intro D V ks ts jobs ds ini out fin pos neg res
  obtain ⟨ng,hng,hg⟩:=encoded_k X I marks y c i j a d g k hy hc hi hj ha hd hK hRX hCX hNX hX
    (initialRank (K:=1) D).stk (initialRank (K:=5) D).stk
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  obtain ⟨ns,hns,hs,hsgn,hmag⟩:=initial_perm_magnitude hN g k I marks true ts (k_perm k I marks hK)
  have hV:0<V:=by unfold V RawScoreLoop.initialWidth clearedWidth;omega
  have hw:fin wire=jobs.flatMap RawScoreLoop.Job.wire++[false]:=rfl
  have ht:=encoded_from_gen kMachine (.pair (DescriptorFamilies.startRank 3 _)) ini fin V ts.length ng ns pos neg jobs hV hg hw hs
  refine ⟨_,?_,ht,?_,?_⟩
  · change ng≤rankPrice (by decide : 0<3) pairRoute D X+ks.length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+4 at hng
    change ns≤RawScoreLoop.price ds jobs+5*V+7 at hns
    omega
  · exact hsgn
  · exact hmag
theorem encoded_initial_j {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let D:=DescriptorRadixInit.dim R C N B
    let V:=RawScoreLoop.initialWidth R C N B g k
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let ts:=jterms g k I marks hR hP
    let jobs:=RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V ([]:List (ColumnToken B N)) (columnSupports B N) ts
    let ds:=List.replicate ts.length 1
    let common:=g*k
    let ini:=DescriptorFamilies.state I marks y c k common 0 ([]:List (ColumnToken B N)) V (hs.length+ps.length-1) [false] (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
    let out:=jobs.flatMap RawScoreLoop.Job.wire++[false]
    let fin:=DescriptorFamilies.state I marks y c k common 0 ([]:List (ColumnToken B N)) V 0 out (DescriptorFamilies.rankDone hitRoute D) (initialRank (K:=3) D).stk (DescriptorFamilies.rankDone penaltyRoute D)
    let pos:=(scoreParts (clearedTerms ts) [] (columnSupports B N)).1
    let neg:=(scoreParts (clearedTerms ts) [] (columnSupports B N)).2
    let res:=cfg none (some (decide (neg≤pos))) (Function.update fin wire []) (ScoreMagnitude.output V pos neg ds).stk (OnesWire.output V ts.length).stk
    ∃ n≤rankPrice (by decide : 0<5) penaltyRoute D X+ps.length*(PenaltySourceState.cycleClock (P X)+1)+3+
       (rankPrice (by decide : 0<1) hitRoute D X+hs.length*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3)+1+
       (2*V+2+ts.length*(2*(OnesWire.oneRecord V).length+4)+2)+(RawScoreLoop.price ds jobs+5*V+8),
      Ticks (TM2.step (machine (DescriptorFamilies.machine (decide (0<common)) true false true true))) n
        (cfg (some (.gen (.penalty (DescriptorFamilies.startRank 5 _)))) none ini (scoreStart V) (OnesWire.input V ts.length).stk) res ∧
      res.var=some (decide (0≤WeightedIntegerScore.Jnum B g k I marks)) ∧
      res.stk magnitudeBank=(bits V (WeightedIntegerScore.Jnum B g k I marks).natAbs).reverse:=by
  intro D V hs ps ts jobs ds common ini out fin pos neg res
  obtain ⟨ng,hng,hg⟩:=j_source X I marks y c i j a d g k hi hj ha hd hR hP hRX hCX hNX hX
    (initialRank (K:=3) D).stk
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  obtain ⟨ns,hns,hscore,hsgn,hmag⟩:=initial_perm_magnitude hN g k I marks false ts (j_perm g k I marks hR hP)
  have hV:0<V:=by unfold V RawScoreLoop.initialWidth clearedWidth;omega
  have hw:fin wire=jobs.flatMap RawScoreLoop.Job.wire++[false]:=rfl
  have ht:=encoded_from_gen (DescriptorFamilies.machine (decide (0<common)) true false true true) (.penalty (DescriptorFamilies.startRank 5 _))
    ini fin V ts.length ng ns pos neg jobs hV hg hw hscore
  refine ⟨_,?_,ht,?_,?_⟩
  · change ng≤rankPrice (by decide : 0<5) penaltyRoute D X+ps.length*(PenaltySourceState.cycleClock (P X)+1)+3+
       (rankPrice (by decide : 0<1) hitRoute D X+hs.length*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3)+1 at hng
    change ns≤RawScoreLoop.price ds jobs+5*V+7 at hns
    omega
  · exact hsgn
  · exact hmag
end SharpSparseBases.Algorithm.Binary.DescriptorInitialScoreLink
