module
public import SharpSparseBases.AlgorithmMachineDescriptorCandidateFrame
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorCandidateCycle
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound
open DescriptorRankConsumer (initialRank)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
def cycleP (X U:ℕ):ℕ:=Fintype.card GBank*(U+1)+1+1+(2*contextP X+3)+(2*X+3)+1+
   (2*X+3)+(2*contextP X+X+9)+DescriptorFamilies.familyP X+(2*X+3)+(2*streamP X+X+7)+1
def outputP (X:ℕ):ℕ:=contextP X+6*DescriptorFamilies.familyP X
theorem candidate_wire_bound {R C N B:ℕ} (X g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (pre:List (ColumnToken B N)) (x:ColumnToken B N) (hlen:pre.length<B) (hN:0<N)
    (hX:RawArgmax.integerScalar R C N B g k≤X):
    ((candidate g k I marks hR hP hK pre x).jobs.flatMap RawScoreLoop.Job.wire++[false]).length≤streamP X:=by
  obtain ⟨hn,hj⟩:=DescriptorFamilies.candidate_dims hN g k I marks pre x hlen X hX hR hP hK
  let cnd:=candidate g k I marks hR hP hK pre x
  have hj':∀ j∈cnd.jobs,j.DimBounds (List.replicate (RawArgmax.termCount R C N B) 1) X ∧ j.Valid (List.replicate (RawArgmax.termCount R C N B) 1):=hj
  have hlen':cnd.jobs.length≤X:=by simpa [cnd,candidate,RawArgmax.sourceCandidate,RawScoreLoop.sourceJobs] using hn
  have h:=DescriptorFamilies.wires_bound X _ cnd.jobs hj'
  have hm:=Nat.mul_le_mul_right (RawScoreLoop.packetLimit X+2) hlen'
  unfold streamP
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  exact Nat.add_le_add_right (h.trans hm) 1
theorem candidate_index_bound {R C N B:ℕ} (X g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (pre:List (ColumnToken B N)) (x:ColumnToken B N) (hlen:pre.length<B) (hN:0<N)
    (hX:RawArgmax.integerScalar R C N B g k≤X):
    (hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length-1≤X:=by
  have h:=(DescriptorFamilies.candidate_dims hN g k I marks pre x hlen X hX hR hP hK).1
  have h':(hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length≤X:=by
    simpa [DescriptorActualTerms.terms,Nat.add_assoc] using h
  omega
theorem prefix_bound {R C N B:ℕ} (X g k:ℕ) (pre:List (ColumnToken B N)) (hlen:pre.length<B)
    (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    (PrefixRankAppend.wire (PrefixSelect.ranks pre)).length≤contextP X:=by
  have h:=prefix_length (PrefixSelect.ranks pre) X (by intro z hz;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hz;exact t.2.isLt.le.trans hNX)
  rw [←prefix_wire] at h
  rw [show (PrefixSelect.ranks pre).length=pre.length by simp [PrefixSelect.ranks]] at h
  have hb:B≤X:=by unfold RawArgmax.integerScalar at hX;omega
  have hm:=Nat.mul_le_mul_right (X+2) (show pre.length≤X by omega)
  unfold contextP
  nlinarith
theorem stack_bound {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (pre:List (ColumnToken B N)) (x:ColumnToken B N)
    (hp:∀ j (hj:j<(pre++[x]).length),(pre++[x])[j].1.val=j) (hlen:pre.length<B)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let D:=DescriptorRadixInit.dim R C N B
    let cnd:=candidate g k I marks hR hP hK pre x
    Bounded (DescriptorFamilies.state I marks y c k (DescriptorActualTerms.common B g k I marks)
      (WeightedIntegerScore.Jnum B g k I marks) (pre++[x]) (PrefixSelect.integerCandidateWidth R C N B g k) 0
      (cnd.jobs.flatMap RawScoreLoop.Job.wire++[false]) (DescriptorFamilies.rankDone hitRoute D) (DescriptorFamilies.rankDone pairRoute D) (DescriptorFamilies.rankDone penaltyRoute D)) (outputP X):=by
  intro D cnd
  obtain ⟨n,hn,h⟩:=DescriptorFamilies.encoded_candidate X I marks y c i j a d g k pre x hp hlen hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  have hb:=DescriptorFamilies.context_input_bound X k (DescriptorActualTerms.common B g k I marks)
    (WeightedIntegerScore.Jnum B g k I marks) I marks y c (pre++[x]) (PrefixSelect.integerCandidateWidth R C N B g k) _
    (DescriptorFamilies.context_dims R C N B g k X hRX hCX hNX hX) (by simp;omega)
    (candidate_index_bound X g k I marks hR hP hK pre x hlen hN hX)
  have hcb:=DescriptorFamilies.candidate_clock_bound X g k I marks pre x hlen hN hR hP hK hRX hCX hNX hX
  have hg:=run_bound _ h _ 6 hb (DescriptorFamilies.stack_calls _ _ _ _ _)
  intro b
  have hh:=hg b
  have hn':n≤DescriptorFamilies.familyP X:=hn.trans hcb
  exact hh.trans (by unfold outputP;omega)
theorem bounded_cycle_from_frame {R C N B:ℕ} (X U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (pre:List (ColumnToken B N)) (x:ColumnToken B N)
    (hp:∀ j (hj:j<(pre++[x]).length),(pre++[x])[j].1.val=j) (hlen:pre.length<B)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (old:GBank→List Bool) (out:List Bool)
    (hU:∀ b,(old b).length≤U)
    (hframe:∀ b,DescriptorCandidateRearm.keep b=true→ old b=
      DescriptorFamilies.state I marks y c k (DescriptorActualTerms.common B g k I marks) (WeightedIntegerScore.Jnum B g k I marks)
        (pre++[x]) (PrefixSelect.integerCandidateWidth R C N B g k) 0 [false]
        (initialRank (K:=1) (DescriptorRadixInit.dim R C N B)).stk (initialRank (K:=3) (DescriptorRadixInit.dim R C N B)).stk
        (initialRank (K:=5) (DescriptorRadixInit.dim R C N B)).stk b):
    let D:=DescriptorRadixInit.dim R C N B
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let common:=DescriptorActualTerms.common B g k I marks
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let ks:=pairs R C hK
    let ix:=hs.length+ps.length+ks.length-1
    let cnd:=candidate g k I marks hR hP hK pre x
    let jobs:=cnd.jobs.flatMap RawScoreLoop.Job.wire++[false]
    let z:=DescriptorFamilies.state I marks y c k common J (pre++[x]) V 0 jobs (DescriptorFamilies.rankDone hitRoute D) (DescriptorFamilies.rankDone pairRoute D) (DescriptorFamilies.rankDone penaltyRoute D)
    let r:=PrefixRankAppend.wire (PrefixSelect.ranks pre)
    let cnt:=List.replicate ix false
    let rank:=List.replicate x.2.val false
    ∃ n≤cycleP X U,Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
      (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) n
      (cfg (some start) old r cnt rank [] [] [] out) (cfg none z r cnt rank [] [] [] (cnd.wire++out)) :=by
  intro D V common J hs ps ks ix cnd jobs z r cnt rank
  obtain ⟨n,hn,h⟩:=actual_cycle_from_frame X U I marks y c i j a d g k pre x hp hlen hy hc hi hj ha hd hR hP hK hRX hCX hNX hX old out hU hframe
  refine ⟨n,hn.trans ?_,h⟩
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  have hjobs:jobs.length≤streamP X:=candidate_wire_bound X g k I marks hR hP hK pre x hlen hN hX
  have hidx:cnt.length≤X:=by simp only [cnt,List.length_replicate];exact candidate_index_bound X g k I marks hR hP hK pre x hlen hN hX
  have hr:r.length≤contextP X:=prefix_bound (R:=R) (C:=C) X g k pre hlen hNX hX
  have hx:x.2.val≤X:=x.2.isLt.le.trans hNX
  have hRank:rank.length≤X:=by simp [rank,hx]
  change n≤Fintype.card GBank*(U+1)+1+1+(2*r.length+3)+(2*cnt.length+3)+1+
      (2*rank.length+3)+(2*r.length+x.2.val+9)+DescriptorFamilies.familyP X+(2*rank.length+3)+(2*jobs.length+x.2.val+7)+1 at hn
  change Fintype.card GBank*(U+1)+1+1+(2*r.length+3)+(2*cnt.length+3)+1+
      (2*rank.length+3)+(2*r.length+x.2.val+9)+DescriptorFamilies.familyP X+(2*rank.length+3)+(2*jobs.length+x.2.val+7)+1≤cycleP X U
  unfold cycleP
  omega
end SharpSparseBases.Algorithm.Binary.DescriptorCandidateCycle
