module
public import SharpSparseBases.AlgorithmMachineDescriptorCandidateCycle
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesClock
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesFinite
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorCandidateCycle
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound
open DescriptorRankConsumer (initialRank)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
def candidate {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (pre:List (ColumnToken B N)) (x:ColumnToken B N):RawArgmax.Candidate:=
  RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) (PrefixSelect.integerCandidateWidth R C N B g k) pre
    ((columnSupports B N).drop (pre++[x]).length) (DescriptorActualTerms.terms g k I marks hR hP hK) PrefixSelect.rankToken x
theorem prefix_wire (r:List ℕ):PrefixRankAppend.wire r=RawTokenStream.prefixWire r:=rfl
theorem actual_cycle {R C N B:ℕ} (X U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (pre oldFull:List (ColumnToken B N)) (x:ColumnToken B N)
    (hp:∀ j (hj:j<(pre++[x]).length),(pre++[x])[j].1.val=j) (hlen:pre.length<B)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (oldIdx:ℕ) (oldWire out:List Bool) (hOld:oldFull.length=(pre++[x]).length)
    (rh:DescriptorRankStream.Bank 1→List Bool) (rp:DescriptorRankStream.Bank 3→List Bool) (rk:DescriptorRankStream.Bank 5→List Bool)
    (hU:∀ b,(DescriptorFamilies.state I marks y c k (DescriptorActualTerms.common B g k I marks) (WeightedIntegerScore.Jnum B g k I marks) oldFull
      (PrefixSelect.integerCandidateWidth R C N B g k) oldIdx oldWire rh rp rk b).length≤U):
    let D:=DescriptorRadixInit.dim R C N B
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let common:=DescriptorActualTerms.common B g k I marks
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let ks:=pairs R C hK
    let ix:=hs.length+ps.length+ks.length-1
    let C:=candidate g k I marks hR hP hK pre x
    let jobs:=C.jobs.flatMap RawScoreLoop.Job.wire++[false]
    let old:=DescriptorFamilies.state I marks y c k common J oldFull V oldIdx oldWire rh rp rk
    let z:=DescriptorFamilies.state I marks y c k common J (pre++[x]) V 0 jobs (DescriptorFamilies.rankDone hitRoute D) (DescriptorFamilies.rankDone pairRoute D) (DescriptorFamilies.rankDone penaltyRoute D)
    let r:=PrefixRankAppend.wire (PrefixSelect.ranks pre)
    let cnt:=List.replicate ix false
    let rank:=List.replicate x.2.val false
    let clock:=Fintype.card GBank*(U+1)+1+1+(2*r.length+3)+(2*cnt.length+3)+1+
      (2*rank.length+3)+(2*r.length+x.2.val+9)+DescriptorFamilies.familyP X+(2*rank.length+3)+(2*jobs.length+x.2.val+7)+1
    ∃ n≤clock,Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
      (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) n
      (cfg (some start) old r cnt rank [] [] [] out) (cfg none z r cnt rank [] [] [] (C.wire++out)):=by
  intro D V common J hs ps ks ix C jobs old z r cnt rank clock
  let nz:=decide (0<common)
  let jp:=decide (0≤J)
  let jnz:=decide (0<J.natAbs)
  let psgn:=decide (0≤(-(J:ℚ)).num)
  let hsgn:=decide (0≤(common:ℚ).num)
  let ini:=DescriptorFamilies.state I marks y c k common J (pre++[x]) V ix [false] (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
  let ready:=Function.update ini DescriptorCandidateRearm.prefixBank r
  obtain ⟨n,hn,h0⟩:=rearm_run nz jp jnz psgn hsgn old r cnt rank out U hU
  have hready:DescriptorCandidateRearm.ready old r cnt=ready:=
    DescriptorCandidateRearm.ready_source I marks y c k common J oldFull (pre++[x]) V oldIdx ix oldWire hOld rh rp rk r
  rw [hready] at h0
  have h1:=copy_run nz jp jnz psgn hsgn false ready r cnt rank out
  have h2:=append_run nz jp jnz psgn hsgn ready (PrefixSelect.ranks pre) r cnt x.2.val out (by simp [ready,r])
  have hfull:Function.update ready DescriptorCandidateRearm.prefixBank (PrefixRankAppend.wire (PrefixSelect.ranks pre++[x.2.val]))=ini:=by
    unfold ready
    rw [Function.update_idem]
    have he:PrefixRankAppend.wire (PrefixSelect.ranks pre++[x.2.val])=ini DescriptorCandidateRearm.prefixBank:=by
      change _=RawTokenStream.prefixWire ((pre++[x]).map (fun t=>t.2.val))
      simp [prefix_wire,PrefixSelect.ranks]
    rw [he,Function.update_eq_self]
  rw [hfull] at h2
  obtain ⟨t,ht,h⟩:=DescriptorFamilies.encoded_candidate X I marks y c i j a d g k pre x hp hlen hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  have h3:=generate_run nz jp jnz psgn hsgn ini z r cnt rank out t h
  have h4:=copy_run nz jp jnz psgn hsgn true z r cnt rank out
  have hz:z DescriptorCandidateRearm.jobBank=jobs:=rfl
  have h5:=packet_run nz jp jnz psgn hsgn z r cnt x.2.val C rfl hz out
  have hhalt:TM2.step (machine nz jp jnz psgn hsgn) (cfg (some .done) z r cnt rank [] [] [] (C.wire++out))=some (cfg none z r cnt rank [] [] [] (C.wire++out)):=rfl
  have hcb:=DescriptorFamilies.candidate_clock_bound X g k I marks pre x hlen (Nat.zero_lt_of_lt a.isLt) hR hP hK hRX hCX hNX hX
  have ht':t≤DescriptorFamilies.familyP X:=ht.trans hcb
  rw [hz] at h5
  have hh:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h0 h1) h2) h3) h4) h5) (ticks_one hhalt)
  refine ⟨_,?_,hh⟩
  change n≤Fintype.card GBank*(U+1)+1+1+(2*r.length+3)+(2*cnt.length+3)+1 at hn
  have hr:(PrefixRankAppend.wire (PrefixSelect.ranks pre)).length=r.length:=rfl
  dsimp [clock]
  omega
theorem actual_cycle_from_frame {R C N B:ℕ} (X U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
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
    let C:=candidate g k I marks hR hP hK pre x
    let jobs:=C.jobs.flatMap RawScoreLoop.Job.wire++[false]
    let z:=DescriptorFamilies.state I marks y c k common J (pre++[x]) V 0 jobs (DescriptorFamilies.rankDone hitRoute D) (DescriptorFamilies.rankDone pairRoute D) (DescriptorFamilies.rankDone penaltyRoute D)
    let r:=PrefixRankAppend.wire (PrefixSelect.ranks pre)
    let cnt:=List.replicate ix false
    let rank:=List.replicate x.2.val false
    let clock:=Fintype.card GBank*(U+1)+1+1+(2*r.length+3)+(2*cnt.length+3)+1+
      (2*rank.length+3)+(2*r.length+x.2.val+9)+DescriptorFamilies.familyP X+(2*rank.length+3)+(2*jobs.length+x.2.val+7)+1
    ∃ n≤clock,Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
      (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) n
      (cfg (some start) old r cnt rank [] [] [] out) (cfg none z r cnt rank [] [] [] (C.wire++out)):=by
  intro D V common J hs ps ks ix C jobs z r cnt rank clock
  let nz:=decide (0<common)
  let jp:=decide (0≤J)
  let jnz:=decide (0<J.natAbs)
  let psgn:=decide (0≤(-(J:ℚ)).num)
  let hsgn:=decide (0≤(common:ℚ).num)
  let ini:=DescriptorFamilies.state I marks y c k common J (pre++[x]) V ix [false] (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
  let ready:=Function.update ini DescriptorCandidateRearm.prefixBank r
  obtain ⟨n,hn,h0⟩:=rearm_run nz jp jnz psgn hsgn old r cnt rank out U hU
  let ref:=DescriptorFamilies.state I marks y c k common J (pre++[x]) V 0 [false]
      (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
  have hclear:DescriptorCandidateRearm.cleared old=DescriptorCandidateRearm.cleared ref:=by
    funext b
    unfold DescriptorCandidateRearm.cleared
    by_cases hb:DescriptorCandidateRearm.keep b=true
    · rw [ite_eq_left hb,ite_eq_left hb];exact hframe b hb
    · have h:DescriptorCandidateRearm.keep b=false:=Bool.eq_false_iff.mpr hb
      simp [h]
  have hready:DescriptorCandidateRearm.ready old r cnt=ready:=by
    unfold DescriptorCandidateRearm.ready DescriptorCandidateRearm.seeded
    rw [hclear]
    change DescriptorCandidateRearm.ready ref r cnt=ready
    exact DescriptorCandidateRearm.ready_source I marks y c k common J (pre++[x]) (pre++[x]) V 0 ix [false] rfl _ _ _ r
  rw [hready] at h0
  have h1:=copy_run nz jp jnz psgn hsgn false ready r cnt rank out
  have h2:=append_run nz jp jnz psgn hsgn ready (PrefixSelect.ranks pre) r cnt x.2.val out (by simp [ready,r])
  have hfull:Function.update ready DescriptorCandidateRearm.prefixBank (PrefixRankAppend.wire (PrefixSelect.ranks pre++[x.2.val]))=ini:=by
    unfold ready
    rw [Function.update_idem]
    have he:PrefixRankAppend.wire (PrefixSelect.ranks pre++[x.2.val])=ini DescriptorCandidateRearm.prefixBank:=by
      change _=RawTokenStream.prefixWire ((pre++[x]).map (fun t=>t.2.val))
      simp [prefix_wire,PrefixSelect.ranks]
    rw [he,Function.update_eq_self]
  rw [hfull] at h2
  obtain ⟨t,ht,h⟩:=DescriptorFamilies.encoded_candidate X I marks y c i j a d g k pre x hp hlen hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  have h3:=generate_run nz jp jnz psgn hsgn ini z r cnt rank out t h
  have h4:=copy_run nz jp jnz psgn hsgn true z r cnt rank out
  have hz:z DescriptorCandidateRearm.jobBank=jobs:=rfl
  have h5:=packet_run nz jp jnz psgn hsgn z r cnt x.2.val C rfl hz out
  have hhalt:TM2.step (machine nz jp jnz psgn hsgn) (cfg (some .done) z r cnt rank [] [] [] (C.wire++out))=some (cfg none z r cnt rank [] [] [] (C.wire++out)):=rfl
  have hcb:=DescriptorFamilies.candidate_clock_bound X g k I marks pre x hlen (Nat.zero_lt_of_lt a.isLt) hR hP hK hRX hCX hNX hX
  have ht':t≤DescriptorFamilies.familyP X:=ht.trans hcb
  rw [hz] at h5
  have hh:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h0 h1) h2) h3) h4) h5) (ticks_one hhalt)
  refine ⟨_,?_,hh⟩
  change n≤Fintype.card GBank*(U+1)+1+1+(2*r.length+3)+(2*cnt.length+3)+1 at hn
  have hr:(PrefixRankAppend.wire (PrefixSelect.ranks pre)).length=r.length:=rfl
  dsimp [clock]
  omega
end SharpSparseBases.Algorithm.Binary.DescriptorCandidateCycle
