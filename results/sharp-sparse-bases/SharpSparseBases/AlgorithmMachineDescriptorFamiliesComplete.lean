module
public import SharpSparseBases.AlgorithmMachineDescriptorFamilyStages
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorFamilyLayout
open DescriptorRankConsumer (initialRank finalRank outBank rankPrice)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
open DescriptorCanonicalRanks DescriptorRanks
theorem encoded_families {R C N B:ℕ} (P U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B) (V:ℕ)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRU:∀q,hitRad R q≤U) (hPU:∀q,penaltyRad R B N q≤U) (hKU:∀q,pairedRad R C q≤U)
    (hPair:DescriptorPairedLoop.bounds P I marks i j a d k (-(J:ℚ)) pre V (pairs R C hK)
      ((hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length-1) [false])
    (hPenalty:PenaltySourceState.bounds P I marks y c k common J pre V (penalties R B N hP)
      ((hits R hR).length+(penalties R B N hP).length-1)
      (DescriptorPairedLoop.emit I marks k (-(J:ℚ)) pre V (pairs R C hK)
        ((hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length-1) [false]))
    (hHit:DescriptorHitLoop.bounds P I marks y c i j a d k (common:ℚ) pre V (hits R hR) ((hits R hR).length-1)
      (PenaltySourceState.emit I marks k common J pre V (penalties R B N hP) ((hits R hR).length+(penalties R B N hP).length-1)
        (DescriptorPairedLoop.emit I marks k (-(J:ℚ)) pre V (pairs R C hK)
          ((hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length-1) [false]))):
    let D:=DescriptorRadixInit.dim R C N B
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let ks:=pairs R C hK
    let ix:=hs.length+ps.length+ks.length-1
    let ip:=hs.length+ps.length-1
    let ih:=hs.length-1
    let wK:=DescriptorPairedLoop.emit I marks k (-(J:ℚ)) pre V ks ix [false]
    let wP:=PenaltySourceState.emit I marks k common J pre V ps ip wK
    let wH:=DescriptorHitLoop.emit I k (common:ℚ) pre V hs ih wP
    let ini:=state I marks y c k common J pre V ix [false] (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
    let fin:=state I marks y c k common J pre V 0 wH (rankDone hitRoute D) (rankDone pairRoute D) (rankDone penaltyRoute D)
    let clock:=rankPrice (by decide : 0<3) pairRoute D U+ks.length*(DescriptorTupleEmit.cycleClock 3 P+1)+3+
      (rankPrice (by decide : 0<5) penaltyRoute D U+ps.length*(PenaltySourceState.cycleClock P+1)+3)+
      (rankPrice (by decide : 0<1) hitRoute D U+hs.length*(DescriptorTupleEmit.cycleClock 1 P+1)+3)+1
    ∃ n≤clock, Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
      (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) n (cfg (some (.pair (startRank 3 _))) ini) (cfg none fin):=by
  intro D hs ps ks ix ip ih wK wP wH ini fin clock
  have hpos:0<hs.length:=by change 0<(hits R hR).length;rw [DescriptorActualTerms.hit_len];exact Nat.zero_lt_of_lt y.isLt
  have eK:ix-ks.length=ip:=by dsimp [ix,ip];omega
  have eP:ip-ps.length=ih:=by dsimp [ip,ih];omega
  have eH:ih-hs.length=0:=by dsimp [ih];omega
  obtain ⟨nk,hk,tk⟩:=pair_source P U I marks y c i j a d k common J pre hp hlen V ix [false] hy hc hi hj ha hd hK hKU hPair
    (initialRank (K:=1) D).stk (initialRank (K:=5) D).stk (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)) (decide (0≤(common:ℚ).num))
  obtain ⟨np,hp',tp⟩:=penalty_source P U I marks y c k common J pre hp hlen V ip wK hP hPU hPenalty
    (initialRank (K:=1) D).stk (rankDone pairRoute D) (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num))
  obtain ⟨nh,hh,th⟩:=hit_source P U I marks y c i j a d k common J pre hp hlen V ih wP hi hj ha hd hR hRU hHit
    (rankDone pairRoute D) (rankDone penaltyRoute D) (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)) (decide (0≤(-(J:ℚ)).num))
  let m:=machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)) (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num))
  change Ticks (TM2.step m) nk (cfg (some (.pair (startRank 3 _))) ini)
    (cfg (some (.penalty (startRank 5 _))) (state I marks y c k common J pre V (ix-ks.length) wK (initialRank (K:=1) D).stk (rankDone pairRoute D) (initialRank (K:=5) D).stk)) at tk
  rw [eK] at tk
  change Ticks (TM2.step m) np _ (cfg (some (.hit (startRank 1 _))) (state I marks y c k common J pre V (ip-ps.length) wP (initialRank (K:=1) D).stk (rankDone pairRoute D) (rankDone penaltyRoute D))) at tp
  rw [eP] at tp
  change Ticks (TM2.step m) nh _ (cfg (some .done) (state I marks y c k common J pre V (ih-hs.length) wH (rankDone hitRoute D) (rankDone pairRoute D) (rankDone penaltyRoute D))) at th
  rw [eH] at th
  have hhalt:TM2.step m (cfg (some .done) fin)=some (cfg none fin):=rfl
  change nk≤rankPrice (by decide : 0<3) pairRoute D U+ks.length*(DescriptorTupleEmit.cycleClock 3 P+1)+3 at hk
  change np≤rankPrice (by decide : 0<5) penaltyRoute D U+ps.length*(PenaltySourceState.cycleClock P+1)+3 at hp'
  change nh≤rankPrice (by decide : 0<1) hitRoute D U+hs.length*(DescriptorTupleEmit.cycleClock 1 P+1)+3 at hh
  exact ⟨nk+np+nh+1,by dsimp [clock];omega,ticks_join (ticks_join (ticks_join tk tp) th) (ticks_one hhalt)⟩
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
