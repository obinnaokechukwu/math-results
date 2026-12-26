module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialTerms
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorFamilies DescriptorCanonicalRanks DescriptorDataBound
open DescriptorRankConsumer (initialRank rankPrice)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
theorem k_source {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (h:DescriptorRankStream.Bank 1→List Bool) (q:DescriptorRankStream.Bank 5→List Bool):
    let D:=DescriptorRadixInit.dim R C N B
    let V:=RawScoreLoop.initialWidth R C N B g k
    let ks:=pairs R C hK
    let ts:=kterms (B:=B) k I marks hK
    let ini:=state I marks y c k 0 (-1) ([]:List (ColumnToken B N)) V (ks.length-1) [false] h (initialRank (K:=3) D).stk q
    let out:=(RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] (columnSupports B N) ts).flatMap RawScoreLoop.Job.wire++[false]
    let fin:=state I marks y c k 0 (-1) ([]:List (ColumnToken B N)) V 0 out h (rankDone pairRoute D) q
    ∃ n≤rankPrice (by decide : 0<3) pairRoute D X+ks.length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+3,
      Ticks (TM2.step (machine false false true true true)) n (cfg (some (.pair (startRank 3 _))) ini)
        (cfg (some (.penalty (startRank 5 _))) fin):=by
  intro D V ks ts ini out fin
  have hU:∀ q,DescriptorRanks.pairedRad R C q≤X:=by intro q;fin_cases q <;> assumption
  have hB:=k_job_bounds X I marks i j a d g k hK hRX hCX hNX hX
  obtain ⟨n,hn,ht⟩:=pair_source (P X) X I marks y c i j a d k 0 (-1) ([]:List (ColumnToken B N))
    (by simp) (by simp) V (ks.length-1) [false] hy hc hi hj ha hd hK hU hB h q false false true true
  have he:=k_wire (B:=B) I marks k V hK
  change DescriptorPairedLoop.emit I marks k 1 ([]:List (ColumnToken B N)) V ks (ks.length-1) [false]=out at he
  change Ticks (TM2.step (machine false false true true true)) n (cfg (some (.pair (startRank 3 _))) ini)
    (cfg (some (.penalty (startRank 5 _))) (state I marks y c k 0 (-1) ([]:List (ColumnToken B N)) V (ks.length-1-ks.length)
      (DescriptorPairedLoop.emit I marks k 1 [] V ks (ks.length-1) [false]) h (rankDone pairRoute D) q)) at ht
  rw [he,show ks.length-1-ks.length=0 by omega] at ht
  exact ⟨n,hn,ht⟩

theorem j_source {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (p:DescriptorRankStream.Bank 3→List Bool):
    let D:=DescriptorRadixInit.dim R C N B
    let V:=RawScoreLoop.initialWidth R C N B g k
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let ip:=hs.length+ps.length-1
    let _ih:=hs.length-1
    let common:=g*k
    let ts:=jterms g k I marks hR hP
    let ini:=state I marks y c k common 0 ([]:List (ColumnToken B N)) V ip [false] (initialRank (K:=1) D).stk p (initialRank (K:=5) D).stk
    let out:=(RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] (columnSupports B N) ts).flatMap RawScoreLoop.Job.wire++[false]
    let fin:=state I marks y c k common 0 ([]:List (ColumnToken B N)) V 0 out (rankDone hitRoute D) p (rankDone penaltyRoute D)
    ∃ n≤rankPrice (by decide : 0<5) penaltyRoute D X+ps.length*(PenaltySourceState.cycleClock (P X)+1)+3+
      (rankPrice (by decide : 0<1) hitRoute D X+hs.length*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3)+1,
      Ticks (TM2.step (machine (decide (0<common)) true false true true)) n (cfg (some (.penalty (startRank 5 _))) ini)
        (cfg none fin):=by
  intro D V hs ps ip ih common ts ini out fin
  let wP:=PenaltySourceState.emit I marks k common 0 [] V ps ip [false]
  have hD:=context_dims R C N B g k X hRX hCX hNX hX
  have hRU:∀ q,DescriptorRanks.hitRad R q≤X:=by intro q;fin_cases q;exact hRX
  have hPU:∀ q,DescriptorRanks.penaltyRad R B N q≤X:=by intro q;fin_cases q <;> first | exact hD.2.2.2.1 | assumption
  obtain ⟨hPen,hHit⟩:=j_job_bounds X I marks y c i j a d g k hR hP hRX hCX hNX hX
  obtain ⟨np,hp',tp⟩:=penalty_source (P X) X I marks y c k common 0 ([]:List (ColumnToken B N))
    (by simp) (by simp) V ip [false] hP hPU hPen (initialRank (K:=1) D).stk p true true
  obtain ⟨nh,hh,th⟩:=hit_source (P X) X I marks y c i j a d k common 0 ([]:List (ColumnToken B N))
    (by simp) (by simp) V ih wP hi hj ha hd hR hRU hHit p (rankDone penaltyRoute D) (decide (0<common)) true false true
  have hsign:decide (0≤(common:ℚ).num)=true:=by simp
  rw [hsign] at th
  have hidx:ip-ps.length=ih:=by
    have h:0<hs.length:=by change 0<(hits R hR).length;rw [DescriptorActualTerms.hit_len];exact Nat.zero_lt_of_lt y.isLt
    dsimp [ip,ih];omega
  let m:=machine (decide (0<common)) true false true true
  change Ticks (TM2.step m) np _ (cfg (some (.hit (startRank 1 _))) (state I marks y c k common 0 ([]:List (ColumnToken B N)) V (ip-ps.length) wP
      (initialRank (K:=1) D).stk p (rankDone penaltyRoute D))) at tp
  rw [hidx] at tp
  change Ticks (TM2.step m) nh _ (cfg (some .done) (state I marks y c k common 0 ([]:List (ColumnToken B N)) V (ih-hs.length)
    (DescriptorHitLoop.emit I k (common:ℚ) [] V hs ih wP) (rankDone hitRoute D) p (rankDone penaltyRoute D))) at th
  have he:=j_wire I marks g k V hR hP
  change DescriptorHitLoop.emit I k (common:ℚ) ([]:List (ColumnToken B N)) V hs ih wP=out at he
  rw [he,show ih-hs.length=0 by dsimp [ih];omega] at th
  have hhalt:TM2.step m (cfg (some .done) fin)=some (cfg none fin):=rfl
  change np≤rankPrice (by decide : 0<5) penaltyRoute D X+ps.length*(PenaltySourceState.cycleClock (P X)+1)+3 at hp'
  change nh≤rankPrice (by decide : 0<1) hitRoute D X+hs.length*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3 at hh
  exact ⟨np+nh+1,by omega,ticks_join (ticks_join tp th) (ticks_one hhalt)⟩
end SharpSparseBases.Algorithm.Binary.DescriptorInitialTerms
