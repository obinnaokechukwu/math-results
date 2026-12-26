module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialStages
import Mathlib.Tactic

/-! Pair-only actual initial K job generator. Uses the same pair child
and exact physical source context as candidate evaluation, but halts
after outputting K terms, not zero-filled J or unused penalty terms. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialTerms
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorFamilies DescriptorFamilyLayout DescriptorCanonicalRanks DescriptorDataBound
open DescriptorRankConsumer (initialRank rankPrice)
open DescriptorRankStream (pairRoute)
noncomputable def kMachine:Phase→Stmt
 | .pair p=>relocate pairLayout Phase.pair (fun _=>.done) (pairMachine true p)
 | _=>.halt
theorem k_pair_run (n:ℕ) (s:Bank→List Bool)
    (a z:DescriptorRankConsumer.Cfg 3 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 3))
    (p:PairPhase) (ha:a.l=some p) (hv:a.var=none) (hz:z.l=some .done) (hzv:z.var=none)
    (hview:project pairLayout s=a.stk) (h:Ticks (TM2.step (pairMachine true)) n a z):
    ∃ t,Ticks (TM2.step kMachine) (n+1) (cfg (some (.pair p)) s) (cfg (some .done) t) ∧
      project pairLayout t=z.stk ∧ ∀ q,(∀ r,q≠pairSlot r)→t q=s q:=by
  have hz':z=⟨some .done,none,z.stk⟩:=by cases z;simp_all
  have hh:TM2.step (pairMachine true) z=some ⟨none,none,z.stk⟩:=by rw [hz'];rfl
  have hr:Related pairLayout Phase.pair (fun _=>.done) a (cfg (some (.pair p)) s):=
    ⟨by simp [cfg,Label,ha],by simp [cfg,hv],hview⟩
  exact halt_to_next pairLayout Phase.pair (fun _=>.done)
    (pairMachine true) kMachine (fun _=>rfl) (ticks_join h (ticks_one hh)) hr
theorem encoded_k {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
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
    ∃ n≤rankPrice (by decide : 0<3) pairRoute D X+ks.length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+4,
      Ticks (TM2.step kMachine) n (cfg (some (.pair (startRank 3 _))) ini) (cfg none fin):=by
  intro D V ks ts ini out fin
  have hU:∀ q,DescriptorRanks.pairedRad R C q≤X:=by intro q;fin_cases q <;> assumption
  have hB:=k_job_bounds X I marks i j a d g k hK hRX hCX hNX hX
  obtain ⟨n,hn,ht⟩:=DescriptorRankConsumer.encoded_pairs (P X) X I marks i j a d k 1 [] (by simp) (by simp) V (ks.length-1) [false] hK hU hB
  let cs:=DescriptorTupleLoad.owners (DescriptorPairedLoop.state I marks i j a d k 1 [] V (ks.length-1) [false]) []
  let zs:=DescriptorTupleLoad.owners (DescriptorPairedLoop.state I marks i j a d k 1 [] V 0 out) []
  let ca:DescriptorRankConsumer.Cfg 3 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 3):=DescriptorRankConsumer.cfg none (startRank 3 _) (initialRank (K:=3) D).stk cs
  let z:DescriptorRankConsumer.Cfg 3 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 3):=DescriptorRankConsumer.cfg none .done (rankDone pairRoute D) zs
  have hv:project pairLayout ini=ca.stk:=pair_view _ _ _ D _ _ _ (initial_dim D) cs (fun b hb=>pair_child I marks y c i j a d k 0 (-1) [] V (ks.length-1) [false] hy hc hi hj ha hd _ _ _ b hb)
  have hv':project pairLayout fin=z.stk:=pair_view _ _ _ D _ _ _ (final_dim pairRoute D) zs (fun b hb=>pair_child I marks y c i j a d k 0 (-1) [] V 0 out hy hc hi hj ha hd _ _ _ b hb)
  have he:=k_wire (B:=B) I marks k V hK
  change DescriptorPairedLoop.emit I marks k 1 ([]:List (ColumnToken B N)) V ks (ks.length-1) [false]=out at he
  change Ticks (TM2.step (pairMachine true)) n ca (DescriptorRankConsumer.cfg none .done (rankDone pairRoute D)
    (DescriptorTupleLoad.owners (DescriptorPairedLoop.state I marks i j a d k 1 [] V (ks.length-1-ks.length) (DescriptorPairedLoop.emit I marks k 1 [] V ks (ks.length-1) [false])) [])) at ht
  rw [he,show ks.length-1-ks.length=0 by omega] at ht
  obtain ⟨t,hs,hp',hf⟩:=k_pair_run n ini ca z (startRank 3 _) rfl rfl rfl rfl hv ht
  have te:t=fin:=host_eq pairLayout (fun _=>rfl) t fin (hp'.trans hv'.symm)
    (fun b hb=>(hf b hb).trans (pair_frame I marks y c k 0 (-1) ([]:List (ColumnToken B N)) V (ks.length-1) 0 [false] out _ _ _ _ b hb).symm)
  rw [te] at hs
  have hh:TM2.step kMachine (cfg (some .done) fin)=some (cfg none fin):=rfl
  change n≤rankPrice (by decide : 0<3) pairRoute D X+ks.length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+2 at hn
  exact ⟨n+1+1,by omega,ticks_join hs (ticks_one hh)⟩
end SharpSparseBases.Algorithm.Binary.DescriptorInitialTerms
