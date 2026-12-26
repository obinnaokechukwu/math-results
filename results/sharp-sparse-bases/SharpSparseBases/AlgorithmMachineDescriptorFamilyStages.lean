module
public import SharpSparseBases.AlgorithmMachineDescriptorFamilySource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorFamilyLayout
open DescriptorRankConsumer (initialRank finalRank outBank rankPrice)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
open DescriptorCanonicalRanks DescriptorRanks
theorem host_eq {K:Type} (e:Layout (fun _:K=>Bool) Alphabet)
    (he:∀ b,e.symbols b=Equiv.refl Bool) (a b:Bank→List Bool)
    (hp:project e a=project e b) (hf:∀ r,(∀ q,r≠e.slot q)→a r=b r):a=b:=by
  funext r
  by_cases hr:∃ q,r=e.slot q
  · obtain ⟨q,rfl⟩:=hr
    have h:=congrFun hp q
    unfold project at h;rw [he] at h;simpa using h
  · exact hf r (fun q h=>hr ⟨q,h⟩)

theorem pair_source {R C N B:ℕ} (P U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B) (V idx:ℕ) (wire:List Bool)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hRad:∀q,0<pairedRad R C q) (hU:∀q,pairedRad R C q≤U)
    (hB:DescriptorPairedLoop.bounds P I marks i j a d k (-(J:ℚ)) pre V (pairs R C hRad) idx wire)
    (h:DescriptorRankStream.Bank 1→List Bool)
    (q:DescriptorRankStream.Bank 5→List Bool) (nz jp jnz hsgn:Bool):
    let D:=DescriptorRadixInit.dim R C N B
    let xs:=pairs R C hRad
    let u:=(-(J:ℚ))
    let ini:=state I marks y c k common J pre V idx wire h (initialRank (K:=3) D).stk q
    let out:=DescriptorPairedLoop.emit I marks k u pre V xs idx wire
    let fin:=state I marks y c k common J pre V (idx-xs.length) out h (rankDone pairRoute D) q
    ∃ n≤rankPrice (by decide : 0<3) pairRoute D U+xs.length*(DescriptorTupleEmit.cycleClock 3 P+1)+3,
      Ticks (TM2.step (machine nz jp jnz (decide (0≤u.num)) hsgn)) n (cfg (some (.pair (startRank 3 _))) ini) (cfg (some (.penalty (startRank 5 _))) fin):=by
  intro D xs u ini out fin
  obtain ⟨n,hn,ht⟩:=DescriptorRankConsumer.encoded_pairs P U I marks i j a d k u pre hp hlen V idx wire hRad hU hB
  let cs:=DescriptorTupleLoad.owners (DescriptorPairedLoop.state I marks i j a d k u pre V idx wire) []
  let zs:=DescriptorTupleLoad.owners (DescriptorPairedLoop.state I marks i j a d k u pre V (idx-xs.length) out) []
  let ca:DescriptorRankConsumer.Cfg 3 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 3):=DescriptorRankConsumer.cfg none (startRank 3 _) (initialRank (K:=3) D).stk cs
  let z:DescriptorRankConsumer.Cfg 3 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 3):=DescriptorRankConsumer.cfg none .done (rankDone pairRoute D) zs
  have hv:project pairLayout ini=ca.stk:=
    pair_view _ _ _ D _ _ _ (initial_dim D) cs (fun b hb=>pair_child I marks y c i j a d k common J pre V idx wire hy hc hi hj ha hd _ _ _ b hb)
  have hv':project pairLayout fin=z.stk:=
    pair_view _ _ _ D _ _ _ (final_dim pairRoute D) zs (fun b hb=>pair_child I marks y c i j a d k common J pre V (idx-xs.length) out hy hc hi hj ha hd _ _ _ b hb)
  change Ticks (TM2.step (pairMachine (decide (0≤u.num)))) n ca z at ht
  obtain ⟨t,hs,hp',hf⟩:=pair_run nz jp jnz (decide (0≤u.num)) hsgn n ini ca z (startRank 3 _) rfl rfl rfl rfl hv ht
  have he:t=fin:=host_eq pairLayout (fun _=>rfl) t fin (hp'.trans hv'.symm) (fun b hb=>(hf b hb).trans (pair_frame I marks y c k common J pre V idx (idx-xs.length) wire out _ _ _ _ b hb).symm)
  rw [he] at hs
  change n≤rankPrice (by decide : 0<3) pairRoute D U+xs.length*(DescriptorTupleEmit.cycleClock 3 P+1)+2 at hn
  exact ⟨n+1,by omega,hs⟩

theorem hit_source {R C N B:ℕ} (P U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B) (V idx:ℕ) (wire:List Bool)
     (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hRad:∀q,0<hitRad R q) (hU:∀q,hitRad R q≤U)
    (hB:DescriptorHitLoop.bounds P I marks y c i j a d k (common:ℚ) pre V (hits R hRad) idx wire)
    (p:DescriptorRankStream.Bank 3→List Bool)
    (q:DescriptorRankStream.Bank 5→List Bool) (nz jp jnz psgn:Bool):
    let D:=DescriptorRadixInit.dim R C N B
    let xs:=hits R hRad
    let u:=(common:ℚ)
    let ini:=state I marks y c k common J pre V idx wire (initialRank (K:=1) D).stk p q
    let out:=DescriptorHitLoop.emit I k u pre V xs idx wire
    let fin:=state I marks y c k common J pre V (idx-xs.length) out (rankDone hitRoute D) p q
    ∃ n≤rankPrice (by decide : 0<1) hitRoute D U+xs.length*(DescriptorTupleEmit.cycleClock 1 P+1)+3,
      Ticks (TM2.step (machine nz jp jnz psgn (decide (0≤u.num)))) n (cfg (some (.hit (startRank 1 _))) ini) (cfg (some (.done)) fin):=by
  intro D xs u ini out fin
  obtain ⟨n,hn,ht⟩:=DescriptorRankConsumer.encoded_hits P U I marks y c i j a d k u pre hp hlen V idx wire hRad hU hB
  let cs:=DescriptorTupleLoad.owners (DescriptorHitLoop.state I marks y c i j a d k u pre V idx wire) []
  let zs:=DescriptorTupleLoad.owners (DescriptorHitLoop.state I marks y c i j a d k u pre V (idx-xs.length) out) []
  let ca:DescriptorRankConsumer.Cfg 1 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 1):=DescriptorRankConsumer.cfg none (startRank 1 _) (initialRank (K:=1) D).stk cs
  let z:DescriptorRankConsumer.Cfg 1 (none:DescriptorTupleLoad.Bank) (DescriptorTupleLoop.Phase 1):=DescriptorRankConsumer.cfg none .done (rankDone hitRoute D) zs
  have hv:project hitLayout ini=ca.stk:=
    hit_view _ _ _ D _ _ _ (initial_dim D) cs (fun b hb=>hit_child I marks y c i j a d k common J pre V idx wire hi hj ha hd _ _ _ b hb)
  have hv':project hitLayout fin=z.stk:=
    hit_view _ _ _ D _ _ _ (final_dim hitRoute D) zs (fun b hb=>hit_child I marks y c i j a d k common J pre V (idx-xs.length) out hi hj ha hd _ _ _ b hb)
  change Ticks (TM2.step (hitMachine (decide (0≤u.num)))) n ca z at ht
  obtain ⟨t,hs,hp',hf⟩:=hit_run nz jp jnz psgn (decide (0≤u.num)) n ini ca z (startRank 1 _) rfl rfl rfl rfl hv ht
  have he:t=fin:=host_eq hitLayout (fun _=>rfl) t fin (hp'.trans hv'.symm) (fun b hb=>(hf b hb).trans (hit_frame I marks y c k common J pre V idx (idx-xs.length) wire out _ _ _ _ b hb).symm)
  rw [he] at hs
  change n≤rankPrice (by decide : 0<1) hitRoute D U+xs.length*(DescriptorTupleEmit.cycleClock 1 P+1)+2 at hn
  exact ⟨n+1,by omega,hs⟩

theorem penalty_source {R C N B:ℕ} (P U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B) (V idx:ℕ) (wire:List Bool)
    (hRad:∀q,0<penaltyRad R B N q) (hU:∀q,penaltyRad R B N q≤U)
    (hB:PenaltySourceState.bounds P I marks y c k common J pre V (penalties R B N hRad) idx wire)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool) (psgn hsgn:Bool):
    let D:=DescriptorRadixInit.dim R C N B
    let xs:=penalties R B N hRad
    let nz:=decide (0<common)
    let jp:=decide (0≤J)
    let jnz:=decide (0<J.natAbs)
    let ini:=state I marks y c k common J pre V idx wire h p (initialRank (K:=5) D).stk
    let out:=PenaltySourceState.emit I marks k common J pre V xs idx wire
    let fin:=state I marks y c k common J pre V (idx-xs.length) out h p (rankDone penaltyRoute D)
    ∃ n≤rankPrice (by decide : 0<5) penaltyRoute D U+xs.length*(PenaltySourceState.cycleClock P+1)+3,
      Ticks (TM2.step (machine nz jp jnz psgn hsgn)) n (cfg (some (.penalty (startRank 5 _))) ini) (cfg (some (.hit (startRank 1 _))) fin):=by
  intro D xs nz jp jnz ini out fin
  obtain ⟨n,hn,ht⟩:=DescriptorRankConsumer.encoded_penalties P U I marks y c k common J pre hp hlen V idx wire hRad hU hB
  let cs:=baseState I marks y c k common J pre V idx wire
  let zs:=baseState I marks y c k common J pre V (idx-xs.length) out
  let ca:=DescriptorRankConsumer.cfg PenaltyTupleLoop.streamBank (startRank 5 PenaltyTupleLoop.Phase) (initialRank (K:=5) D).stk cs
  let z:DescriptorRankConsumer.Cfg 5 PenaltyTupleLoop.streamBank PenaltyTupleLoop.Phase:=DescriptorRankConsumer.cfg PenaltyTupleLoop.streamBank .done (rankDone penaltyRoute D) zs
  have hv:project penaltyLayout ini=ca.stk:=penalty_view cs _ _ D h p _ (initial_dim D)
  have hv':project penaltyLayout fin=z.stk:=penalty_view zs _ _ D h p _ (final_dim penaltyRoute D)
  change Ticks (TM2.step (penaltyMachine nz jp jnz)) n ca z at ht
  obtain ⟨t,hs,hp',hf⟩:=penalty_run nz jp jnz psgn hsgn n ini ca z (startRank 5 _) rfl rfl rfl rfl hv ht
  have he:t=fin:=host_eq penaltyLayout (fun _=>rfl) t fin (hp'.trans hv'.symm) (fun b hb=>(hf b hb).trans (penalty_frame I marks y c k common J pre V idx (idx-xs.length) wire out _ _ _ _ b hb).symm)
  rw [he] at hs
  change n≤rankPrice (by decide : 0<5) penaltyRoute D U+xs.length*(PenaltySourceState.cycleClock P+1)+2 at hn
  exact ⟨n+1,by omega,hs⟩
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
