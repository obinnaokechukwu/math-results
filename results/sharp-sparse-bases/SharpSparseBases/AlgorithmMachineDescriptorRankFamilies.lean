module
public import SharpSparseBases.AlgorithmMachineDescriptorRankConsumer
public import SharpSparseBases.AlgorithmMachineDescriptorCandidateJobs
import Mathlib.Tactic

/-! Physical canonical rank producer feeding the actual source descriptor
consumers in one shared bank. The initial rank-stream owner contains only
the fixed sentinel, never a prepared tuple list. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorRankConsumer
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorRankStream DescriptorCanonicalRanks DescriptorRanks
theorem hit_output (R C N B:ℕ) (hR:∀q,0<hitRad R q):
    (finalRank hitRoute (DescriptorRadixInit.dim R C N B)).stk outBank=
      DescriptorTupleLoop.wire ((hits R hR).map DescriptorHitLoop.tuple):=by
  change UnaryTupleLoop.emitN _ 0 _ [false]=_
  rw [hit_rad]
  exact hit_bytes R hR
theorem pair_output (R C N B:ℕ) (hK:∀q,0<pairedRad R C q):
    (finalRank pairRoute (DescriptorRadixInit.dim R C N B)).stk outBank=
      DescriptorTupleLoop.wire ((pairs R C hK).map DescriptorPairedLoop.tuple):=by
  change UnaryTupleLoop.emitN _ 0 _ [false]=_
  rw [pair_rad]
  exact paired_bytes R C hK
theorem penalty_output (R C N B:ℕ) (hP:∀q,0<penaltyRad R B N q):
    (finalRank penaltyRoute (DescriptorRadixInit.dim R C N B)).stk outBank=
      DescriptorTupleLoop.wire ((penalties R B N hP).map penaltyTuple):=by
  change UnaryTupleLoop.emitN _ 0 _ [false]=_
  rw [penalty_rad]
  exact penalty_bytes R B N hP

open DescriptorTupleLoad (hitMap hit_inj pairedMap paired_inj)

theorem encoded_hits {R C N B:ℕ} (P U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B) (V idx:ℕ) (wire:List Bool)
    (hRad:∀q,0<hitRad R q) (hU:∀q,hitRad R q≤U)
    (hB:DescriptorHitLoop.bounds P I marks y c i j a d k u pre V (hits R hRad) idx wire):
    let D:=DescriptorRadixInit.dim R C N B
    let xs:=hits R hRad
    let child:=DescriptorTupleLoop.machine hitMap hit_inj .hit (decide (0≤u.num))
    let initC:DescriptorTupleLoad.Bank→List Bool:=DescriptorTupleLoad.owners (DescriptorHitLoop.state I marks y c i j a d k u pre V idx wire) []
    let z:DescriptorTupleLoop.Cfg 1:=DescriptorTupleLoop.cfg none (DescriptorHitLoop.state I marks y c i j a d k u pre V (idx-xs.length) (DescriptorHitLoop.emit I k u pre V xs idx wire)) []
    ∃ n≤rankPrice (by decide : 0<1) hitRoute D U+xs.length*(DescriptorTupleEmit.cycleClock 1 P+1)+2,
      Ticks (TM2.step (machine (none:DescriptorTupleLoad.Bank) hitRoute (.check) child)) n
        (cfg none (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase 1))))) (initialRank (K:=1) D).stk initC)
        (cfg none .done (Function.update (finalRank hitRoute D).stk outBank []) z.stk):=by
  intro D xs child initC z
  obtain ⟨m,hm,h⟩:=DescriptorHitLoop.encoded_hits P I marks y c i j a d k u pre hp hlen V xs idx wire hB
  let cs:=DescriptorTupleLoad.owners (DescriptorHitLoop.state I marks y c i j a d k u pre V idx wire) (DescriptorTupleLoop.wire (xs.map DescriptorHitLoop.tuple))
  have hwire:(finalRank hitRoute D).stk outBank=cs none:=hit_output R C N B hRad
  have hr:∀ i,0<D (hitRoute i):=by intro i;change 0<(fun j=>DescriptorRadixInit.dim R C N B (hitRoute j)) i;rw [hit_rad];exact hRad i
  have hu:∀ i,D (hitRoute i)≤U:=by intro i;change (fun j=>DescriptorRadixInit.dim R C N B (hitRoute j)) i≤U;rw [hit_rad];exact hU i
  change Ticks (TM2.step child) m ⟨some DescriptorTupleLoop.Phase.check,none,cs⟩ z at h
  obtain ⟨n,hn,ht⟩:=encoded (by decide : 0<1) (none:DescriptorTupleLoad.Bank) hitRoute D U hr hu DescriptorTupleLoop.Phase.check child cs z m hwire rfl rfl h
  have he:owners none (initialRank (K:=1) D).stk cs=owners none (initialRank (K:=1) D).stk initC:=by
    funext q;cases q with
    | inl _=>rfl
    | inr q=>rcases q with ⟨q,hq⟩;cases q with
      | none=>exact (hq rfl).elim
      | some q=>rfl
  rw [show cfg none (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase 1))))) (initialRank (K:=1) D).stk cs=cfg none (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase 1))))) (initialRank (K:=1) D).stk initC by unfold cfg;rw [he]] at ht
  exact ⟨n,by omega,ht⟩

theorem encoded_pairs {R C N B:ℕ} (P U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B) (V idx:ℕ) (wire:List Bool)
    (hRad:∀q,0<pairedRad R C q) (hU:∀q,pairedRad R C q≤U)
    (hB:DescriptorPairedLoop.bounds P I marks i j a d k u pre V (pairs R C hRad) idx wire):
    let D:=DescriptorRadixInit.dim R C N B
    let xs:=pairs R C hRad
    let child:=DescriptorTupleLoop.machine pairedMap paired_inj .paired (decide (0≤u.num))
    let initC:DescriptorTupleLoad.Bank→List Bool:=DescriptorTupleLoad.owners (DescriptorPairedLoop.state I marks i j a d k u pre V idx wire) []
    let z:DescriptorTupleLoop.Cfg 3:=DescriptorTupleLoop.cfg none (DescriptorPairedLoop.state I marks i j a d k u pre V (idx-xs.length) (DescriptorPairedLoop.emit I marks k u pre V xs idx wire)) []
    ∃ n≤rankPrice (by decide : 0<3) pairRoute D U+xs.length*(DescriptorTupleEmit.cycleClock 3 P+1)+2,
      Ticks (TM2.step (machine (none:DescriptorTupleLoad.Bank) pairRoute (.check) child)) n
        (cfg none (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase 3))))) (initialRank (K:=3) D).stk initC)
        (cfg none .done (Function.update (finalRank pairRoute D).stk outBank []) z.stk):=by
  intro D xs child initC z
  obtain ⟨m,hm,h⟩:=DescriptorPairedLoop.encoded_pairs P I marks i j a d k u pre hp hlen V xs idx wire hB
  let cs:=DescriptorTupleLoad.owners (DescriptorPairedLoop.state I marks i j a d k u pre V idx wire) (DescriptorTupleLoop.wire (xs.map DescriptorPairedLoop.tuple))
  have hwire:(finalRank pairRoute D).stk outBank=cs none:=pair_output R C N B hRad
  have hr:∀ i,0<D (pairRoute i):=by intro i;change 0<(fun j=>DescriptorRadixInit.dim R C N B (pairRoute j)) i;rw [pair_rad];exact hRad i
  have hu:∀ i,D (pairRoute i)≤U:=by intro i;change (fun j=>DescriptorRadixInit.dim R C N B (pairRoute j)) i≤U;rw [pair_rad];exact hU i
  change Ticks (TM2.step child) m ⟨some DescriptorTupleLoop.Phase.check,none,cs⟩ z at h
  obtain ⟨n,hn,ht⟩:=encoded (by decide : 0<3) (none:DescriptorTupleLoad.Bank) pairRoute D U hr hu DescriptorTupleLoop.Phase.check child cs z m hwire rfl rfl h
  have he:owners none (initialRank (K:=3) D).stk cs=owners none (initialRank (K:=3) D).stk initC:=by
    funext q;cases q with
    | inl _=>rfl
    | inr q=>rcases q with ⟨q,hq⟩;cases q with
      | none=>exact (hq rfl).elim
      | some q=>rfl
  rw [show cfg none (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase 3))))) (initialRank (K:=3) D).stk cs=cfg none (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase 3))))) (initialRank (K:=3) D).stk initC by unfold cfg;rw [he]] at ht
  exact ⟨n,by omega,ht⟩

theorem encoded_penalties {R C N B:ℕ} (P U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length≤B) (V idx:ℕ) (wire:List Bool)
    (hRad:∀q,0<penaltyRad R B N q) (hU:∀q,penaltyRad R B N q≤U)
    (hB:PenaltySourceState.bounds P I marks y c k common J pre V (penalties R B N hRad) idx wire):
    let D:=DescriptorRadixInit.dim R C N B
    let xs:=penalties R B N hRad
    let weights:=fun o=>(bits V (DescriptorWeight.mag common J o)).reverse
    let data:=CellMarkPenalty.table marks
    let child:=PenaltyTupleLoop.machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
    let initC:PenaltyTupleLoop.Bank→List Bool:=(PenaltyTupleLoop.cfg none (PenaltySourceState.state I marks y c k pre V idx wire) [] data weights).stk
    let z:=PenaltyTupleLoop.cfg none (PenaltySourceState.state I marks y c k pre V (idx-xs.length) (PenaltySourceState.emit I marks k common J pre V xs idx wire)) [] data weights
    ∃ n≤rankPrice (by decide : 0<5) penaltyRoute D U+xs.length*(PenaltySourceState.cycleClock P+1)+2,
      Ticks (TM2.step (machine PenaltyTupleLoop.streamBank penaltyRoute .check child)) n
        (cfg PenaltyTupleLoop.streamBank (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase 5))))) (initialRank (K:=5) D).stk initC)
        (cfg PenaltyTupleLoop.streamBank .done (Function.update (finalRank penaltyRoute D).stk outBank []) z.stk):=by
  intro D xs weights data child initC z
  obtain ⟨m,hm,h⟩:=PenaltySourceState.encoded_penalties P I marks y c k common J pre hp hlen V xs idx wire hB
  let cs:=(PenaltyTupleLoop.cfg none (PenaltySourceState.state I marks y c k pre V idx wire) (DescriptorTupleLoop.wire (xs.map penaltyTuple)) data weights).stk
  have hwire:(finalRank penaltyRoute D).stk outBank=cs PenaltyTupleLoop.streamBank:=penalty_output R C N B hRad
  have hr:∀ i,0<D (penaltyRoute i):=by intro i;change 0<(fun j=>DescriptorRadixInit.dim R C N B (penaltyRoute j)) i;rw [penalty_rad];exact hRad i
  have hu:∀ i,D (penaltyRoute i)≤U:=by intro i;change (fun j=>DescriptorRadixInit.dim R C N B (penaltyRoute j)) i≤U;rw [penalty_rad];exact hU i
  change Ticks (TM2.step child) m ⟨some PenaltyTupleLoop.Phase.check,none,cs⟩ z at h
  obtain ⟨n,hn,ht⟩:=encoded (by decide : 0<5) PenaltyTupleLoop.streamBank penaltyRoute D U hr hu PenaltyTupleLoop.Phase.check child cs z m hwire rfl rfl h
  have he:owners PenaltyTupleLoop.streamBank (initialRank (K:=5) D).stk cs=owners PenaltyTupleLoop.streamBank (initialRank (K:=5) D).stk initC:=by
    funext q;cases q with
    | inl _=>rfl
    | inr q=>
      rcases q with ⟨q,hq⟩
      cases q with
      | base b=>cases b with
        | none=>exact (hq rfl).elim
        | some q=>rfl
      | _=>rfl
  rw [show cfg PenaltyTupleLoop.streamBank (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase 5))))) (initialRank (K:=5) D).stk cs=cfg PenaltyTupleLoop.streamBank (.rank (.init (.copy (.run (LocalRouteCopy.firstPhase 5))))) (initialRank (K:=5) D).stk initC by unfold cfg;rw [he]] at ht
  exact ⟨n,by omega,ht⟩
end SharpSparseBases.Algorithm.Binary.DescriptorRankConsumer
