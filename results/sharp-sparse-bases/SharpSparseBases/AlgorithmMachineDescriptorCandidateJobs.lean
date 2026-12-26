module
public import SharpSparseBases.AlgorithmMachineDescriptorActualTerms
public import SharpSparseBases.AlgorithmMachineDescriptorFamilyStreamBounds
public import SharpSparseBases.AlgorithmMachineDescriptorPermutedDimensions
import Mathlib.Tactic

/-! Exact actual candidate job-stream order and absolute source indices
from the three physically enumerated descriptor families. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorActualTerms
open RawScoreLoop DescriptorIndexedJobs DescriptorCanonicalRanks
theorem penalty_emit_eq {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (k common:ℕ) (J:ℤ)
    (pre:List (ColumnToken B N)) (V:ℕ) (xs:List (PenaltyTuple R B N)) (idx:ℕ) (wire:List Bool):
    PenaltySourceState.emit I marks k common J pre V xs idx wire=
      emitRev (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) (penalty I marks k common) xs idx wire:=by
  induction xs generalizing idx wire with
  | nil=>rfl
  | cons p xs ih=>
    have he:PenaltySourceState.penaltyJob I marks p k common J pre V idx=
      sourceJob (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) (penalty I marks k common p) idx:=by
      unfold PenaltySourceState.penaltyJob penalty
      have h: (DescriptorWeight.weight .penalty (PenaltySourceState.flag marks p) common J:ℚ)=
        (if p.2.1<p.2.2.1 ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2) then -(common:ℚ) else 0):=by
        by_cases h:p.2.1.val<p.2.2.1.val ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2)
        · have hh:p.2.1<p.2.2.1 ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2):=h
          simp [PenaltySourceState.flag,DescriptorWeight.weight,hh]
        · have hh:¬(p.2.1<p.2.2.1 ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2)):=h
          simp [PenaltySourceState.flag,DescriptorWeight.weight,hh]
      rw [h]
    simp [PenaltySourceState.emit,emitRev,he,ih]
theorem hit_len (R:ℕ) (hR:∀q,0<DescriptorRanks.hitRad R q):(hits R hR).length=R:=by
  have h:=(hit_perm R hR).length_eq
  simpa [canonicalHits] using h
theorem pair_len (R C:ℕ) (hK:∀q,0<DescriptorRanks.pairedRad R C q):(pairs R C hK).length=C*R*R:=by
  have h:=(paired_perm R C hK).length_eq
  simpa [canonicalPairs,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_assoc] using h
theorem penalty_len (R B N:ℕ) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q):(penalties R B N hP).length=R*B*B*N*N:=by
  have h:=(penalty_perm R B N hP).length_eq
  simpa [canonicalPenalties,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_assoc] using h

theorem generated_jobs {N C R b:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R b N q) (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (pre:List (ColumnToken b N)) (V:ℕ):
    let ch:=common b g k I marks
    let J:=WeightedIntegerScore.Jnum b g k I marks
    let hs:=hits R hR
    let ps:=penalties R b N hP
    let ks:=pairs R C hK
    let wK:=DescriptorPairedLoop.emit I marks k (-(J:ℚ)) pre V ks (hs.length+ps.length+ks.length-1) [false]
    let wP:=PenaltySourceState.emit I marks k ch J pre V ps (hs.length+ps.length-1) wK
    let wH:=DescriptorHitLoop.emit I k (ch:ℚ) pre V hs (hs.length-1) wP
    wH=(sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports b N).drop pre.length) (terms g k I marks hR hP hK)).flatMap Job.wire++[false]:=by
  intro ch J hs ps ks wK wP wH
  unfold wH wP wK
  rw [hit_emit_eq,penalty_emit_eq,paired_emit_eq]
  rw [show hs.length-1=0+hs.length-1 by omega,emitRev_eq,emitRev_eq,emitRev_eq]
  unfold terms
  rw [sourceJobs_eq,append_eq,append_eq,List.flatMap_append,List.flatMap_append]
  simp [hs,ps,ks,ch,J,List.length_map,List.length_reverse,List.append_assoc]
  rfl
end SharpSparseBases.Algorithm.Binary.DescriptorActualTerms
