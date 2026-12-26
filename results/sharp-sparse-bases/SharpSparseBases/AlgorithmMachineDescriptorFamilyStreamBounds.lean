module
public import SharpSparseBases.AlgorithmMachineDescriptorFamilyBounds
public import SharpSparseBases.AlgorithmMachineDescriptorIndexedJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorDataBound
open RawScoreLoop DescriptorIndexedJobs
theorem hit_stream_bounds {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N))
    (V off:ℕ) (xs:List (Fin R)) (wire:List Bool) (ds:List ℕ)
    (hD:Dims R C N B k V X) (hlen:pre.length≤B) (hcount:off+xs.length≤X)
    (hw:wire.length+xs.length*(packetLimit X+2)≤streamP X)
    (hjobs:∀ j∈jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) off
      (xs.reverse.map (fun x=>hitScoreTerm (I x) k u)),j.DimBounds ds X ∧ j.Valid ds):
    DescriptorHitLoop.bounds (P X) I marks y c i j a d k u pre V xs (off+xs.length-1) wire:=by
  induction xs generalizing wire with
  | nil=>trivial
  | cons x xs ih=>
    have hcount':off+xs.length≤X:=by simp at hcount;omega
    have he:off+(x::xs).length-1=off+xs.length:=by simp
    rw [he]
    simp only [List.reverse_cons,List.map_append,List.map_singleton,append_eq] at hjobs
    let job:=DescriptorHitLoop.hitJob I x k u pre V (off+xs.length)
    have hjob:job.DimBounds ds X ∧ job.Valid ds:=hjobs job (by
      apply List.mem_append_right
      simp [jobsFrom,List.length_reverse,List.length_map,job,DescriptorHitLoop.hitJob])
    have hrest:∀ j∈jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) off
      (xs.reverse.map (fun x=>hitScoreTerm (I x) k u)),j.DimBounds ds X ∧ j.Valid ds:=fun j hj=>hjobs j (List.mem_append_left _ hj)
    have htail:(DescriptorTupleLoop.wire (xs.map DescriptorHitLoop.tuple)).length≤contextP X:=by
      apply tuple_stream_bound _ X (by decide) (by simp;omega)
      intro t ht q;obtain ⟨z,_,rfl⟩:=List.mem_map.mp ht
      fin_cases q
      exact z.isLt.le.trans hD.1
    have hwire:wire.length≤streamP X:=by omega
    have hnew: (job.wire++wire).length+xs.length*(packetLimit X+2)≤streamP X:=by
      have hp:=packet_bound job ds X hjob.1 hjob.2
      have hlen':job.wire.length≤packetLimit X+2:=by unfold Job.wire;simp only [List.length_cons];omega
      simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at hw ⊢
      omega
    have hX:X≤P X:= (X_le_context X).trans (by unfold P;omega)
    refine ⟨x.isLt.le.trans (hD.1.trans hX),hit_bound X I marks y c i j a d k u pre V (off+xs.length) x wire _ ds hD hlen hcount' hjob.1 hjob.2 hwire htail,?_⟩
    exact ih (job.wire++wire) hcount' hnew hrest
theorem paired_stream_bounds {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (k:ℕ) (u:ℚ) (pre:List (ColumnToken B N))
    (V off:ℕ) (xs:List (DescriptorPairedLoop.Triple R C)) (wire:List Bool) (ds:List ℕ)
    (hD:Dims R C N B k V X) (hlen:pre.length≤B) (hcount:off+xs.length≤X)
    (hw:wire.length+xs.length*(packetLimit X+2)≤streamP X)
    (hjobs:∀ j∈jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) off
      (xs.reverse.map (fun x=>pairedScoreTerm (I x.2.1) (WeightedGreedy.markColumns (I x.2.1) (marks x.2.1) x.1) (I x.2.2) (WeightedGreedy.markColumns (I x.2.2) (marks x.2.2) x.1) k u)),j.DimBounds ds X ∧ j.Valid ds):
    DescriptorPairedLoop.bounds (P X) I marks i j a d k u pre V xs (off+xs.length-1) wire:=by
  induction xs generalizing wire with
  | nil=>trivial
  | cons x xs ih=>
    have hcount':off+xs.length≤X:=by simp at hcount;omega
    have he:off+(x::xs).length-1=off+xs.length:=by simp
    rw [he]
    simp only [List.reverse_cons,List.map_append,List.map_singleton,append_eq] at hjobs
    let job:=DescriptorPairedLoop.pairJob I marks x k u pre V (off+xs.length)
    have hjob:job.DimBounds ds X ∧ job.Valid ds:=hjobs job (by
      apply List.mem_append_right
      simp [jobsFrom,List.length_reverse,List.length_map,job,DescriptorPairedLoop.pairJob])
    have hrest:∀ j∈jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) off
      (xs.reverse.map (fun x=>pairedScoreTerm (I x.2.1) (WeightedGreedy.markColumns (I x.2.1) (marks x.2.1) x.1) (I x.2.2) (WeightedGreedy.markColumns (I x.2.2) (marks x.2.2) x.1) k u)),j.DimBounds ds X ∧ j.Valid ds:=fun j hj=>hjobs j (List.mem_append_left _ hj)
    have htail:(DescriptorTupleLoop.wire (xs.map DescriptorPairedLoop.tuple)).length≤contextP X:=by
      apply tuple_stream_bound _ X (by decide) (by simp;omega)
      intro t ht q;obtain ⟨z,_,rfl⟩:=List.mem_map.mp ht
      fin_cases q <;> first | exact z.1.isLt.le.trans hD.2.1 | exact z.2.1.isLt.le.trans hD.1 | exact z.2.2.isLt.le.trans hD.1
    have hwire:wire.length≤streamP X:=by omega
    have hnew: (job.wire++wire).length+xs.length*(packetLimit X+2)≤streamP X:=by
      have hp:=packet_bound job ds X hjob.1 hjob.2
      have hlen':job.wire.length≤packetLimit X+2:=by unfold Job.wire;simp only [List.length_cons];omega
      simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at hw ⊢
      omega
    have hX:X≤P X:= (X_le_context X).trans (by unfold P;omega)
    refine ⟨(by intro q;fin_cases q <;> first | exact x.1.isLt.le.trans (hD.2.1.trans hX) | exact x.2.1.isLt.le.trans (hD.1.trans hX) | exact x.2.2.isLt.le.trans (hD.1.trans hX)),paired_bound X I marks i j a d k u pre V (off+xs.length) x wire _ ds hD hlen hcount' hjob.1 hjob.2 hwire htail,?_⟩
    exact ih (job.wire++wire) hcount' hnew hrest
theorem penalty_stream_bounds {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N))
    (V off:ℕ) (xs:List (DescriptorCanonicalRanks.PenaltyTuple R B N)) (wire:List Bool) (ds:List ℕ)
    (hD:Dims R C N B k V X) (hlen:pre.length≤B) (hcount:off+xs.length≤X)
    (hw:wire.length+xs.length*(packetLimit X+2)≤streamP X)
    (hjobs:∀ j∈jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) off
      (xs.reverse.map (fun x=>pairScoreTerm (I x.1) k (DescriptorWeight.weight .penalty (PenaltySourceState.flag marks x) common J:ℤ) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)),j.DimBounds ds X ∧ j.Valid ds):
    PenaltySourceState.bounds (P X) I marks y c k common J pre V xs (off+xs.length-1) wire:=by
  induction xs generalizing wire with
  | nil=>trivial
  | cons x xs ih=>
    have hcount':off+xs.length≤X:=by simp at hcount;omega
    have he:off+(x::xs).length-1=off+xs.length:=by simp
    rw [he]
    simp only [List.reverse_cons,List.map_append,List.map_singleton,append_eq] at hjobs
    let job:=PenaltySourceState.penaltyJob I marks x k common J pre V (off+xs.length)
    have hjob:job.DimBounds ds X ∧ job.Valid ds:=hjobs job (by
      apply List.mem_append_right
      simp [jobsFrom,List.length_reverse,List.length_map,job,PenaltySourceState.penaltyJob])
    have hrest:∀ j∈jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) off
      (xs.reverse.map (fun x=>pairScoreTerm (I x.1) k (DescriptorWeight.weight .penalty (PenaltySourceState.flag marks x) common J:ℤ) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)),j.DimBounds ds X ∧ j.Valid ds:=fun j hj=>hjobs j (List.mem_append_left _ hj)
    have htail:(DescriptorTupleLoop.wire (xs.map DescriptorCanonicalRanks.penaltyTuple)).length≤contextP X:=by
      apply tuple_stream_bound _ X (by decide) (by simp;omega)
      intro t ht q;obtain ⟨z,_,rfl⟩:=List.mem_map.mp ht
      fin_cases q <;> first | exact z.1.isLt.le.trans hD.1 | exact z.2.1.isLt.le.trans hD.2.2.2.1 | exact z.2.2.1.isLt.le.trans hD.2.2.2.1 | exact z.2.2.2.1.isLt.le.trans hD.2.2.1 | exact z.2.2.2.2.isLt.le.trans hD.2.2.1
    have hwire:wire.length≤streamP X:=by omega
    have hnew: (job.wire++wire).length+xs.length*(packetLimit X+2)≤streamP X:=by
      have hp:=packet_bound job ds X hjob.1 hjob.2
      have hlen':job.wire.length≤packetLimit X+2:=by unfold Job.wire;simp only [List.length_cons];omega
      simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at hw ⊢
      omega
    refine ⟨penalty_bound X I marks y c k common J pre V (off+xs.length) x wire _ ds hD hlen hcount' hjob.1 hjob.2 hwire htail,?_⟩
    exact ih (job.wire++wire) hcount' hnew hrest
end SharpSparseBases.Algorithm.Binary.DescriptorDataBound
