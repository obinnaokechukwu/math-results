module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialTerms
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialTerms
open DescriptorCanonicalRanks DescriptorIndexedJobs RawScoreLoop DescriptorDataBound
theorem j_job_bounds {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=initialWidth R C N B g k
    let common:=g*k
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let ip:=hs.length+ps.length-1
    let ih:=hs.length-1
    let wP:=PenaltySourceState.emit I marks k common 0 [] V ps ip [false]
    PenaltySourceState.bounds (P X) I marks y c k common 0 ([]:List (ColumnToken B N)) V ps ip [false] ∧
    DescriptorHitLoop.bounds (P X) I marks y c i j a d k (common:ℚ) [] V hs ih wP:=by
  intro V common hs ps ip ih wP
  let tsH:=hs.reverse.map (DescriptorActualTerms.hit (b:=B) I k common)
  let tsP:=ps.reverse.map (DescriptorActualTerms.penalty I marks k common)
  let ts:=jterms g k I marks hR hP
  let ds:=List.replicate ts.length 1
  let jobsH:=jobsFrom (k+2) (N+4) 0 (9*(N+1)) V [] (columnSupports B N) 0 tsH
  let jobsP:=jobsFrom (k+2) (N+4) 0 (9*(N+1)) V [] (columnSupports B N) hs.length tsP
  have hD:=DescriptorFamilies.context_dims R C N B g k X hRX hCX hNX hX
  obtain ⟨hcount,hJobs⟩:=initial_perm_dims g k I marks false ts (j_perm g k I marks hR hP) X hX
  change ts.length≤X at hcount
  have hL:ts.length=hs.length+ps.length:=by simp [ts,jterms,hs,ps]
  rw [hL] at hcount
  change ∀ j∈sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] (columnSupports B N) ts,j.DimBounds ds X ∧ j.Valid ds at hJobs
  have he:sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] (columnSupports B N) ts=jobsH++jobsP:=by
    rw [sourceJobs_eq]
    change jobsFrom (k+2) (N+4) 0 (9*(N+1)) V [] (columnSupports B N) 0 (tsH++tsP)=_
    rw [append_eq]
    simp [jobsH,jobsP,tsH]
  rw [he] at hJobs
  have hH:∀ j∈jobsH,j.DimBounds ds X ∧ j.Valid ds:=fun j h=>hJobs j (List.mem_append_left _ h)
  have hP':∀ j∈jobsP,j.DimBounds ds X ∧ j.Valid ds:=fun j h=>hJobs j (List.mem_append_right _ h)
  have lP:jobsP.length=ps.length:=by simp [jobsP,length_eq,tsP]
  have pw:wP=jobsP.flatMap Job.wire++[false]:=by unfold wP;rw [DescriptorActualTerms.penalty_emit_eq,emitRev_eq];rfl
  have lenP:=DescriptorFamilies.wires_bound X ds jobsP hP';rw [lP] at lenP
  have hPwire:[false].length+ps.length*(packetLimit X+2)≤streamP X:=by
    unfold streamP;simp only [List.length_cons,List.length_nil,Nat.zero_add]
    have h:=Nat.mul_le_mul_right (packetLimit X+2) (show ps.length≤X by omega)
    omega
  have hHwire:wP.length+hs.length*(packetLimit X+2)≤streamP X:=by
    rw [pw,List.length_append];unfold streamP
    have h:=Nat.mul_le_mul_right (packetLimit X+2) hcount
    rw [Nat.add_mul] at h;simp at *;omega
  have pEq:(ps.reverse.map (fun x=>pairScoreTerm (I x.1) k (DescriptorWeight.weight .penalty (PenaltySourceState.flag marks x) common 0:ℤ)
      x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))=tsP:=by
    unfold tsP;apply List.map_congr_left;intro p _;exact DescriptorFamilies.penalty_term I marks k common 0 p
  constructor
  · apply penalty_stream_bounds X I marks y c k common 0 [] V hs.length ps [false] ds hD (by simp) hcount hPwire
    rw [pEq];exact hP'
  · have h:=hit_stream_bounds X I marks y c i j a d k (common:ℚ) [] V 0 hs wP ds hD (by simp) (by omega) hHwire hH
    simpa [ih] using h
theorem k_job_bounds {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=initialWidth R C N B g k
    let ks:=pairs R C hK
    DescriptorPairedLoop.bounds (P X) I marks i j a d k 1 ([]:List (ColumnToken B N)) V ks (ks.length-1) [false]:=by
  intro V ks
  let ts:=kterms (B:=B) k I marks hK
  let ds:=List.replicate ts.length 1
  have hD:=DescriptorFamilies.context_dims R C N B g k X hRX hCX hNX hX
  obtain ⟨hcount,hJobs⟩:=initial_perm_dims g k I marks true ts (k_perm k I marks hK) X hX
  have hL:ts.length=ks.length:=by simp [ts,kterms,ks]
  change ts.length≤X at hcount;rw [hL] at hcount
  change ∀ j∈sourceJobs (k+2) (N+4) 0 (9*(N+1)) V [] (columnSupports B N) ts,j.DimBounds ds X ∧ j.Valid ds at hJobs
  rw [sourceJobs_eq] at hJobs
  have hwire:[false].length+ks.length*(packetLimit X+2)≤streamP X:=by
    unfold streamP;simp only [List.length_cons,List.length_nil,Nat.zero_add]
    have h:=Nat.mul_le_mul_right (packetLimit X+2) hcount;omega
  have hp:DescriptorActualTerms.paired (b:=B) I marks k (-1)=(fun x=>pairedScoreTerm (I x.2.1) (WeightedGreedy.markColumns (I x.2.1) (marks x.2.1) x.1) (I x.2.2) (WeightedGreedy.markColumns (I x.2.2) (marks x.2.2) x.1) k 1):=by
    funext x;simp [DescriptorActualTerms.paired]
  have h:=paired_stream_bounds X I marks i j a d k 1 [] V 0 ks [false] ds hD (by simp) (by omega) hwire (by
    simpa [ts,kterms,hp,ks] using hJobs)
  simpa using h

theorem j_wire {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (g k V:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q):
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let wP:=PenaltySourceState.emit I marks k (g*k) 0 [] V ps (hs.length+ps.length-1) [false]
    DescriptorHitLoop.emit I k ((g*k:ℕ):ℚ) ([]:List (ColumnToken B N)) V hs (hs.length-1) wP=
      (sourceJobs (k+2) (N+4) 0 (9*(N+1)) V ([]:List (ColumnToken B N)) (columnSupports B N) (jterms g k I marks hR hP)).flatMap Job.wire++[false]:=by
  intro hs ps wP
  unfold wP
  rw [hit_emit_eq,DescriptorActualTerms.penalty_emit_eq]
  rw [show hs.length-1=0+hs.length-1 by omega,emitRev_eq,emitRev_eq,sourceJobs_eq]
  unfold jterms
  rw [append_eq,List.flatMap_append,List.append_assoc]
  have hh:DescriptorActualTerms.hit (b:=B) I k (g*k)=(fun x=>hitScoreTerm (I x) k ((g:ℚ)*k)):=by funext x;simp [DescriptorActualTerms.hit]
  simp [hs,ps,hh]
theorem k_wire {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (k V:ℕ)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):
    let ks:=pairs R C hK
    DescriptorPairedLoop.emit I marks k 1 ([]:List (ColumnToken B N)) V ks (ks.length-1) [false]=
      (sourceJobs (k+2) (N+4) 0 (9*(N+1)) V ([]:List (ColumnToken B N)) (columnSupports B N) (kterms k I marks hK)).flatMap Job.wire++[false]:=by
  intro ks
  rw [paired_emit_eq,show ks.length-1=0+ks.length-1 by omega,emitRev_eq,sourceJobs_eq]
  have hp:DescriptorActualTerms.paired (b:=B) I marks k (-1)=(fun x=>pairedScoreTerm (I x.2.1) (WeightedGreedy.markColumns (I x.2.1) (marks x.2.1) x.1) (I x.2.2) (WeightedGreedy.markColumns (I x.2.2) (marks x.2.2) x.1) k 1):=by
    funext x;simp [DescriptorActualTerms.paired]
  simp [kterms,hp,ks]
end SharpSparseBases.Algorithm.Binary.DescriptorInitialTerms
