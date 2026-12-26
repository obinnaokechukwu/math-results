module
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesComplete
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open DescriptorCanonicalRanks DescriptorIndexedJobs RawScoreLoop DescriptorDataBound
theorem wires_bound (X:ℕ) (ds:List ℕ) (js:List Job)
    (hJobs:∀ j∈js,j.DimBounds ds X ∧ j.Valid ds):
    (js.flatMap Job.wire).length≤js.length*(packetLimit X+2):=by
  induction js with
  | nil=>simp
  | cons j js ih=>
    have hj:=hJobs j (by simp)
    have hp:=packet_bound j ds X hj.1 hj.2
    have hlen:j.wire.length≤packetLimit X+2:=by unfold Job.wire;simp only [List.length_cons];omega
    have hrest:=ih (fun j hj=>hJobs j (List.mem_cons_of_mem _ hj))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem penalty_term {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) (k common:ℕ) (J:ℤ)
    (p:PenaltyTuple R B N):
    pairScoreTerm (I p.1) k (DescriptorWeight.weight .penalty (PenaltySourceState.flag marks p) common J:ℤ)
      p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2=DescriptorActualTerms.penalty I marks k common p:=by
  unfold DescriptorActualTerms.penalty
  have h: (DescriptorWeight.weight .penalty (PenaltySourceState.flag marks p) common J:ℚ)=
        (if p.2.1<p.2.2.1 ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2) then -(common:ℚ) else 0):=by
    by_cases h:p.2.1.val<p.2.2.1.val ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2)
    · have hh:p.2.1<p.2.2.1 ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2):=h
      simp [PenaltySourceState.flag,DescriptorWeight.weight,hh]
    · have hh:¬(p.2.1<p.2.2.1 ∧ ¬Disjoint (marks p.1 p.2.2.2.1) (marks p.1 p.2.2.2.2)):=h
      simp [PenaltySourceState.flag,DescriptorWeight.weight,hh]
  rw [h]
theorem bounds_from_jobs {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (pre:List (ColumnToken B N)) (V:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q) (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (ds:List ℕ) (hD:Dims R C N B k V X) (hlen:pre.length≤B)
    (hcount:(DescriptorActualTerms.terms g k I marks hR hP hK).length≤X)
    (hJobs:∀ j∈sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length)
      (DescriptorActualTerms.terms g k I marks hR hP hK),j.DimBounds ds X ∧ j.Valid ds):
    let common:=DescriptorActualTerms.common B g k I marks
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let hs:=hits R hR
    let ps:=penalties R B N hP
    let ks:=pairs R C hK
    let ix:=hs.length+ps.length+ks.length-1
    let ip:=hs.length+ps.length-1
    let ih:=hs.length-1
    let wK:=DescriptorPairedLoop.emit I marks k (-(J:ℚ)) pre V ks ix [false]
    let wP:=PenaltySourceState.emit I marks k common J pre V ps ip wK
    DescriptorPairedLoop.bounds (P X) I marks i j a d k (-(J:ℚ)) pre V ks ix [false] ∧
    PenaltySourceState.bounds (P X) I marks y c k common J pre V ps ip wK ∧
    DescriptorHitLoop.bounds (P X) I marks y c i j a d k (common:ℚ) pre V hs ih wP:=by
  intro common J hs ps ks ix ip ih wK wP
  let tsH:=hs.reverse.map (DescriptorActualTerms.hit (b:=B) I k common)
  let tsP:=ps.reverse.map (DescriptorActualTerms.penalty I marks k common)
  let tsK:=ks.reverse.map (DescriptorActualTerms.paired (b:=B) I marks k J)
  let jobsH:=jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) 0 tsH
  let jobsP:=jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) hs.length tsP
  let jobsK:=jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) (hs.length+ps.length) tsK
  have hL:(DescriptorActualTerms.terms g k I marks hR hP hK).length=hs.length+ps.length+ks.length:=by simp [DescriptorActualTerms.terms,hs,ps,ks,Nat.add_assoc]
  rw [hL] at hcount
  have he:sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length)
       (DescriptorActualTerms.terms g k I marks hR hP hK)=jobsH++jobsP++jobsK:=by
    rw [sourceJobs_eq]
    change jobsFrom (k+2) (N+4) 0 (9*(N+1)) V pre ((columnSupports B N).drop pre.length) 0 ((tsH++tsP)++tsK)=_
    rw [append_eq,append_eq]
    simp [jobsH,jobsP,jobsK,tsH,tsP,List.length_reverse,List.length_map]
  rw [he] at hJobs
  have hH:∀ j∈jobsH,j.DimBounds ds X ∧ j.Valid ds:=fun j h=>hJobs j (List.mem_append_left _ (List.mem_append_left _ h))
  have hP':∀ j∈jobsP,j.DimBounds ds X ∧ j.Valid ds:=fun j h=>hJobs j (List.mem_append_left _ (List.mem_append_right _ h))
  have hK':∀ j∈jobsK,j.DimBounds ds X ∧ j.Valid ds:=fun j h=>hJobs j (List.mem_append_right _ h)
  have lH:jobsH.length=hs.length:=by simp [jobsH,length_eq,tsH]
  have lP:jobsP.length=ps.length:=by simp [jobsP,length_eq,tsP]
  have lK:jobsK.length=ks.length:=by simp [jobsK,length_eq,tsK]
  have kw:wK=jobsK.flatMap Job.wire++[false]:=by
    unfold wK
    rw [paired_emit_eq,emitRev_eq]
    rfl
  have pw:wP=jobsP.flatMap Job.wire++wK:=by
    unfold wP
    rw [DescriptorActualTerms.penalty_emit_eq,emitRev_eq]
  have lenK:=wires_bound X ds jobsK hK'
  rw [lK] at lenK
  have lenP:=wires_bound X ds jobsP hP'
  rw [lP] at lenP
  have hKwire:[false].length+ks.length*(packetLimit X+2)≤streamP X:=by
    unfold streamP; simp only [List.length_cons,List.length_nil,Nat.zero_add]
    have h:=Nat.mul_le_mul_right (packetLimit X+2) (show ks.length≤X by omega)
    omega
  have hPwire:wK.length+ps.length*(packetLimit X+2)≤streamP X:=by
    rw [kw,List.length_append];unfold streamP
    have h:=Nat.mul_le_mul_right (packetLimit X+2) (show ks.length+ps.length≤X by omega)
    rw [Nat.add_mul] at h; simp at *;omega
  have hHwire:wP.length+hs.length*(packetLimit X+2)≤streamP X:=by
    rw [pw,kw,List.length_append,List.length_append];unfold streamP
    have h:=Nat.mul_le_mul_right (packetLimit X+2) hcount
    rw [Nat.add_mul,Nat.add_mul] at h;simp at *;omega
  have pEq:(ps.reverse.map (fun x=>pairScoreTerm (I x.1) k (DescriptorWeight.weight .penalty (PenaltySourceState.flag marks x) common J:ℤ)
      x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))=tsP:=by
    unfold tsP
    apply List.map_congr_left
    intro p _
    exact penalty_term I marks k common J p
  refine ⟨paired_stream_bounds X I marks i j a d k (-(J:ℚ)) pre V (hs.length+ps.length) ks [false] ds hD hlen hcount hKwire hK',?_,?_⟩
  · apply penalty_stream_bounds X I marks y c k common J pre V hs.length ps wK ds hD hlen (by omega) hPwire
    rw [pEq];exact hP'
  · have h:=hit_stream_bounds X I marks y c i j a d k (common:ℚ) pre V 0 hs wP ds hD hlen (by omega) hHwire hH
    simpa [ih] using h
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
