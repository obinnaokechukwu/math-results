module
public import SharpSparseBases.AlgorithmMachineRawJobPolynomial
public import SharpSparseBases.AlgorithmMachinePrefixSelectSource
import Mathlib.Tactic

/-! Uniform polynomial majorant for actual raw prefix candidate
selection and physical prefix commit. Bound the literal candidate
stream dimensions, all source arithmetic widths, every raw score job
and ordinary compilation; the raw candidate stream producer remains
separate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax

def candidatePriceBound (v J s L:ℕ):ℕ:=J*RawScoreLoop.scalarJobPrice s+2+44*v+4*L+61
def candidateWireBound (J s L:ℕ):ℕ:=2*L+3+J*(RawScoreLoop.packetLimit s+2)
def Candidate.DimBounds (c:Candidate) (ds:List ℕ) (J s L:ℕ):Prop:=
  c.jobs.length≤J ∧ c.token.length≤L ∧ ∀ j∈c.jobs,j.DimBounds ds s ∧ j.Valid ds
theorem candidate_price_bound (c:Candidate) (v J s L:ℕ) (ds:List ℕ) (h:c.DimBounds ds J s L):
    headPrice v ds L c≤candidatePriceBound v J s L := by
  have he:=RawScoreLoop.uniform_price ds c.jobs s h.2.2
  have hj:=Nat.mul_le_mul_right (RawScoreLoop.scalarJobPrice s) h.1
  have hl:=h.2.1
  unfold headPrice candidatePriceBound
  omega
private theorem flatMap_bound {α β:Type} (xs:List α) (f:α→List β) (L:ℕ)
    (h:∀ x∈xs,(f x).length≤L):(xs.flatMap f).length≤xs.length*L:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hxs:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega
theorem candidate_wire_bound (c:Candidate) (J s L:ℕ) (ds:List ℕ) (h:c.DimBounds ds J s L):
    c.wire.length≤candidateWireBound J s L := by
  have he:=flatMap_bound c.jobs RawScoreLoop.Job.wire (RawScoreLoop.packetLimit s+2) (by
    intro j hj
    have h':=(h.2.2 j hj)
    have hp:=RawScoreLoop.packet_bound j ds s h'.1 h'.2
    unfold RawScoreLoop.Job.wire
    simp only [List.length_cons]
    omega)
  have hj:=Nat.mul_le_mul_right (RawScoreLoop.packetLimit s+2) h.1
  have hl:=h.2.1
  unfold Candidate.wire candidateWireBound
  simp only [List.length_cons,List.length_append,List.length_nil,FieldPacket.bitField_length,List.length_reverse]
  omega
theorem uniform_price (v J s L:ℕ) (ds:List ℕ) (cs:List Candidate)
    (h:∀ c∈cs,c.DimBounds ds J s L):
    price v ds L cs≤cs.length*candidatePriceBound v J s L+3 := by
  unfold price
  have he:(cs.map (headPrice v ds L)).sum≤cs.length*candidatePriceBound v J s L:=by
    induction cs with
    | nil=>simp
    | cons c cs ih=>
      have h₁:=candidate_price_bound c v J s L ds (h c (by simp))
      have h₂:=ih (fun c hc=>h c (by simp [hc]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  omega
theorem uniform_input (v J s L:ℕ) (ds:List ℕ) (cs:List Candidate)
    (h:∀ c∈cs,c.DimBounds ds J s L):
    inputLength v ds cs≤v+(ds.length*(2*v+2)+1)+cs.length*candidateWireBound J s L+1 := by
  have he:=flatMap_bound cs Candidate.wire (candidateWireBound J s L)
    (fun c hc=>candidate_wire_bound c J s L ds (h c hc))
  unfold inputLength wire
  rw [MultiplierProduct.wire_length]
  simp only [List.length_append,List.length_singleton]
  omega
def termCount (R C N b:ℕ):ℕ:=R*(1+b*b*N*N)+C*R*R
def sourceWidth (R C N b g k:ℕ):ℕ:=
  clearedWidth (termCount R C N b) (signedTermWidth R C N b g k) (b*(N+4)+1)+1
def sourceScalar (R C N b g k:ℕ):ℕ:=
  sourceWidth R C N b g k+ (k+2)+9*(N+1)+(2*k+2)+4+4*(k+1)^2+b+termCount R C N b

theorem sourceJob_dims {R C N b:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (hnum:pre.length+ss.length≤b):
    let ts:=signedTerms b g k I marks
    let V:=sourceWidth R C N b g k
    let ds:=SelectedMultiplier.denominators ts
    let S:=sourceScalar R C N b g k
    ∀ j∈RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V pre ss ts,j.DimBounds ds S := by
  intro ts V ds S j hj
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hj
  subst j
  let t:=ts[i]
  have ht:t∈ts:=List.getElem_mem _
  have hshape:=signedTerms_small g k I marks t ht
  have hcount:ts.length=termCount R C N b:=signedTerms_length g k I marks
  have hsum:t.caps.sum≤2*k+2:=by
    rcases hshape.1 with h|h <;> simp [h] <;> omega
  have hlen:t.caps.length≤4:=by rcases hshape.1 with h|h <;> simp [h]
  have hD:(degrees t.caps).length≤4*(k+1)^2:=by
    rw [degrees_length]
    rcases hshape.1 with h|h <;> rw [h] <;> simp <;> nlinarith
  have hF:(aggregate (sampleOf t.factors pre ss)).length≤b:=by rw [sampled_aggregate_length];exact hnum
  have hw:FactorLoop.commonWidth (aggregate (sampleOf t.factors pre ss)) (N+4) 0≤V:=by
    unfold FactorLoop.commonWidth
    simp only [sampled_aggregate_length,Nat.add_zero]
    have h:=Nat.mul_le_mul_right (N+4) hnum
    unfold V sourceWidth clearedWidth
    omega
  have hd:ds.length=termCount R C N b:=by
    simp only [ds,SelectedMultiplier.denominators,List.length_map,hcount]
  change (k+2)≤S ∧ FactorLoop.commonWidth (aggregate (sampleOf t.factors pre ss)) (N+4) 0≤S ∧
    V-FactorLoop.commonWidth (aggregate (sampleOf t.factors pre ss)) (N+4) 0≤S ∧
    9*(N+1)≤S ∧ t.caps.sum≤S ∧ t.caps.length≤S ∧ (degrees t.caps).length≤S ∧
    (aggregate (sampleOf t.factors pre ss)).length≤S ∧ ds.length≤S
  unfold S sourceScalar
  repeat constructor <;> omega
end SharpSparseBases.Algorithm.Binary.RawArgmax

namespace SharpSparseBases.Algorithm.Binary.RawArgmax
theorem sourceCandidate_dims {R C N b:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (x:ColumnToken b N)
    (hs:∀ s∈ss,s.length≤N) (hnum:pre.length+1+ss.length≤b):
    let ts:=signedTerms b g k I marks
    let V:=sourceWidth R C N b g k
    let ds:=SelectedMultiplier.denominators ts
    let S:=sourceScalar R C N b g k
    (sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken x).DimBounds
      ds (termCount R C N b) S N := by
  intro ts V ds S
  have hcount:ts.length=termCount R C N b:=signedTerms_length g k I marks
  have h₁:=sourceJob_dims g k I marks (pre++[x]) ss (by simpa using hnum)
  have h₂:=weighted_candidate_valid hN g k I marks pre ss PrefixSelect.rankToken x hs hnum
  dsimp only at h₂
  have hv:clearedWidth ts.length (signedTermWidth R C N b g k) (b*(N+4)+1)+1=V:=by
    rw [hcount];rfl
  rw [hv] at h₂
  refine ⟨?_,?_,?_⟩
  · change (RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V (pre++[x]) ss ts).length≤_
    simp [RawScoreLoop.sourceJobs,hcount]
  · exact by simp [sourceCandidate,PrefixSelect.rankToken]
  · intro j hj
    exact ⟨h₁ j hj,(h₂.1.1 j hj).1⟩

def priceLimit (v J s L K:ℕ):ℕ:=K*candidatePriceBound v J s L+3
def inputLimit (v J s L K D:ℕ):ℕ:=v+(D*(2*v+2)+1)+K*candidateWireBound J s L+1
def clockLimit (v J s L K D:ℕ):ℕ:=
  priceLimit v J s L K*(1+4*(2*(inputLimit v J s L K D+priceLimit v J s L K*4)+3))

theorem uniform_clock (v J s L K D:ℕ) (ds:List ℕ) (cs:List Candidate)
    (hc:∀ c∈cs,c.DimBounds ds J s L) (hK:cs.length≤K) (hD:ds.length≤D):
    clock v ds L cs≤clockLimit v J s L K D := by
  have hp:=uniform_price v J s L ds cs hc
  have hi:=uniform_input v J s L ds cs hc
  have hp':price v ds L cs≤priceLimit v J s L K:=by
    unfold priceLimit
    exact hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) _)
  have hi':inputLength v ds cs ≤ inputLimit v J s L K D:=by
    unfold inputLimit
    exact hi.trans (by gcongr)
  unfold clock clockLimit
  dsimp only
  gcongr
end SharpSparseBases.Algorithm.Binary.RawArgmax
