module
public import SharpSparseBases.AlgorithmMachineIntegerPrefixPolynomial
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic

/-! Explicit polynomial arithmetic and serialized-job dimension majorant
for all weighted source attempts in the small-alphabet branch. The
bound describes literal source jobs, not yet their complete producer. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedWidthMajorant

def scale (X:ℕ):ℕ:=RawArgmax.integerScalar X X X X X X
def X (h S:ℕ):ℕ:=(S+1)^(2*h)
def P_weighted (h S:ℕ):ℕ:=scale (X h S)

theorem scalar_le (R C N b g k U:ℕ)
    (hR:R≤U) (hC:C≤U) (hN:N≤U) (hb:b≤U) (hg:g≤U) (hk:k≤U):
    RawArgmax.integerScalar R C N b g k≤scale U:=by
  unfold scale RawArgmax.integerScalar PrefixSelect.integerCandidateWidth clearedWidth
    RawScoreLoop.integerWidth RawArgmax.termCount signedTermWidth Jmean_width Kmean_width
  gcongr

theorem width_le (R C N b g k:ℕ):
    PrefixSelect.integerCandidateWidth R C N b g k≤RawArgmax.integerScalar R C N b g k:=by
  unfold RawArgmax.integerScalar
  omega

theorem parameters_le (h S m globalN R C N b g k:ℕ)
    (hh:0<h) (hm:m≤S) (hsmall:globalN≤m^(2*h))
    (hR:R≤globalN) (hN:N≤globalN) (hC:C≤m)
    (hb:b≤C) (hg:g≤C) (hk:k≤b):
    RawArgmax.integerScalar R C N b g k≤P_weighted h S:=by
  have hx:globalN≤X h S:=hsmall.trans (Nat.pow_le_pow_left (by omega) _)
  have hs:S≤X h S:=by
    unfold X
    calc
      S≤S+1:=by omega
      _=(S+1)^1:=by simp
      _≤(S+1)^(2*h):=Nat.pow_le_pow_right (by omega) (by omega)
  exact scalar_le R C N b g k _ (hR.trans hx) (hC.trans (hm.trans hs)) (hN.trans hx)
    (hb.trans (hC.trans (hm.trans hs))) (hg.trans (hC.trans (hm.trans hs)))
    (hk.trans (hb.trans (hC.trans (hm.trans hs))))

theorem multiplicity_bound {A V:Type} [DecidableEq A] [Fintype A]
    [DecidableEq V] (E:A→Finset V) (v:ℕ)
    (h:∃ x,x∈dyadicClass E v):2^v≤Fintype.card A:=by
  obtain ⟨x,hx⟩:=h
  exact (dyadicClass_card_bounds E v hx).1.trans (Finset.card_le_univ _)

/-- The literal l/k threshold enumeration uses only residual-cardinality
bounds; a nonempty dyadic class supplies the multiplicity bound. -/
theorem source_attempt_width {C R N:ℕ} {Cell:Type} [DecidableEq Cell]
    (E:Fin C→Finset Cell) (v r l0 k0 h S globalN:ℕ)
    (hh:0<h) (hC:C≤S) (hsmall:globalN≤C^(2*h)) (hR:R≤globalN) (hN:N≤globalN)
    (hr:r≤C) (hl:l0∈List.range r)
    (hk:k0∈List.range (min (l0+1) r-1)) (hclass:∃ x,x∈dyadicClass E v):
    PrefixSelect.integerCandidateWidth R C N (l0+1) (2^v) (k0+2)≤P_weighted h S ∧
    RawArgmax.integerScalar R C N (l0+1) (2^v) (k0+2)≤P_weighted h S:=by
  have hmult:2^v≤C:=by simpa using multiplicity_bound E v hclass
  have hl':l0+1≤C:=by have h:=List.mem_range.mp hl;omega
  have hk':k0+2≤l0+1:=by
    have h:=List.mem_range.mp hk
    have hmin:=min_le_left (l0+1) r
    omega
  have h:=parameters_le h S C globalN R C N (l0+1) (2^v) (k0+2)
    hh hC hsmall hR hN le_rfl hl' hmult hk'
  exact ⟨(width_le _ _ _ _ _ _).trans h,h⟩

theorem dim_mono (j:RawScoreLoop.Job) (ds:List ℕ) {a b:ℕ}
    (h:j.DimBounds ds a) (hab:a≤b):j.DimBounds ds b:=by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩:=h
  exact ⟨ha.trans hab,hb.trans hab,hc.trans hab,hd.trans hab,he.trans hab,
    hf.trans hab,hg.trans hab,hh.trans hab,hi.trans hab⟩

theorem source_candidate_record {R C N b:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (x:ColumnToken b N)
    (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b)
    (P:ℕ) (hP:RawArgmax.integerScalar R C N b g k≤P) (hN' : N≤P):
    let ts:=WeightedIntegerScore.terms b g k I marks
    let V:=PrefixSelect.integerCandidateWidth R C N b g k
    let ds:=SelectedMultiplier.denominators ts
    let c:=RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken x
    c.DimBounds ds P P P ∧ c.wire.length≤RawArgmax.candidateWireBound P P P ∧
      (∀ j∈c.jobs,j.wire.length≤RawScoreLoop.packetLimit P+2) :=by
  intro ts V ds c
  have h:=RawArgmax.integerCandidate_dims hN g k I marks pre ss x hs hl
  change c.DimBounds ds (RawArgmax.termCount R C N b) (RawArgmax.integerScalar R C N b g k) N at h
  have hc:RawArgmax.termCount R C N b≤P:=by
    have h₁:RawArgmax.termCount R C N b≤RawArgmax.integerScalar R C N b g k:=by
      unfold RawArgmax.integerScalar;omega
    exact h₁.trans hP
  have hD:c.DimBounds ds P P P:=⟨h.1.trans hc,h.2.1.trans hN',fun j hj=>⟨dim_mono j ds (h.2.2 j hj).1 hP,(h.2.2 j hj).2⟩⟩
  refine ⟨hD,RawArgmax.candidate_wire_bound c P P P ds hD,?_⟩
  intro j hj
  have hp:=RawScoreLoop.packet_bound j ds P (hD.2.2 j hj).1 (hD.2.2 j hj).2
  unfold RawScoreLoop.Job.wire
  simp only [List.length_cons]
  omega

end SharpSparseBases.Algorithm.Binary.WeightedWidthMajorant
