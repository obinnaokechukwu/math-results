module
public import SharpSparseBases.AlgorithmMachineTwoPrefixRepeatTape
public import SharpSparseBases.AlgorithmMachineTwoInitialTape

/-! Explicit uniform initial frame bound for the actual repeated H2
prefix controller, with all arithmetic and workspace inputs charged.
No abstract initial storage hypothesis remains for the source frame. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPrefixRepeat
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoCandidateCycle TwoPrefixReuseClock TwoPrefixRepeatClock TwoCountJobs TwoCompactClock
set_option synthInstance.maxSize 10000
set_option maxRecDepth 8000
theorem bitField_length (xs:List Bool):(CoeffLoad.bitField xs).length=2*xs.length+1:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [CoeffLoad.bitField,ih];omega
theorem selector_initial_length (V:ℕ):RawArgmax.inputLength V [1] []≤3*V+4:=by
  simp [RawArgmax.inputLength,MultiplierProduct.wire,RawArgmax.wire,bitField_length,bits_length]
  omega
theorem parked_bound (V:ℕ):Bounded (TwoPrefixStep.ready V) (3*V+4):=by
  intro j
  unfold TwoPrefixStep.ready TwoPrefixStep.parked
  split
  · simp
  · cases j with
    | argmax j=>exact (RawArgmax.input_bound V [1] [] j).trans (selector_initial_length V)
    | pre=>simp [PrefixSelect.input,PrefixCommit.owners,PrefixRankAppend.wire]
    | temp=>simp [PrefixSelect.input,PrefixCommit.owners]

def frameMax (X:ℕ):ℕ:=scratchMax X+Wmax X+3*word X+2*X+5
variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem source_frame_bound (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B q:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X)
    (hp:p+q≤B) (hk:k≤B+1) (g:CBank→List Bool) (hg:Bounded g (scratchMax X)):
    Bounded (start T k B q pre hR hr g).stk (frameMax X):=by
  let V:=TwoScoreSource.scaleWidth N B R r
  have hV:V≤word X:=TwoWidthMajorant.scale_le X N B R r hNX hBX hRX hrX
  have hpl:∀ j,occurrenceCount pre j+(q-1)≤B:=by
    intro j;have he:=occurrenceCount_le_prefix pre j;omega
  have hW:=TwoFrameBounds.candidate_frame_bound X T k B (q-1) pre hR hr hN hNX hBX hpl hk
  have hF:=frame_le (p:=p) X B V (q-1) hNX hRX hrX (by omega) hBX hV (by omega)
  have htmpl:∀ j:TwoCandidateRearm.Scratch,(template T k B (q-1) pre hR hr j).length≤Wmax X:=by
    intro j;exact (hW j.val).trans hF
  intro j
  cases j with
  | step j=>cases j with
    | inl j=>cases j with
      | core j=>cases j with
        | job j=>exact (hg j).trans (by unfold frameMax;omega)
        | template j=>exact (htmpl j).trans (by unfold frameMax;omega)
        | _=>simp [start,cfg,owners,source,TwoPrefixStep.owners,TwoCandidateCycle.owners,TwoCandidateRearm.owners]
      | _=>simp [start,cfg,owners,source,TwoPrefixStep.owners,TwoCandidateCycle.owners]
    | inr j=>exact (parked_bound V j).trans (by unfold frameMax;omega)
  | rankSeed=>simp [start,cfg,owners,frameMax];omega
  | remaining=>simp [start,cfg,owners,frameMax];omega
  | _=>simp [start,cfg,owners]

def ordinaryRepeatBound (S:ℕ):ℕ:=
  let X:=S^4
  TwoAllCandidates.tapeClock (X*roundMax X+2) (frameMax X)

theorem actual_repeat_source_one_tape (S:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B q:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B)
    (hNX:N≤S^4) (hRX:R≤S^4) (hrX:r≤S^4) (hBX:B≤S^4)
    (pre:Fin p→Fin N) (hp:p+q≤B)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B (q-1) pre hR hr).stk j)
    (hgB:Bounded g (scratchMax (S^4))):
    ∃ w:Fin q→Fin N,selectedCountWord (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) k q (occurrenceCount pre)=some w ∧
      ∃ z:Cfg,∃ z':TapeCfg Alphabet Phase Reg,∃ t≤ordinaryRepeatBound S,
      TrCfg z z' ∧ Ticks (TM1.step (tr machine)) t (packedTape (frameMax (S^4)) (start T k B q pre hR hr g)) z' ∧
      z.l=none ∧ z.var=none ∧
      z.stk (.step (.inl TwoPrefixStep.prefixTemplate))=PrefixRankAppend.wire (TwoColumnSource.ranks pre++TwoColumnSource.ranks w):=by
  let X:=S^4
  have hF:=source_frame_bound X T k B q pre hR hr hN hNX hRX hrX hBX hp hk g hgB
  obtain ⟨w,hw,z,z',t,ht,htr,hRun,hz,hv,hpre,_⟩:=actual_repeat_one_tape X T k B hR hr hN hk hJ hNX hRX hrX hBX q pre hp g hg hgB (frameMax X) hF
  refine ⟨w,hw,z,z',t,ht.trans ?_,htr,hRun,hz,hv,hpre⟩
  change TwoAllCandidates.tapeClock (q*roundMax X+2) (frameMax X)≤TwoAllCandidates.tapeClock (X*roundMax X+2) (frameMax X)
  have he:q*roundMax X+2≤X*roundMax X+2:=by gcongr;omega
  unfold TwoAllCandidates.tapeClock
  change (q*roundMax X+2)*(1+5*(2*(frameMax X+5*(q*roundMax X+2))+3))≤_
  exact Nat.mul_le_mul he (by omega)
end SharpSparseBases.Algorithm.Binary.TwoPrefixRepeat
