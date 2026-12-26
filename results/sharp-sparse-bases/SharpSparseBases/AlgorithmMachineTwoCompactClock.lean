module
public import SharpSparseBases.AlgorithmMachineTwoFrameBounds
public import SharpSparseBases.AlgorithmMachineTwoAllTape

/-! Explicit uniform elementary polynomial in the original compact
input size for actual H2 candidate generation. No input frame bound
is an external hypothesis: the literal source frame has the proved
bound, and the ordinary tape overhead is visibly polynomial. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCompactClock
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoAllCandidates TwoAllClock TwoBothClock TwoFrameBounds
open TwoCandidateCycle
variable {N R r p:ℕ} {Z:Fin 0→Type}

def word (X:ℕ):ℕ:=TwoWidthMajorant.base X
def tableLen (X:ℕ):ℕ:=X*(2*(X*(X+2)+1)+3)+1
def preLen (X:ℕ):ℕ:=X*(X+2)+1
def Wmax (X:ℕ):ℕ:=
  srcBound X X X (word X)+word X+X+2+tableLen X+3*X+
  RawScoreLoop.fieldLimit (word X+word X)+word X+4
def Jmax (X:ℕ):ℕ:=
  TwoLoopSourceClock.jobBound X X (X+1) (word X) X (tableLen X) (preLen X+X+2)
    (RawScoreLoop.packetLimit (word X+word X))

theorem field_mono (s t:ℕ) (h:s≤t):RawScoreLoop.fieldLimit s≤RawScoreLoop.fieldLimit t:=by
  unfold RawScoreLoop.fieldLimit CompactFactor.factorsBound CompactFactor.factorRecordBound CompactBounds.factorLen CompactBounds.monomialLen CompactBounds.degreeLen
  gcongr

theorem frame_le (X B V l:ℕ) (hN:N≤X) (hR:R≤X) (hr:r≤X) (hp:p≤X) (hB:B≤X) (hV:V≤word X) (hl:l≤X):
    frameSize X N R r p B V l≤Wmax X:=by
  have hw:TwoCountJobs.width N B≤word X:=by
    have h:=TwoWidthMajorant.coefficient_le X N B hN hB
    unfold word TwoWidthMajorant.base;omega
  have hh:=field_mono (TwoWidthMajorant.base X+V) (word X+word X) (by unfold word at *;omega)
  unfold frameSize Wmax srcBound tableLen
  rw [show 3*X=X+X+X by omega]
  simp only [Nat.add_assoc]
  gcongr

theorem job_mono (N r p w l tl pl P N' r' p' w' l' tl' pl' P':ℕ)
    (hN:N≤N') (hr:r≤r') (hp:p≤p') (hw:w≤w') (hl:l≤l') (hT:tl≤tl') (hP:pl≤pl') (hpack:P≤P'):
    TwoLoopSourceClock.jobBound N r p w l tl pl P≤TwoLoopSourceClock.jobBound N' r' p' w' l' tl' pl' P':=by
  unfold TwoLoopSourceClock.jobBound TwoSourceClock.rowBound TwoFactorRowsBounds.onePoly
    TwoFactorRowsBounds.iterationPoly CompactBounds.factorLen CompactBounds.monomialLen CompactBounds.degreeLen
  gcongr

theorem JU_le (X B V l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hN:N≤X) (hR:R≤X) (hr:r≤X) (hp:p≤X) (hB:B≤X) (hV:V≤word X) (hl:l≤X):
    JU X B V l T pre≤Jmax X:=by
  have hw:TwoCountJobs.width N B≤word X:=by
    have h:=TwoWidthMajorant.coefficient_le X N B hN hB
    unfold word TwoWidthMajorant.base;omega
  have ht: (TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length≤tableLen X:=
    (table_len T).trans (by unfold tableLen;gcongr)
  have hpre:(TwoTableJob.prefixWire pre).length≤preLen X:=(rank_len pre).trans (by unfold preLen;gcongr)
  have hfield:=field_mono (TwoWidthMajorant.base X+V) (word X+word X) (by unfold word at *;omega)
  unfold JU Jmax
  apply job_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN hr (by omega) hw hl ht (by omega)
  unfold RawScoreLoop.packetLimit;gcongr

def allBound (X:ℕ):ℕ:=
  let V:=word X
  let W:=Wmax X
  let J:=Jmax X
  let b:=X^3
  let W2:=W+X+2+5*(4*V+6)
  let W3:=W2+b*5*J
  let U:=X+1
  let g:=4*V+6+(b*TwoLoopClock.oneBound TwoFrameRearm.D (W3+b*5*J) U J+1)*2+1+1
  let A:=W+X+2+5*g
  let cycle:=TwoCandidateRearm.D*(A+1)+1+TwoCandidateRearm.D*(2*W+4)+1+1+
    (4*X+6)+(2*preLen X+X+9)+g+(2*TwoWidthMajorant.candidateMajorant X V+X+7)+1
  X*(cycle+1)+2

theorem c_le (pair:Bool) (hR:0<R) (hr:0<r) (X:ℕ) (hRX:R≤X) (hrX:r≤X):c pair R r≤X^3:=by
  change TwoTableLoopSource.count pair R r≤X^3
  cases pair
  · rw [TwoTableLoopSource.count_first hR hr]
    have h:=Nat.mul_le_mul hRX hrX
    have hX:1≤X:=by omega
    have h' := Nat.mul_le_mul_left (X*X) hX
    nlinarith
  · rw [TwoTableLoopSource.count_pair hR hr]
    have h1:=Nat.mul_le_mul hRX hRX
    have h2:=Nat.mul_le_mul h1 hrX
    nlinarith

theorem generator_le (X B V l W:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:N≤X) (hRX:R≤X) (hrX:r≤X) (hp:p≤X) (hB:B≤X) (hV:V≤word X) (hl:l≤X) (hW:W≤Wmax X):
    let v:=word X
    let w:=Wmax X
    let j:=Jmax X
    let b:=X^3
    let w2:=w+X+2+5*(4*v+6)
    let w3:=w2+b*5*j
    G X B V l W T pre≤4*v+6+(b*TwoLoopClock.oneBound TwoFrameRearm.D (w3+b*5*j) (X+1) j+1)*2+1+1:=by
  intro v w j b w2 w3
  have hJ:=JU_le X B V l T pre hN hRX hrX hp hB hV hl
  have hcount1:=c_le true hR hr X hRX hrX
  have hcount2:=c_le false hR hr X hRX hrX
  have hU:max R r+1≤X+1:=by omega
  have h1:W+N+2+5*(4*V+6)≤w2:=by unfold w2 w v;omega
  have h2:branchFinal true R r (W+N+2+5*(4*V+6)) (JU X B V l T pre)≤w3:=by
    unfold branchFinal w3
    have h:=Nat.mul_le_mul (Nat.mul_le_mul_right 5 hcount1) hJ
    change _≤b*5*j at h
    omega
  unfold G TwoCandidateClock.generatorClock bothClock
  have hbranch1:branchClock true R r (W+N+2+5*(4*V+6)) (JU X B V l T pre)≤
      b*TwoLoopClock.oneBound TwoFrameRearm.D (w3+b*5*j) (X+1) j+1:=by
    unfold branchClock TwoLoopClock.oneBound
    have h:=Nat.mul_le_mul (Nat.mul_le_mul_right 5 hcount1) hJ
    change _≤b*5*j at h
    have hw:w2≤w3:=by unfold w3;omega
    gcongr
    all_goals omega
  have hbranch2:branchClock false R r (branchFinal true R r (W+N+2+5*(4*V+6)) (JU X B V l T pre)) (JU X B V l T pre)≤
      b*TwoLoopClock.oneBound TwoFrameRearm.D (w3+b*5*j) (X+1) j+1:=by
    unfold branchClock TwoLoopClock.oneBound
    have h:=Nat.mul_le_mul (Nat.mul_le_mul_right 5 hcount2) hJ
    change _≤b*5*j at h
    gcongr
  omega

theorem candidate_run_le (X B V l W:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:N≤X) (hRX:R≤X) (hrX:r≤X) (hp:p≤X) (hB:B≤X) (hV:V≤word X) (hl:l≤X) (hW:W≤Wmax X):
    N*(cycleClock X B V l W T pre+1)+2≤allBound X:=by
  have hg:=generator_le X B V l W T pre hR hr hN hRX hrX hp hB hV hl hW
  let v:=word X
  let w:=Wmax X
  let j:=Jmax X
  let b:=X^3
  let w2:=w+X+2+5*(4*v+6)
  let w3:=w2+b*5*j
  let g:=4*v+6+(b*TwoLoopClock.oneBound TwoFrameRearm.D (w3+b*5*j) (X+1) j+1)*2+1+1
  let a:=w+X+2+5*g
  change G X B V l W T pre≤g at hg
  have ha:A X B V l W T pre≤a:=by unfold A a;omega
  have hpre:(TwoTableJob.prefixWire pre).length≤preLen X:=(rank_len pre).trans (by unfold preLen;gcongr)
  have hfield:=field_mono (TwoWidthMajorant.base X+V) (word X+word X) (by unfold word at *;omega)
  change RawScoreLoop.fieldLimit (TwoWidthMajorant.base X+V)≤RawScoreLoop.fieldLimit (TwoWidthMajorant.base X+v) at hfield
  have hpkt:TwoWidthMajorant.packetMajorant X V≤TwoWidthMajorant.packetMajorant X v:=by
    unfold TwoWidthMajorant.packetMajorant RawScoreLoop.packetLimit
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 12 (by omega)) 2
  have hcand:TwoWidthMajorant.candidateMajorant X V≤TwoWidthMajorant.candidateMajorant X v:=by
    unfold TwoWidthMajorant.candidateMajorant;gcongr
  unfold allBound cycleClock
  change _≤X*(_+1)+2
  have h1:TwoCandidateRearm.D*(A X B V l W T pre+1)≤TwoCandidateRearm.D*(a+1):=Nat.mul_le_mul_left _ (by omega)
  have h2:TwoCandidateRearm.D*(2*W+4)≤TwoCandidateRearm.D*(2*w+4):=Nat.mul_le_mul_left _ (by omega)
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul hN
  change _≤(TwoCandidateRearm.D*(a+1)+1+TwoCandidateRearm.D*(2*w+4)+1+1+
    (4*X+6)+(2*preLen X+X+9)+g+(2*TwoWidthMajorant.candidateMajorant X v+X+7)+1)+1
  omega

def ordinaryBound (S:ℕ):ℕ:=
  let X:=S^4
  tapeClock (allBound X) (Wmax X+X+1)

/-- Unconditional actual source candidate stream, including the
source-derived static frame bound and ordinary polynomial bit-clock
under the manuscript's h=2 small guard. -/
theorem source_all_candidates_one_tape (S m:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hm:m≤S) (hsmall:N≤m^4) (hRX:R≤N) (hrX:r≤N) (hB:B≤N)
    (hpl:p+1+l≤B) (hk:k≤B+1):
    let V:=TwoScoreSource.scaleWidth N B R r
    let W:=frameSize (S^4) N R r p B V l
    ∃ g',∃ z:TapeCfg TwoAllCandidates.Alphabet TwoAllCandidates.Phase TwoAllCandidates.Reg,∃ t≤ordinaryBound S,
      TrCfg ⟨none,none,owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire (candidates T k B l pre hR hr N le_rfl))⟩ z ∧
      Ticks (TM1.step (tr TwoAllCandidates.machine)) t (packedTape (W+N+1) (TwoAllCandidates.input T k B l pre hR hr)) z ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j):=by
  intro V W
  let X:=S^4
  have hNX:N≤X:=hsmall.trans (Nat.pow_le_pow_left hm 4)
  have hRX':R≤X:=hRX.trans hNX
  have hrX':r≤X:=hrX.trans hNX
  have hBX:B≤X:=hB.trans hNX
  have hp:p≤X:=by omega
  have hl:l≤X:=by omega
  have hf0:∀ j,occurrenceCount pre j+l≤B:=by
    intro j;have h:=occurrenceCount_le_prefix pre j;omega
  have hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B:=by
    intro i j;have h:=occurrenceCount_le_prefix (Fin.snoc pre i) j;omega
  have hIn:=candidate_frame_bound X T k B l pre hR hr hN hNX hBX hf0 hk
  have hW:max R r+1≤W:=by unfold W frameSize;omega
  obtain ⟨g',z,t,ht,hz,hRun,hKeep⟩:=actual_all_one_tape X T k B l pre hR hr hN hNX hRX' hrX' hBX hf hk W hW hIn
  have hv:V≤word X:=TwoWidthMajorant.scale_le X N B R r hNX hBX hRX' hrX'
  have hWmax:W≤Wmax X:=frame_le X B V l hNX hRX' hrX' hp hBX hv hl
  have hc:=candidate_run_le X B V l W T pre hR hr hNX hRX' hrX' hp hBX hv hl hWmax
  change t≤tapeClock (N*(cycleClock X B V l W T pre+1)+2) (W+N+1) at ht
  refine ⟨g',z,t,ht.trans ?_,hz,hRun,hKeep⟩
  unfold ordinaryBound tapeClock
  change _≤allBound X*(1+5*(2*(Wmax X+X+1+5*allBound X)+3))
  apply Nat.mul_le_mul hc
  omega
end SharpSparseBases.Algorithm.Binary.TwoCompactClock
