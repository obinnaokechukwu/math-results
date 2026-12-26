module
public import SharpSparseBases.AlgorithmMachineTwoInitializedPrefixTape

/-! Explicit fixed polynomial for initialized direct H2 sampling under
the original small dense guard, independent of the solved table and
all chosen candidates. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoInitializedPrefix
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoTableLoopSource (emptyPrefix)
open TwoCompactClock TwoPrefixReuseClock TwoPrefixRepeatClock TwoCountJobs
set_option synthInstance.maxSize 10000
set_option maxRecDepth 8000
variable {N R r:ℕ} {Z:Fin 0→Type}
def branchBound (X W:ℕ):ℕ:=
  X^3*TwoLoopClock.oneBound TwoFrameRearm.D (W+X^3*5*Jmax X) (X+1) (Jmax X)+1
def initialBound (X:ℕ):ℕ:=
  branchBound X (Wmax X)+branchBound X (Wmax X+X^3*5*Jmax X)+1+
    (X^2+X^3)*RawScoreLoop.scalarJobPrice (TwoWidthMajorant.base X+word X)+11*word X+18
def sampleBound (X:ℕ):ℕ:=initialBound X+X*roundMax X+3
def startBound (X:ℕ):ℕ:=Wmax X+3*word X+4+TwoPrefixRepeat.frameMax X
def ordinarySourceBound (S:ℕ):ℕ:=TwoAllCandidates.tapeClock (sampleBound (S^4)) (startBound (S^4))

theorem branch_le (X R r W J W':ℕ) (b:Bool) (hR:0<R) (hr:0<r)
    (hRX:R≤X) (hrX:r≤X) (hW:W≤W') (hJ:J≤Jmax X):
    TwoBothClock.branchClock b R r W J≤branchBound X W':=by
  have hc:TwoBothClock.c b R r≤X^3:=c_le b hR hr X hRX hrX
  have hm:max R r+1≤X+1:=by omega
  unfold TwoBothClock.branchClock branchBound TwoLoopClock.oneBound
  gcongr

theorem initial_le (X B:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N))
    (hR:0<R) (hr:0<r) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X):
    TwoInitialClock.initialClock X B T≤ initialBound X:=by
  let V:=TwoScoreSource.scaleWidth N B R r
  let W:=TwoFrameBounds.frameSize X N R r 0 B V B
  let J:=TwoBothClock.J X B V B T emptyPrefix
  have hV:V≤word X:=TwoWidthMajorant.scale_le X N B R r hNX hBX hRX hrX
  have hW:W≤Wmax X:=frame_le (p:=0) X B V B hNX hRX hrX (by omega) hBX hV hBX
  have hJU:TwoAllClock.JU X B V B T emptyPrefix≤Jmax X:=JU_le X B V B T emptyPrefix hNX hRX hrX (by omega) hBX hV hBX
  have hJ:J≤Jmax X:=by
    apply le_trans _ hJU
    unfold J TwoBothClock.J TwoAllClock.JU
    apply job_mono <;> omega
  have hc:TwoBothClock.c true R r≤X^3:=c_le true hR hr X hRX hrX
  have hW2:TwoBothClock.branchFinal true R r W J≤Wmax X+X^3*5*Jmax X:=by
    unfold TwoBothClock.branchFinal;gcongr
  have h1:=branch_le X R r W J (Wmax X) true hR hr hRX hrX hW hJ
  have h2:=branch_le X R r (TwoBothClock.branchFinal true R r W J) J (Wmax X+X^3*5*Jmax X) false hR hr hRX hrX hW2 hJ
  have hprice:=scalar_price_mono (TwoWidthMajorant.base X+V) (TwoWidthMajorant.base X+word X) (by omega)
  have hC:R*r+R*R*r≤X^2+X^3:=by
    rw [show X^2=X*X by ring,show X^3=X*X*X by ring]
    gcongr
  have hP:=Nat.mul_le_mul hC hprice
  change TwoBothClock.bothClock R r W J+(R*r+R*R*r)*RawScoreLoop.scalarJobPrice (TwoWidthMajorant.base X+V)+11*V+18≤_
  unfold TwoBothClock.bothClock initialBound
  omega

theorem source_clock_le (X B:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N))
    (hR:0<R) (hr:0<r) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X):
    sourceClock X B T≤sampleBound X:=by
  unfold sourceClock sampleBound
  have h:=initial_le X B T hR hr hNX hRX hrX hBX
  have hB:=Nat.mul_le_mul_right (roundMax X) hBX
  omega

theorem initial_frame_le (X B:ℕ) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X):
    inputMax X N R r B≤startBound X:=by
  let V:=TwoScoreSource.scaleWidth N B R r
  have hV:V≤word X:=TwoWidthMajorant.scale_le X N B R r hNX hBX hRX hrX
  have hW:=frame_le (p:=0) X B V B hNX hRX hrX (by omega) hBX hV hBX
  have hL:RawScoreLoop.inputLength V [1] []≤3*V+4:=by
    simp [RawScoreLoop.inputLength,MultiplierProduct.wire,TwoPrefixRepeat.bitField_length,bits_length]
    omega
  change TwoFrameBounds.frameSize X N R r 0 B V B+RawScoreLoop.inputLength V [1] []+TwoPrefixRepeat.frameMax X≤_
  unfold startBound;omega

theorem actual_sample_compact_one_tape (S:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:0<k) (hkb:k≤B) (hbr:B≤r)
    (hNX:N≤S^4) (hRX:R≤S^4) (hrX:r≤S^4) (hBX:B≤S^4):
    ∃ w:Fin B→Fin N,selectedTwoSample T (twoInitialWeight T k B) k B=some w ∧
      ∃ u,∃ z:TapeCfg Alphabet Phase Reg,∃ t≤ordinarySourceBound S,
      TrCfg ⟨none,none,u⟩ z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (startBound (S^4)) (input T k B hR hr)) z ∧
      u (slot (.step (.inl TwoPrefixStep.prefixTemplate)))=PrefixRankAppend.wire (TwoColumnSource.ranks w):=by
  let X:=S^4
  obtain ⟨w,hw,n,hn,u,h,hpre⟩:=actual_sample_bounded X T k B hR hr hN hk hkb hbr hNX hRX hrX hBX
  have hh:=source_bound X T k B hR hr hN (by omega) hNX hRX hrX hBX
  have hB:Bounded (input T k B hR hr).stk (startBound X):=fun j=>(hh j).trans (initial_frame_le (N:=N) (R:=R) (r:=r) X B hNX hRX hrX hBX)
  obtain ⟨z,t,ht,htr,hRun⟩:=translate_run machine h (packedTape_related _ _ hB) _ 5 hB stack_calls
  have hC: n≤sampleBound X:=hn.trans (source_clock_le X B T hR hr hNX hRX hrX hBX)
  refine ⟨w,hw,u,z,t,ht.trans ?_,htr,hRun,hpre⟩
  change _≤TwoAllCandidates.tapeClock (sampleBound X) (startBound X)
  unfold TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul hC (by omega)
end SharpSparseBases.Algorithm.Binary.TwoInitializedPrefix
