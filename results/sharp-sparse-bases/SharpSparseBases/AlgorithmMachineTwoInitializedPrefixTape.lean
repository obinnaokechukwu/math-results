module
public import SharpSparseBases.AlgorithmMachineTwoInitializedPrefix
public import SharpSparseBases.AlgorithmMachineTwoPrefixFrameBound

/-! Actual original-table initialized direct H2 sample on an ordinary
one-tape machine: the actual initial J and 2K computation, retained
physical source table and all selected draws, with one explicit
uniform polynomial clock under the original small guard. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoInitializedPrefix
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open CountedTapeShuttle (TapeCfg)
open TwoTableLoopSource (emptyPrefix empty_count)
open TwoPrefixReuseClock TwoPrefixRepeatClock TwoCompactClock
open TwoCountJobs
set_option synthInstance.maxSize 10000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
noncomputable section
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
variable {N R r:ℕ} {Z:Fin 0→Type}

theorem sourceG_bound (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X) (hk:k≤B+1):
    Bounded (sourceG T k B hR hr) (scratchMax X):=by
  have h0:∀ j:Fin N,occurrenceCount (emptyPrefix (N:=N)) j+(B-1)≤B:=by simp [empty_count]
  have hW:=TwoFrameBounds.candidate_frame_bound X T k B (B-1) emptyPrefix hR hr hN hNX hBX h0 hk
  have hV:=TwoWidthMajorant.scale_le X N B R r hNX hBX hRX hrX
  have hF:=frame_le (p:=0) X B (TwoScoreSource.scaleWidth N B R r) (B-1) hNX hRX hrX (by omega) hBX hV (by omega)
  intro j
  unfold sourceG
  split
  · exact ((hW j).trans hF).trans (by unfold scratchMax;omega)
  · simp

def sourceClock (X B:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)):ℕ:=
  TwoInitialClock.initialClock X B T+B*roundMax X+3

theorem actual_sample_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:0<k) (hkb:k≤B) (hbr:B≤r)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X):
    ∃ w:Fin B→Fin N,selectedTwoSample T (twoInitialWeight T k B) k B=some w ∧
      ∃ t≤sourceClock X B T,∃ u,Ticks (TM2.step machine) t (input T k B hR hr) ⟨none,none,u⟩ ∧
      u (slot (.step (.inl TwoPrefixStep.prefixTemplate)))=PrefixRankAppend.wire (TwoColumnSource.ranks w):=by
  have hJ:=initialTwoJCount_pos hN hR k B hk hkb (hkb.trans hbr) T
  obtain ⟨t,ht,hh⟩:=TwoInitialClock.actual_initial_bounded X T k B hR hr hN hNX hBX (by omega)
  obtain ⟨w,hw,n,hn,z,hz,hl,hv,hpre,_⟩:=actual_repeat_bounded X T k B hR hr hN (by omega) hJ hNX hRX hrX hBX B emptyPrefix (by simp)
    (sourceG T k B hR hr) (sourceG_kept T k B hR hr)
    (sourceG_bound X T k B hR hr hN hNX hRX hrX hBX (by omega))
  have hsel:selectedTwoSample T (twoInitialWeight T k B) k B=some w:=by simpa [selectedTwoSample,empty_count] using hw
  obtain ⟨u,hu,hp⟩:=sample_run T k B hR hr hz hl hv
  refine ⟨w,hsel,t+(n+1),?_,u,ticks_join (initial_run T k B hR hr hh) hu,?_⟩
  · unfold sourceClock;omega
  · have h:=congrFun hp (.step (.inl TwoPrefixStep.prefixTemplate))
    change (u (slot (.step (.inl TwoPrefixStep.prefixTemplate)))).map id=_ at h
    rw [List.map_id] at h
    rw [h,hpre]
    rfl

def inputMax (X N R r B:ℕ):ℕ:=TwoTableInitial.frameLen X N R r B+TwoPrefixRepeat.frameMax X
theorem source_bound (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:k≤B+1)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X):
    Bounded (input T k B hR hr).stk (inputMax X N R r B):=by
  have hI:=TwoTableInitial.initial_bound X T k B hR hr hN hNX hBX hk
  have hF:=TwoPrefixRepeat.source_frame_bound X T k B B emptyPrefix hR hr hN hNX hRX hrX hBX (by simp) hk (fun _=>[]) (by intro; simp)
  intro j
  cases j with
  | inl j=>exact (hI j).trans (by unfold inputMax;omega)
  | inr j=>
    change (if (routeAlias j).isSome then [] else (blankFrame T k B hR hr).stk j).length≤_
    split
    · simp
    · exact (hF j).trans (by unfold inputMax;omega)

theorem actual_sample_one_tape (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:0<k) (hkb:k≤B) (hbr:B≤r)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X):
    ∃ w:Fin B→Fin N,selectedTwoSample T (twoInitialWeight T k B) k B=some w ∧
      ∃ u,∃ z:TapeCfg Alphabet Phase Reg,∃ t≤TwoAllCandidates.tapeClock (sourceClock X B T) (inputMax X N R r B),
      TrCfg ⟨none,none,u⟩ z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputMax X N R r B) (input T k B hR hr)) z ∧
      u (slot (.step (.inl TwoPrefixStep.prefixTemplate)))=PrefixRankAppend.wire (TwoColumnSource.ranks w):=by
  obtain ⟨w,hw,n,hn,u,h,hpre⟩:=actual_sample_bounded X T k B hR hr hN hk hkb hbr hNX hRX hrX hBX
  have hB:=source_bound X T k B hR hr hN (by omega) hNX hRX hrX hBX
  obtain ⟨z,t,ht,htr,hRun⟩:=translate_run machine h (packedTape_related _ _ hB) _ 5 hB stack_calls
  refine ⟨w,hw,u,z,t,ht.trans ?_,htr,hRun,hpre⟩
  unfold TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul hn (by omega)
end
end SharpSparseBases.Algorithm.Binary.TwoInitializedPrefix
