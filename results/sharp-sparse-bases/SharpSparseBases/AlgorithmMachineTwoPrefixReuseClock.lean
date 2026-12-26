module
public import SharpSparseBases.AlgorithmMachineTwoPrefixReuse
public import SharpSparseBases.AlgorithmMachineTwoCompactClock

/-! Reusable bounded H2 prefix generation. After any positive rank
loop the full scratch owners are exactly the last processed rank zero
output, independent of prior scratch; hence each prefix round can
reuse a common polynomial frame bound without compounding run growth. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPrefixReuseClock
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoAllClock TwoAllCandidates TwoCandidateCycle TwoCandidateStatic
variable {N R r p:ℕ} {Z:Fin 0→Type}

theorem loop_final_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hB:B≤X)
    (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W) (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W)
    (n:ℕ) (hn:n≤N) (g:CBank→List Bool) (out:List Bool)
    (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j)
    (hgB:Bounded g (A X B (TwoScoreSource.scaleWidth N B R r) l W T pre)):
    let V:=TwoScoreSource.scaleWidth N B R r
    let gFinal:=if n=0 then g else (TwoTableCandidate.output T k B l (Fin.snoc pre (⟨0,hN⟩:Fin N)) hR hr).stk
    ∃ t≤n*(cycleClock X B V l W T pre+1)+2,
      Ticks (TM2.step TwoAllCandidates.machine) t (state .next g (template T k B l pre hR hr) n out)
      ⟨none,none,owners gFinal (template T k B l pre hR hr) [] [] [] []
        ((candidates T k B l pre hR hr n hn).flatMap RawArgmax.Candidate.wire++out)⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→gFinal j=(TwoTableCandidate.input T k B l pre hR hr).stk j):=by
  intro V gFinal
  induction n generalizing g out with
  | zero=>
    refine ⟨2,by simp,?_,hg⟩
    have h:=ticks_join (ticks_one (pop_zero .next (.inl rfl) g (template T k B l pre hR hr) out))
      (ticks_one (show TM2.step TwoAllCandidates.machine (state .done g (template T k B l pre hR hr) 0 out)=
        some ⟨none,none,owners g (template T k B l pre hR hr) [] [] [] [] out⟩ from rfl))
    simpa [candidates,gFinal] using h
  | succ n ih=>
    let i:Fin N:=⟨n,by omega⟩
    let g':=(TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk
    let out':=(candidate T k B l pre i hR hr).wire++out
    have h1:=ticks_one (pop_succ .next (.inl rfl) g (template T k B l pre hR hr) n out)
    obtain ⟨t,ht,h2,hEnd⟩:=cycle_relocated X T k B l pre i hR hr hN hNX hRX hrX hB (hf i) hk W hW hIn g out hg hgB
    obtain ⟨u,hu,h3,hg'⟩:=ih (by omega) g' out' (preserved T k B l pre i hR hr) hEnd
    have he:(if n=0 then g' else (TwoTableCandidate.output T k B l (Fin.snoc pre (⟨0,hN⟩:Fin N)) hR hr).stk)=gFinal:=by
      by_cases h:n=0
      · subst n;rfl
      · simp [h,gFinal]
    rw [he] at h3 hg'
    refine ⟨1+t+u,?_,?_,hg'⟩
    · rw [Nat.add_mul,Nat.one_mul]
      change t≤cycleClock X B V l W T pre at ht
      omega
    · rw [candidates_succ T k B l pre hR hr n hn,List.flatMap_append]
      simpa [out',i,List.append_assoc,g'] using ticks_join (ticks_join h1 h2) h3

open TwoCompactClock TwoPrefixStep TwoArgmaxMeaning TwoFrameBounds
def scratchMax (X:ℕ):ℕ:=Wmax X+X+2+5*allBound X
def wide (X:ℕ):ℕ:=X+scratchMax X

theorem word_max (X:ℕ):X≤Wmax X:=by unfold Wmax srcBound;omega

theorem last_bound (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X)
    (hpl:p+1+l≤B) (hk:k≤B+1):
    Bounded (TwoTableCandidate.output T k B l (Fin.snoc pre (⟨0,hN⟩:Fin N)) hR hr).stk (scratchMax X):=by
  let V:=TwoScoreSource.scaleWidth N B R r
  let W:=TwoFrameBounds.frameSize X N R r p B V l
  have hp:p≤X:=by omega
  have hl:l≤X:=by omega
  have hv:V≤word X:=TwoWidthMajorant.scale_le X N B R r hNX hBX hRX hrX
  have hWmax:W≤Wmax X:=frame_le X B V l hNX hRX hrX hp hBX hv hl
  have hf0:∀ j,occurrenceCount pre j+l≤B:=by intro j;have h:=occurrenceCount_le_prefix pre j;omega
  have hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B:=by intro i j;have h:=occurrenceCount_le_prefix (Fin.snoc pre i) j;omega
  have hW:max R r+1≤W:=by unfold W TwoFrameBounds.frameSize;omega
  have hIn:=TwoFrameBounds.candidate_frame_bound X T k B l pre hR hr hN hNX hBX hf0 hk
  obtain ⟨t,ht,h,hEnd⟩:=generator_uniform X T k B l pre ⟨0,hN⟩ hR hr hN hNX hBX (hf _) hk W hW hIn
  have hC:=candidate_run_le X B V l W T pre hR hr hNX hRX hrX hp hBX hv hl hWmax
  have hG:G X B V l W T pre≤allBound X:=by
    have h1:G X B V l W T pre≤cycleClock X B V l W T pre:=by unfold cycleClock;omega
    have h2:cycleClock X B V l W T pre≤N*(cycleClock X B V l W T pre+1):=by
      have h:=Nat.le_mul_of_pos_left (cycleClock X B V l W T pre+1) hN
      omega
    exact h1.trans (h2.trans (by omega))
  intro j;have h:=hEnd j
  change _≤A X B V l W T pre at h
  unfold A at h
  unfold scratchMax
  omega

theorem scalar_price_mono (a b:ℕ) (h:a≤b):RawScoreLoop.scalarJobPrice a≤RawScoreLoop.scalarJobPrice b:=by
  have hs:RawScoreLoop.scalarScore a≤RawScoreLoop.scalarScore b:=
    RawScoreLoop.scoreMajorant_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h h h h h h h h
  have hi:RawScoreLoop.scalarInput a≤RawScoreLoop.scalarInput b:=
    RawScoreLoop.inputMajorant_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h h h h h h h
  have hf:=field_mono a b h
  have hp:RawScoreLoop.packetLimit a≤RawScoreLoop.packetLimit b:=by unfold RawScoreLoop.packetLimit;gcongr
  unfold RawScoreLoop.scalarJobPrice
  omega

def selectorMax (X:ℕ):ℕ:=
  selectorClock X X X X (word X) (preLen X)
def stepMax (X:ℕ):ℕ:=allBound (wide X)+selectorMax (wide X)+1

theorem selector_le (X R r N V P:ℕ) (hR:R≤X) (hr:r≤X) (hN:N≤X) (hV:V≤word X) (hP:P≤preLen X):
    selectorClock X R r N V P≤selectorMax X:=by
  have h:=scalar_price_mono (TwoWidthMajorant.base X+V) (TwoWidthMajorant.base X+word X) (by omega)
  unfold selectorClock selectorMax selectorClock
  gcongr

theorem gen_reuse_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X)
    (hpl:p+1+l≤B) (hk:k≤B+1)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j)
    (hgB:Bounded g (scratchMax X)):
    let V:=TwoScoreSource.scaleWidth N B R r
    let cs:=candidates T k B l pre hR hr N le_rfl
    let g':=(TwoTableCandidate.output T k B l (Fin.snoc pre (⟨0,hN⟩:Fin N)) hR hr).stk
    ∃ t≤allBound (wide X),
      Ticks (TM2.step TwoPrefixStep.machine) t (TwoPrefixReuse.input T k B l pre hR hr g)
        ⟨some (.select (.argmax (.next false false))),none,
          TwoPrefixStep.owners (TwoCandidateCycle.owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)) (ready V)⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j) ∧
      Bounded g' (scratchMax X):=by
  intro V cs g'
  let X':=wide X
  let W':=Wmax X'
  have hx:X≤X':=by unfold X' wide;omega
  have hx':scratchMax X≤X':=by unfold X' wide;omega
  have hN':N≤X':=hNX.trans hx
  have hR':R≤X':=hRX.trans hx
  have hr':r≤X':=hrX.trans hx
  have hB':B≤X':=hBX.trans hx
  have hp:p≤X':=by omega
  have hl:l≤X':=by omega
  have hv:V≤word X':=TwoWidthMajorant.scale_le X' N B R r hN' hB' hR' hr'
  have hf0:∀ j,occurrenceCount pre j+l≤B:=by intro j;have h:=occurrenceCount_le_prefix pre j;omega
  have hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B:=by intro i j;have h:=occurrenceCount_le_prefix (Fin.snoc pre i) j;omega
  have hFrame:=TwoFrameBounds.candidate_frame_bound X' T k B l pre hR hr hN hN' hB' hf0 hk
  have hFrameMax:=frame_le X' B V l hN' hR' hr' hp hB' hv hl
  have hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W':=fun j=>(hFrame j).trans hFrameMax
  have hW:max R r+1≤W':=by
    unfold W' Wmax srcBound;omega
  have hG:Bounded g (A X' B V l W' T pre):=by
    intro j;have h:=hgB j
    have h2:X'≤W':=word_max X'
    unfold A
    omega
  obtain ⟨t,ht,h,hKeep⟩:=loop_final_bounded X' T k B l pre hR hr hN hN' hR' hr' hB' hf hk W' hW hIn N le_rfl g [false] hg hG
  have he:N≠0:=by omega
  simp only [he,ite_false] at h hKeep
  have hclock:=candidate_run_le X' B V l W' T pre hR hr hN' hR' hr' hp hB' hv hl le_rfl
  let a:=state .next g (template T k B l pre hR hr) N [false]
  have hrel:Related TwoPrefixStep.genLayout TwoPrefixStep.Phase.generate (fun _=>.select (.argmax (.next false false)))
      a (TwoPrefixReuse.input T k B l pre hR hr g):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (a.stk j).map id=_;rw [List.map_id]
  obtain ⟨u,hu,hp',hf'⟩:=halt_to_next TwoPrefixStep.genLayout TwoPrefixStep.Phase.generate (fun _=>.select (.argmax (.next false false)))
    TwoAllCandidates.machine TwoPrefixStep.machine (fun _=>rfl) h hrel
  have he:u=TwoPrefixStep.owners (TwoCandidateCycle.owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)) (ready V):=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp' j;change (u (.inl j)).map id=_ at h;rw [List.map_id] at h;exact h
    | inr j=>exact hf' _ (by intro k e;cases e)
  subst u;exact ⟨t,ht.trans hclock,hu,hKeep,last_bound X T k B l pre hR hr hN hNX hRX hrX hBX hpl hk⟩

theorem actual_step_reuse_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X)
    (hpl:p+1+l≤B) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j)
    (hgB:Bounded g (scratchMax X)):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∃ i:Fin N,chooseCountStep (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (occurrenceCount pre)=some i ∧
      ∃ t≤stepMax X,∃ g',Ticks (TM2.step TwoPrefixStep.machine) t (TwoPrefixReuse.input T k B l pre hR hr g)
        ⟨none,none,TwoPrefixStep.owners (TwoCandidateCycle.owners g' (template T k B l (Fin.snoc pre i) hR hr) [] [] [] [] []) (ready V)⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j) ∧
      Bounded g' (scratchMax X):=by
  intro V
  have hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B:=by intro i j;have h:=occurrenceCount_le_prefix (Fin.snoc pre i) j;omega
  let cs:=candidates T k B l pre hR hr N le_rfl
  obtain ⟨i,hi,_⟩:=chooseCountStep_preserves hN (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (occurrenceCount pre)
  have hc:=candidates_valid T k B l pre hR hr hN hf hk
  have hb:(RawArgmax.scan [1] false none cs).2=some (candidate T k B l pre i hR hr):=by
    rw [show cs=candidates T k B l pre hR hr N le_rfl from rfl,chosen_source T k B l pre hR hr hN hJ,hi];rfl
  obtain ⟨t,ht,h1,hKeep,hBound⟩:=gen_reuse_bounded X T k B l pre hR hr hN hNX hRX hrX hBX hpl hk g hg hgB
  let g':=(TwoTableCandidate.output T k B l (Fin.snoc pre (⟨0,hN⟩:Fin N)) hR hr).stk
  let G0:=TwoCandidateCycle.owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)
  have hpre:G0 prefixTemplate=PrefixRankAppend.wire (TwoColumnSource.ranks pre):=input_prefix T k B l pre hR hr
  obtain ⟨u,hu,h2⟩:=select_run V cs (TwoColumnSource.ranks pre) G0 (candidate T k B l pre i hR hr) i.val N hpre rfl hc hb rfl
  rw [TwoPrefixReuse.transfer_exact T k B l pre hR hr g' cs _ i,TwoPrefixReuse.parked_clean] at h2
  let X':=wide X
  have hx:X≤X':=by unfold X' wide;omega
  have hNX':N≤X':=hNX.trans hx
  have hRX':R≤X':=hRX.trans hx
  have hrX':r≤X':=hrX.trans hx
  have hBX':B≤X':=hBX.trans hx
  have hp:p≤X':=by omega
  have hv:V≤word X':=TwoWidthMajorant.scale_le X' N B R r hNX' hBX' hRX' hrX'
  have hP:(TwoTableJob.prefixWire pre).length≤preLen X':=(rank_len pre).trans (by unfold preLen;gcongr)
  have hsel:=selector_bound X' B l k T pre hR hr hN hNX' hBX' hf hk i
  have hmax:=selector_le X' R r N V (TwoTableJob.prefixWire pre).length hRX' hrX' hNX' hv hP
  change PrefixSelect.price V [1] N cs (TwoColumnSource.ranks pre) i.val≤selectorClock X' R r N V (TwoTableJob.prefixWire pre).length at hsel
  refine ⟨i,hi,t+u,?_,g',ticks_join h1 h2,hKeep,hBound⟩
  unfold stepMax;change _≤allBound X'+selectorMax X'+1
  change t≤allBound X' at ht
  omega
end SharpSparseBases.Algorithm.Binary.TwoPrefixReuseClock
