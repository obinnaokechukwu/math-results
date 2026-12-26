module
public import SharpSparseBases.AlgorithmMachineTwoPrefixRepeat
public import SharpSparseBases.AlgorithmMachineTwoPrefixReuseClock

/-! Complete uniform polynomial physical H2 prefix loop. Final
candidate scratch is a source-derived fixed polynomial bound,
independent of all earlier candidate steps. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPrefixRepeatClock
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateCycle (CBank template)
open TwoPrefixReuseClock TwoPrefixRepeat TwoCountJobs
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxHeartbeats 0
variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem step_run_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hpl:p+1+l≤B) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j)
    (hgB:Bounded g (scratchMax X)):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∃ i:Fin N,chooseCountStep (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (occurrenceCount pre)=some i ∧
      ∃ t≤stepMax X,∃ g',Ticks (TM2.step machine) t
        (cfg (.step (.generate .next)) (source g (template T k B l pre hR hr) V (List.replicate N false) [false]) (List.replicate N false) (List.replicate l false))
        (cfg .after (source g' (template T k B l (Fin.snoc pre i) hR hr) V [] []) (List.replicate N false) (List.replicate l false)) ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j) ∧
      Bounded g' (scratchMax X):=by
  intro V
  obtain ⟨i,hi,t,ht,g',h,hKeep,hEnd⟩:=actual_step_reuse_bounded X T k B l pre hR hr hN hNX hRX hrX hBX hpl hk hJ g hg hgB
  refine ⟨i,hi,t,ht,g',?_,hKeep,hEnd⟩
  apply exact_stage stepLayout Phase.step .after TwoPrefixStep.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change ((source g (template T k B l pre hR hr) V (List.replicate N false) [false]) j).map id=_;rw [List.map_id];rfl
  · funext j;change ((source g' (template T k B l (Fin.snoc pre i) hR hr) V [] []) j).map id=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | step j=>exact (hj j rfl).elim
    | _=>rfl


def roundMax (X:ℕ):ℕ:=1+(2*X+3)+1+stepMax X+1+(8*TwoCompactClock.word X+15)

theorem actual_repeat_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X)
    (q:ℕ) {p:ℕ} (pre:Fin p→Fin N) (hp:p+q≤B)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B (q-1) pre hR hr).stk j)
    (hgB:Bounded g (scratchMax X)):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∃ w:Fin q→Fin N,selectedCountWord (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) k q (occurrenceCount pre)=some w ∧
      ∃ t≤q*roundMax X+2,∃ z,Ticks (TM2.step machine) t
        (cfg .next (source g (template T k B (q-1) pre hR hr) V [] []) (List.replicate N false) (List.replicate q false)) z ∧
      z.l=none ∧ z.var=none ∧
      z.stk (.step (.inl TwoPrefixStep.prefixTemplate))=PrefixRankAppend.wire (TwoColumnSource.ranks pre++TwoColumnSource.ranks w) ∧
      (∀ j,TwoCandidateRearm.kept j=true → z.stk (.step (.inl (.core (.job j))))=(TwoTableCandidate.input T k B (q-1) pre hR hr).stk j):=by
  intro V
  induction q generalizing p g with
  | zero=>
    let w:Fin 0→Fin N:=Fin.elim0
    let s:=source g (template T k B 0 pre hR hr) V [] []
    refine ⟨w,rfl,2,by simp,⟨none,none,owners s (List.replicate N false) []⟩,?_,rfl,rfl,?_,?_⟩
    · exact finish .next (.inl rfl) s N
    · change template T k B 0 pre hR hr ⟨TwoCandidateStatic.prefixBank,by decide⟩=_
      rw [show TwoColumnSource.ranks w=[] from rfl,List.append_nil]
      exact TwoCandidateStatic.input_prefix T k B 0 pre hR hr
    · intro j hj;exact hg j hj
  | succ q ih=>
    have hpl:p+1+q≤B:=by omega
    let tmpl:=template T k B q pre hR hr
    have h1:=ticks_one (next_succ g tmpl V N q)
    have h2:=copy_run g tmpl V N q
    have h3:=ticks_one (seed_run g tmpl V N q)
    obtain ⟨i,hi,t,ht,g',h4,hKeep,hEndB⟩:=step_run_bounded X T k B q pre hR hr hN hpl hk hJ hNX hRX hrX hBX g hg hgB
    have hstart:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
    let pre':Fin (p+1)→Fin N:=Fin.snoc pre i
    let s:=source g' (template T k B q pre' hR hr) V [] []
    cases q with
    | zero=>
      let w:Fin (0+1)→Fin N:=Fin.cons i Fin.elim0
      refine ⟨w,by simp [selectedCountWord,hi,w],1+(2*N+3)+1+t+2,?_,⟨none,none,owners s (List.replicate N false) []⟩,?_,rfl,rfl,?_,?_⟩
      · unfold roundMax;omega
      · exact ticks_join hstart (finish .after (.inr rfl) s N)
      · change template T k B 0 pre' hR hr ⟨TwoCandidateStatic.prefixBank,by decide⟩=_
        rw [show template T k B 0 pre' hR hr ⟨TwoCandidateStatic.prefixBank,by decide⟩=
          TwoTableJob.prefixWire pre' from TwoCandidateStatic.input_prefix T k B 0 pre' hR hr]
        unfold TwoTableJob.prefixWire pre' w
        rw [TwoCandidateStatic.ranks_snoc,ranks_cons]
        rfl
      · intro j hj;exact hKeep j hj
    | succ l=>
      have hl:l+1≤B:=by omega
      have h5:=ticks_one (after_succ s N l)
      obtain ⟨u,hu,h6⟩:=lower_run T k B l pre' hR hr hN hl g' V
      have hKeep':∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre' hR hr).stk j:=by
        intro j hj
        exact (hKeep j hj).trans (kept_source_equal T k B (l+1) l pre pre' hR hr j hj)
      obtain ⟨w,hw,t',ht',z,h7,hz,hzv,hpre,hEnd⟩:=ih pre' (by omega) g' hKeep' hEndB
      let w':Fin (l+2)→Fin N:=Fin.cons i w
      refine ⟨w',?_,1+(2*N+3)+1+t+1+u+t',?_,z,?_,hz,hzv,?_,?_⟩
      · unfold selectedCountWord
        rw [hi]
        change selectedCountWord _ _ _ _ _ (occurrenceCount pre')=some w at hw
        rw [show occurrenceCount pre'=bumpCount (occurrenceCount pre) i from TwoArgmaxMeaning.count_snoc pre i] at hw
        simp [hw,w']
      · have hw:width N B≤TwoCompactClock.word X:=by
          have h:=TwoWidthMajorant.coefficient_le X N B hNX hBX
          unfold TwoCompactClock.word TwoWidthMajorant.base;omega
        rw [Nat.add_mul,Nat.one_mul]
        unfold roundMax at *
        omega
      · exact ticks_join (ticks_join (ticks_join hstart h5) h6) h7
      · rw [hpre]
        unfold pre' w'
        rw [TwoCandidateStatic.ranks_snoc,ranks_cons]
        simp [List.append_assoc]
      · intro j hj
        exact (hEnd j hj).trans (kept_source_equal T k B l (l+1) pre' pre hR hr j hj)
end SharpSparseBases.Algorithm.Binary.TwoPrefixRepeatClock
