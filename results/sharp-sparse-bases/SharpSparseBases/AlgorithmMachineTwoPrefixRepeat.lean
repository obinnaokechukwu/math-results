module
public import SharpSparseBases.AlgorithmMachineTwoPrefixRepeatCore

/-! Actual repeated direct H2 prefix selection. The future count is
a physical unary countdown; a fixed original unary N word is copied
to regenerate candidate ranks, the output sentinel is written, all
source score jobs and stable choice are computed, and literal
future-count template words are physically decremented between rounds. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPrefixRepeat
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateCycle TwoPrefixReuse TwoCountJobs
variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem actual_repeat (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B)
    (q:ℕ) {p:ℕ} (pre:Fin p→Fin N) (hp:p+q≤B)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B (q-1) pre hR hr).stk j):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∃ w:Fin q→Fin N,selectedCountWord (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) k q (occurrenceCount pre)=some w ∧
      ∃ t z,Ticks (TM2.step machine) t
        (cfg .next (source g (template T k B (q-1) pre hR hr) V [] []) (List.replicate N false) (List.replicate q false)) z ∧
      z.l=none ∧ z.var=none ∧
      z.stk (.step (.inl TwoPrefixStep.prefixTemplate))=PrefixRankAppend.wire (TwoColumnSource.ranks pre++TwoColumnSource.ranks w) ∧
      (∀ j,TwoCandidateRearm.kept j=true → z.stk (.step (.inl (.core (.job j))))=(TwoTableCandidate.input T k B (q-1) pre hR hr).stk j):=by
  intro V
  induction q generalizing p g with
  | zero=>
    let w:Fin 0→Fin N:=Fin.elim0
    let s:=source g (template T k B 0 pre hR hr) V [] []
    refine ⟨w,rfl,2,⟨none,none,owners s (List.replicate N false) []⟩,?_,rfl,rfl,?_,?_⟩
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
    obtain ⟨i,hi,t,g',h4,hKeep⟩:=step_run T k B q pre hR hr hN hpl hk hJ g hg
    have hstart:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
    let pre':Fin (p+1)→Fin N:=Fin.snoc pre i
    let s:=source g' (template T k B q pre' hR hr) V [] []
    cases q with
    | zero=>
      let w:Fin (0+1)→Fin N:=Fin.cons i Fin.elim0
      refine ⟨w,by simp [selectedCountWord,hi,w],1+(2*N+3)+1+t+2,⟨none,none,owners s (List.replicate N false) []⟩,?_,rfl,rfl,?_,?_⟩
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
      obtain ⟨w,hw,t',z,h7,hz,hzv,hpre,hEnd⟩:=ih pre' (by omega) g' hKeep'
      let w':Fin (l+2)→Fin N:=Fin.cons i w
      refine ⟨w',?_,1+(2*N+3)+1+t+1+u+t',z,?_,hz,hzv,?_,?_⟩
      · unfold selectedCountWord
        rw [hi]
        change selectedCountWord _ _ _ _ _ (occurrenceCount pre')=some w at hw
        rw [show occurrenceCount pre'=bumpCount (occurrenceCount pre) i from TwoArgmaxMeaning.count_snoc pre i] at hw
        simp [hw,w']
      · exact ticks_join (ticks_join (ticks_join hstart h5) h6) h7
      · rw [hpre]
        unfold pre' w'
        rw [TwoCandidateStatic.ranks_snoc,ranks_cons]
        simp [List.append_assoc]
      · intro j hj
        exact (hEnd j hj).trans (kept_source_equal T k B l (l+1) pre' pre hR hr j hj)

theorem actual_full_prefix (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B):
    let V:=TwoScoreSource.scaleWidth N B R r
    let pre:=TwoTableLoopSource.emptyPrefix (N:=N)
    let g:=(TwoTableCandidate.input T k B (B-1) pre hR hr).stk
    ∃ w:Fin B→Fin N,selectedCountWord (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) k B (fun _=>0)=some w ∧
      ∃ t z,Ticks (TM2.step machine) t
        (cfg .next (source g (template T k B (B-1) pre hR hr) V [] []) (List.replicate N false) (List.replicate B false)) z ∧
      z.l=none ∧ z.var=none ∧
      z.stk (.step (.inl TwoPrefixStep.prefixTemplate))=PrefixRankAppend.wire (TwoColumnSource.ranks w):=by
  intro V pre g
  obtain ⟨w,hw,t,z,h,hz,hv,hp,_⟩:=actual_repeat T k B hR hr hN hk hJ B pre (by simp) g (fun _ _=>rfl)
  rw [TwoTableLoopSource.empty_count] at hw
  refine ⟨w,hw,t,z,h,hz,hv,?_⟩
  simpa [pre,TwoColumnSource.ranks] using hp
end SharpSparseBases.Algorithm.Binary.TwoPrefixRepeat
