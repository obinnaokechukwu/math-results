module
public import SharpSparseBases.AlgorithmMachineTwoArgmaxMeaning
public import SharpSparseBases.AlgorithmMachineTwoCompactClock
public import SharpSparseBases.AlgorithmMachinePrefixSelect

/-! Actual H2 original table candidate generation followed by the
shared physical raw argmax and prefix commit. The source prefix owner
is statically aliased to the persistent candidate template prefix;
the complete candidate stream is statically aliased to argmax input.
No host-level copy or precomputed choice. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPrefixStep
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoAllClock TwoAllCandidates TwoCandidateCycle TwoCandidateStatic TwoArgmaxMeaning
abbrev Bank:=TwoAllCandidates.Bank⊕PrefixSelect.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | generate (p:TwoAllCandidates.Phase) | select (p:PrefixSelect.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def prefixTemplate:TwoAllCandidates.Bank:=
  .core (.template ⟨prefixBank,by decide⟩)
def stream:PrefixSelect.Bank:=.argmax RawArgmax.streamBank
def genLayout:Layout TwoAllCandidates.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def selSlot (j:PrefixSelect.Bank):Bank:=
  if j=.pre then .inl prefixTemplate else if j=stream then .inl .out else .inr j
def selLayout:Layout PrefixSelect.Alphabet Alphabet:=⟨⟨selSlot,by
  intro a b h
  by_cases ha:a=PrefixCommit.Bank.pre <;> by_cases hb:b=PrefixCommit.Bank.pre
  · exact ha.trans hb.symm
  · subst a;unfold selSlot at h;rw [ite_eq_left rfl,ite_eq_right hb] at h
    split at h <;> cases h
  · subst b;unfold selSlot at h;rw [ite_eq_right ha,ite_eq_left rfl] at h
    split at h <;> cases h
  · unfold selSlot at h;rw [ite_eq_right ha,ite_eq_right hb] at h
    by_cases h1:a=stream <;> by_cases h2:b=stream
    · exact h1.trans h2.symm
    · rw [ite_eq_left h1,ite_eq_right h2] at h;cases h
    · rw [ite_eq_right h1,ite_eq_left h2] at h;cases h
    · rw [ite_eq_right h1,ite_eq_right h2] at h;exact Sum.inr.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .generate p=>relocate genLayout Phase.generate (fun _=>.select (.argmax (.next false false))) (TwoAllCandidates.machine p)
  | .select p=>relocate selLayout Phase.select (fun _=>.done) (PrefixSelect.machine p)
  | .done=>.halt
def owners (g:TwoAllCandidates.Bank→List Bool) (s:PrefixSelect.Bank→List Bool):Bank→List Bool
  | .inl j=>g j | .inr j=>s j
def parked (s:PrefixSelect.Bank→List Bool):PrefixSelect.Bank→List Bool:=
  fun j=>if j=.pre ∨ j=stream then [] else s j
def ready (w:ℕ):PrefixSelect.Bank→List Bool:=parked (PrefixSelect.input w [1] [] []).stk
def transfer (g:TwoAllCandidates.Bank→List Bool) (s:PrefixSelect.Bank→List Bool):TwoAllCandidates.Bank→List Bool:=
  Function.update (Function.update g .out (s stream)) prefixTemplate (s .pre)

variable {N R r p:ℕ} {Z:Fin 0→Type}
def input (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):Cfg:=
  ⟨some (.generate .next),none,owners (TwoAllCandidates.input T k B l pre hR hr).stk (ready (TwoScoreSource.scaleWidth N B R r))⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | generate p=>rw [machine,relocate_calls];exact TwoAllCandidates.stack_calls p
  | select p=>rw [machine,relocate_calls];exact (PrefixSelect.stack_calls p).trans (by decide)
  | done=>decide

theorem ready_projection (w:ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ) (g:TwoAllCandidates.Bank→List Bool)
    (hpre:g prefixTemplate=PrefixRankAppend.wire pre) (hs:g .out=RawArgmax.wire cs):
    project selLayout (owners g (ready w))=(PrefixSelect.input w [1] cs pre).stk:=by
  funext j
  change ((owners g (ready w) (selSlot j))).map id=_
  rw [List.map_id]
  by_cases hp:j=.pre
  · subst j;rw [selSlot,ite_eq_left rfl];exact hpre
  · by_cases hj:j=stream
    · subst j;rw [selSlot,ite_eq_right hp,ite_eq_left rfl];exact hs
    · rw [selSlot,ite_eq_right hp,ite_eq_right hj]
      change ready w j=_
      simp only [ready,parked,hp,hj,or_self,ite_false]
      cases j with
      | pre=>exact (hp rfl).elim
      | temp=>rfl
      | argmax j=>
        have h:j≠RawArgmax.streamBank:=by intro e;subst j;exact hj rfl
        cases j with
        | raw j=>cases j with
          | inl j=>rfl
          | inr j=>cases j <;> rename_i b <;> cases b <;> first | rfl | exact (h rfl).elim
        | cmp j=>cases j <;> rfl
        | token b=>cases b <;> rfl
        | _=>rfl

theorem transfer_projection (g:TwoAllCandidates.Bank→List Bool) (s:PrefixSelect.Bank→List Bool):
    project selLayout (owners (transfer g s) (parked s))=s:=by
  funext j
  change ((owners (transfer g s) (parked s) (selSlot j))).map id=_
  rw [List.map_id]
  by_cases hp:j=.pre
  · subst j;rw [selSlot,ite_eq_left rfl];simp [owners,transfer]
  · by_cases hj:j=stream
    · subst j;rw [selSlot,ite_eq_right hp,ite_eq_left rfl];simp [owners,transfer,prefixTemplate]
    · rw [selSlot,ite_eq_right hp,ite_eq_right hj];simp [owners,parked,hp,hj]

theorem transfer_frame (g:TwoAllCandidates.Bank→List Bool) (s:PrefixSelect.Bank→List Bool) (w:ℕ):
    ∀ j,(∀ k,j≠selLayout.slot k) → owners (transfer g s) (parked s) j=owners g (ready w) j:=by
  intro j hj
  cases j with
  | inl j=>
    have h1:j≠prefixTemplate:=by intro e;subst j;exact hj .pre rfl
    have h2:j≠TwoCandidateCycle.Bank.out:=by intro e;subst j;exact hj stream rfl
    simp [owners,transfer,Function.update_of_ne h1,Function.update_of_ne h2]
  | inr j=>
    by_cases hp:j=.pre
    · subst j;rfl
    · by_cases hs:j=stream
      · subst j;rfl
      · exfalso;apply hj j;change Sum.inr j=selSlot j;simp [selSlot,hp,hs]


theorem candidate_dims (X B l k:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (i:Fin N)
    (hR:0<R) (hr:0<r) (_hN:0<N) (hNX:N≤X) (hBX:B≤X) (hl:l≤B) (hk:k≤B+1):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∀ j∈(candidate T k B l pre i hR hr).jobs,j.DimBounds [1] (TwoWidthMajorant.base X+V):=by
  intro V j hj
  let pre':Fin (p+1)→Fin N:=Fin.snoc pre i
  let U:=2*initialTwoKCount T k B
  let D:=initialTwoJCount T k B
  change j∈TwoTableLoopSource.generatedJobs false true B V l k U T pre' hR hr++
    TwoTableLoopSource.generatedJobs true false B V l k D T pre' hR hr at hj
  rw [List.mem_append] at hj
  rcases hj with hj|hj
  · rw [TwoTableLoopSource.generatedJobs,List.mem_reverse,List.mem_ofFn] at hj;obtain ⟨n,rfl⟩:=hj
    exact TwoWidthMajorant.job_dims X B V l k U true _ _ hNX hBX hl hk
  · rw [TwoTableLoopSource.generatedJobs,List.mem_reverse,List.mem_ofFn] at hj;obtain ⟨n,rfl⟩:=hj
    exact TwoWidthMajorant.job_dims X B V l k D false _ _ hNX hBX hl hk

def selectorClock (X R r N V preLen:ℕ):ℕ:=
  N*((R*r+R*R*r)*RawScoreLoop.scalarJobPrice (TwoWidthMajorant.base X+V)+2+44*V+4*N+61)+3+
    2*preLen+N+2*V+13

theorem selector_bound (X B l k:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hBX:B≤X) (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B)
    (hk:k≤B+1) (i:Fin N):
    let V:=TwoScoreSource.scaleWidth N B R r
    let cs:=candidates T k B l pre hR hr N le_rfl
    PrefixSelect.price V [1] N cs (TwoColumnSource.ranks pre) i.val≤selectorClock X R r N V (TwoTableJob.prefixWire pre).length:=by
  intro V cs
  have hl:l≤B:=by have h:=hf ⟨0,hN⟩ ⟨0,hN⟩;omega
  let L:=(R*r+R*R*r)*RawScoreLoop.scalarJobPrice (TwoWidthMajorant.base X+V)+2+44*V+4*N+61
  have hp:∀ c∈cs,RawArgmax.headPrice V [1] N c≤L:=by
    intro c hc
    change c∈candidates T k B l pre hR hr N le_rfl at hc
    unfold candidates at hc;rw [List.mem_ofFn] at hc;obtain ⟨j,rfl⟩:=hc
    let c:=candidate T k B l pre j hR hr
    have hvalid:=valid_candidate T k B l pre j hR hr hN (hf j) hk
    have hprice:=RawScoreLoop.uniform_price [1] c.jobs (TwoWidthMajorant.base X+V)
      (fun a ha=>⟨candidate_dims X B l k T pre j hR hr hN hNX hBX hl hk a ha,(hvalid.1.1 a ha).1⟩)
    have hlen:c.jobs.length=R*r+R*R*r:=TwoWidthMajorant.candidate_count T k B l (Fin.snoc pre j) hR hr
    rw [hlen] at hprice
    have htok:c.token.length≤N:=hvalid.2.2
    change RawArgmax.headPrice V [1] N c≤L
    unfold RawArgmax.headPrice L;omega
  have hsum:=TwoSourceClock.sum_le_bound (cs.map (RawArgmax.headPrice V [1] N)) L (by
    intro a ha;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ha;exact hp c hc)
  have hlen:cs.length=N:=by simp [cs,candidates]
  rw [List.length_map,hlen] at hsum
  unfold PrefixSelect.price RawArgmax.price selectorClock
  change _≤N*L+3+2*(TwoTableJob.prefixWire pre).length+N+2*V+13
  have hi:=i.isLt
  have hpre:(PrefixRankAppend.wire (TwoColumnSource.ranks pre)).length=(TwoTableJob.prefixWire pre).length:=rfl
  rw [hpre]
  omega

theorem gen_run (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X)
    (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W) (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W):
    let V:=TwoScoreSource.scaleWidth N B R r
    let cs:=candidates T k B l pre hR hr N le_rfl
    ∃ t≤N*(cycleClock X B V l W T pre+1)+2,∃ g',
      Ticks (TM2.step machine) t (input T k B l pre hR hr)
        ⟨some (.select (.argmax (.next false false))),none,
          owners (TwoCandidateCycle.owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)) (ready V)⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j) ∧
      Bounded g' (A X B V l W T pre):=by
  intro V cs
  obtain ⟨t,ht,g',h,hKeep,hBound⟩:=actual_all_bounded X T k B l pre hR hr hN hNX hRX hrX hBX hf hk W hW hIn
  have hrel:Related genLayout Phase.generate (fun _=>.select (.argmax (.next false false)))
      (TwoAllCandidates.input T k B l pre hR hr) (input T k B l pre hR hr):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((TwoAllCandidates.input T k B l pre hR hr).stk j).map id=_;rw [List.map_id]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next genLayout Phase.generate (fun _=>.select (.argmax (.next false false)))
    TwoAllCandidates.machine machine (fun _=>rfl) h hrel
  have he:u=owners (TwoCandidateCycle.owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)) (ready V):=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp j;change (u (.inl j)).map id=_ at h;rw [List.map_id] at h;exact h
    | inr j=>exact hf _ (by intro k e;cases e)
  subst u;exact ⟨t,ht,g',hu,hKeep,hBound⟩

theorem select_run (V:ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ) (g:TwoAllCandidates.Bank→List Bool)
    (c:RawArgmax.Candidate) (i L:ℕ)
    (hpre:g prefixTemplate=PrefixRankAppend.wire pre) (hs:g .out=RawArgmax.wire cs)
    (hc:∀ a∈cs,a.valid V [1] ∧ a.guard V [1] ∧ a.token.length≤L)
    (hb:(RawArgmax.scan [1] false none cs).2=some c) (hi:c.token=List.replicate i false):
    let sO:=(PrefixSelect.output (RawArgmax.scan [1] false none cs).1 V [1] (pre++[i])).stk
    ∃ t≤PrefixSelect.price V [1] L cs pre i+1,
      Ticks (TM2.step machine) t ⟨some (.select (.argmax (.next false false))),none,owners g (ready V)⟩
        ⟨none,none,owners (transfer g sO) (parked sO)⟩:=by
  intro sO
  obtain ⟨t,ht,h⟩:=PrefixSelect.encoded V [1] L cs pre c i hc hb hi
  have hrel:Related selLayout Phase.select (fun _=>.done) (PrefixSelect.input V [1] cs pre)
    ⟨some (.select (.argmax (.next false false))),none,owners g (ready V)⟩:=⟨rfl,rfl,ready_projection V cs pre g hpre hs⟩
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next selLayout Phase.select (fun _=>.done) PrefixSelect.machine machine (fun _=>rfl) h hrel
  have he:u=owners (transfer g sO) (parked sO):=by
    funext j;by_cases hj:∃ k,j=selLayout.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun (transfer_projection g sO) k
      change (u (selSlot k)).map id=_ at h1
      change ((owners (transfer g sO) (parked sO) (selSlot k))).map id=_ at h2
      rw [List.map_id] at h1 h2
      exact h1.trans h2.symm
    · rw [huf j (fun k e=>hj ⟨k,e⟩)]
      exact (transfer_frame g sO V j (fun k e=>hj ⟨k,e⟩)).symm
  subst u
  exact ⟨t+1,by omega,ticks_join hu (ticks_one rfl)⟩

theorem actual_step (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X)
    (hpl:p+1+l≤B) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B):
    let V:=TwoScoreSource.scaleWidth N B R r
    let W:=TwoFrameBounds.frameSize X N R r p B V l
    ∃ i:Fin N,chooseCountStep (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (occurrenceCount pre)=some i ∧
      ∃ t≤N*(cycleClock X B V l W T pre+1)+2+selectorClock X R r N V (TwoTableJob.prefixWire pre).length+1,
      ∃ z,Ticks (TM2.step machine) t (input T k B l pre hR hr) z ∧ z.l=none ∧ z.var=none ∧
        z.stk (.inl prefixTemplate)=TwoTableJob.prefixWire (Fin.snoc pre i) ∧
        z.stk (.inl .out)=[] ∧
        (∀ j,TwoCandidateRearm.kept j=true→
          z.stk (.inl (.core (.job j)))=(TwoTableCandidate.input T k B l pre hR hr).stk j):=by
  intro V W
  have hf0:∀ j,occurrenceCount pre j+l≤B:=by intro j;have h:=occurrenceCount_le_prefix pre j;omega
  have hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B:=by intro i j;have h:=occurrenceCount_le_prefix (Fin.snoc pre i) j;omega
  have hIn:=TwoFrameBounds.candidate_frame_bound X T k B l pre hR hr hN hNX hBX hf0 hk
  have hW:max R r+1≤W:=by unfold W TwoFrameBounds.frameSize;omega
  let cs:=candidates T k B l pre hR hr N le_rfl
  obtain ⟨i,hi,_⟩:=chooseCountStep_preserves hN (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (occurrenceCount pre)
  have hc:=candidates_valid T k B l pre hR hr hN hf hk
  have hb:(RawArgmax.scan [1] false none cs).2=some (candidate T k B l pre i hR hr):=by
    rw [show cs=candidates T k B l pre hR hr N le_rfl from rfl,chosen_source T k B l pre hR hr hN hJ,hi];rfl
  obtain ⟨t,ht,g',h1,hKeep,hBound⟩:=gen_run X T k B l pre hR hr hN hNX hRX hrX hBX hf hk W hW hIn
  let g:=TwoCandidateCycle.owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)
  have hpre:g prefixTemplate=PrefixRankAppend.wire (TwoColumnSource.ranks pre):=TwoCandidateStatic.input_prefix T k B l pre hR hr
  obtain ⟨u,hu,h2⟩:=select_run V cs (TwoColumnSource.ranks pre) g (candidate T k B l pre i hR hr) i.val N hpre rfl hc hb rfl
  let sO:=(PrefixSelect.output (RawArgmax.scan [1] false none cs).1 V [1] (TwoColumnSource.ranks pre++[i.val])).stk
  let z:Cfg:=⟨none,none,owners (transfer g sO) (parked sO)⟩
  have hprice:=selector_bound X B l k T pre hR hr hN hNX hBX hf hk i
  refine ⟨i,hi,t+u,?_,z,ticks_join h1 h2,rfl,rfl,?_,?_,?_⟩
  · change PrefixSelect.price V [1] N cs (TwoColumnSource.ranks pre) i.val≤selectorClock X R r N V (TwoTableJob.prefixWire pre).length at hprice
    change t≤N*(cycleClock X B V l W T pre+1)+2 at ht
    omega
  · change (transfer g sO) prefixTemplate=_
    rw [transfer,Function.update_self,TwoTableJob.prefixWire,ranks_snoc]
    rfl
  · change (transfer g sO) .out=[]
    rw [transfer,Function.update_of_ne (by decide),Function.update_self]
    change (PrefixCommit.rawOwners (RawArgmax.scan [1] false none cs).1 V [1] [] [] []) RawArgmax.streamBank=[]
    cases (RawArgmax.scan [1] false none cs).1 <;> rfl
  · intro j hj
    change (transfer g sO) (.core (.job j))=_
    rw [transfer,Function.update_of_ne (by intro e;cases e),Function.update_of_ne (by intro e;cases e)]
    exact hKeep j hj
end SharpSparseBases.Algorithm.Binary.TwoPrefixStep
