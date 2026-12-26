module
public import SharpSparseBases.AlgorithmMachineTwoCandidateClock

/-! Uniform actual candidate cycle clock. The previous scratch frame
is bounded by the source generator's physical run-growth theorem;
rearming returns to the same original static input before each
candidate. No exponential recurrence in the rank count. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllClock
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateCycle TwoCandidateStatic TwoBothClock TwoCandidateClock
variable {N R r p:ℕ} {Z:Fin 0→Type}

theorem one_mono (D U W W' J J':ℕ) (hw:W≤W') (hj:J≤J'):
    TwoLoopClock.oneBound D W U J≤TwoLoopClock.oneBound D W' U J':=by
  unfold TwoLoopClock.oneBound
  have h1:=Nat.mul_le_mul_left D (show W+1≤W'+1 by omega)
  have h2:=Nat.mul_le_mul_left D (show 2*W+4≤2*W'+4 by omega)
  omega
theorem branch_mono (b:Bool) (R r W W' J J':ℕ) (hw:W≤W') (hj:J≤J'):
    branchClock b R r W J≤branchClock b R r W' J':=by
  unfold branchClock
  have h:=Nat.mul_le_mul_left (c b R r*5) hj
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (one_mono _ _ _ _ _ _ (by omega) hj)) 1
theorem generator_mono (R r W W' V J J':ℕ) (hw:W≤W') (hj:J≤J'):
    generatorClock R r W V J≤generatorClock R r W' V J':=by
  unfold generatorClock bothClock
  have hWA:W+5*(4*V+6)≤W'+5*(4*V+6):=by omega
  have h1:=branch_mono true R r _ _ J J' hWA hj
  have hG:branchFinal true R r (W+5*(4*V+6)) J≤branchFinal true R r (W'+5*(4*V+6)) J':=by
    unfold branchFinal
    have h:=Nat.mul_le_mul_left (c true R r*5) hj
    omega
  have h2:=branch_mono false R r _ _ J J' hG hj
  omega

theorem prefix_len (pre:Fin p→Fin N) (i:Fin N):
    (TwoTableJob.prefixWire (Fin.snoc pre i)).length=(TwoTableJob.prefixWire pre).length+i.val+2:=by
  unfold TwoTableJob.prefixWire
  rw [ranks_snoc]
  simp [PrefixRankAppend.wire,Recount.addrWire]
  omega

-- Bound the actual extended-prefix job without increasing any other
-- source dimension; the two extra rank markers are charged explicitly.
def JU (X B V l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N):ℕ :=
  TwoLoopSourceClock.jobBound N r (p+1) (TwoCountJobs.width N B) l
    (TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length ((TwoTableJob.prefixWire pre).length+N+2)
    (RawScoreLoop.packetLimit (TwoWidthMajorant.base X+V))
theorem J_le (X B V l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (i:Fin N):
    J X B V l T (Fin.snoc pre i)≤JU X B V l T pre:=by
  unfold J JU TwoLoopSourceClock.jobBound
  rw [prefix_len]
  have h:=i.isLt
  omega

theorem candidate_input_bound (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (i:Fin N)
    (hR:0<R) (hr:0<r) (W:ℕ) (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W):
    Bounded (TwoTableCandidate.input T k B l (Fin.snoc pre i) hR hr).stk (W+N+2):=by
  intro j;by_cases hj:j=prefixBank
  · subst j;rw [input_prefix,prefix_len]
    have h:=hIn prefixBank
    rw [input_prefix] at h
    have hi:=i.isLt;omega
  · rw [←input_static T k B l pre (Fin.snoc pre i) hR hr j hj]
    exact (hIn j).trans (by omega)

def G (X B V l W:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N):ℕ :=
  generatorClock R r (W+N+2) V (JU X B V l T pre)
def A (X B V l W:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N):ℕ :=
  W+N+2+5*G X B V l W T pre

theorem generator_uniform (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (i:Fin N) (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hB:B≤X)
    (hf:∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W)
    (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∃ t≤G X B V l W T pre,Ticks (TM2.step TwoTableCandidate.machine) t
      (TwoTableCandidate.input T k B l (Fin.snoc pre i) hR hr)
      (TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr) ∧
      Bounded (TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk (A X B V l W T pre):=by
  intro V
  have hI:=candidate_input_bound T k B l pre i hR hr W hIn
  obtain ⟨t,ht,h⟩:=generator_bounded X T k B l (Fin.snoc pre i) hR hr hN hNX hB hf hk (W+N+2) (by omega) hI
  have ht':t≤G X B V l W T pre:=ht.trans (generator_mono R r _ _ V _ _ le_rfl (J_le X B V l T pre i))
  have hGrow:=run_bound TwoTableCandidate.machine h (W+N+2) 5 hI TwoTableCandidate.stack_calls
  refine ⟨t,ht',h,?_⟩
  intro j;have h:=hGrow j;unfold A;omega

theorem generate_stage_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (i:Fin N) (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hB:B≤X)
    (hf:∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W) (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W)
    (tmpl:TwoCandidateRearm.Scratch→List Bool) (rank out:List Bool):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∃ t≤G X B V l W T pre,Ticks (TM2.step machine) t
      (cfg (.generate (.copy false (.read true))) (TwoTableCandidate.input T k B l (Fin.snoc pre i) hR hr).stk tmpl rank [] [] [] out)
      (cfg (.copy true .take) (TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk tmpl rank [] [] [] out) ∧
      Bounded (TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk (A X B V l W T pre):=by
  intro V
  obtain ⟨t,ht,h,hEnd⟩:=generator_uniform X T k B l pre i hR hr hN hNX hB hf hk W hW hIn
  refine ⟨t,ht,?_,hEnd⟩
  apply exact_stage genLayout Phase.generate (.copy true .take) TwoTableCandidate.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change ((TwoTableCandidate.input T k B l (Fin.snoc pre i) hR hr).stk j).map id=_;simp
  · funext j;change ((TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk j).map id=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | core j=>cases j with
      | job j=>exact (hj j rfl).elim
      | _=>rfl
    | _=>rfl

def cycleClock (X B V l W:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N):ℕ :=
  TwoCandidateRearm.D*(A X B V l W T pre+1)+1+
  TwoCandidateRearm.D*(2*W+4)+1+1+
  (4*N+6)+(2*(TwoTableJob.prefixWire pre).length+N+9)+G X B V l W T pre+
  (2*TwoWidthMajorant.candidateMajorant X V+N+7)+1

theorem actual_cycle_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (i:Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hB:B≤X)
    (hf:∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W) (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W)
    (g:CBank→List Bool) (out:List Bool)
    (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j)
    (hgB:Bounded g (A X B (TwoScoreSource.scaleWidth N B R r) l W T pre)):
    let V:=TwoScoreSource.scaleWidth N B R r
    let gO:=(TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk
    ∃ t≤cycleClock X B V l W T pre,Ticks (TM2.step machine) t
      (cfg start g (template T k B l pre hR hr) (List.replicate i.val false) [] [] [] out)
      ⟨none,none,owners gO
        (template T k B l pre hR hr) (List.replicate i.val false) [] [] [] ((candidate T k B l pre i hR hr).wire++out)⟩ ∧
      Bounded gO (A X B V l W T pre):=by
  intro V gO
  let tmpl:=template T k B l pre hR hr
  let gI:=(TwoTableCandidate.input T k B l pre hR hr).stk
  let rank:=List.replicate i.val false
  have h1:=rearm_run g tmpl rank out
  rw [restored T k B l pre hR hr g hg] at h1
  have h2:=copy_run false gI tmpl rank out
  have h3:=append_run gI tmpl (TwoColumnSource.ranks pre) i.val out (input_prefix T k B l pre hR hr)
  rw [prefix_extend T k B l pre i hR hr] at h3
  obtain ⟨t,ht,h4,hEnd⟩:=generate_stage_bounded X T k B l pre i hR hr hN hNX hB hf hk W hW hIn tmpl rank out
  have h5:=copy_run true gO tmpl rank out
  have h6:=packet_run gO tmpl i.val (candidate T k B l pre i hR hr) rfl
    (TwoTableCandidate.actual_stream T k B l (Fin.snoc pre i) hR hr) out
  have hall:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6
  have hd:TwoCandidateRearm.drainPrice g≤TwoCandidateRearm.D*(A X B V l W T pre+1)+1:=by
    unfold TwoCandidateRearm.drainPrice
    simpa using TwoLoopClock.drain_price ⟨0,TwoCandidateRearm.nonempty_scratch⟩
      (fun j=>g (TwoCandidateRearm.scratchEquiv.symm j).val) (A X B V l W T pre) (fun j=>hgB _)
  have hc:TwoCandidateRearm.copyPrice false tmpl (fun _=>[])≤TwoCandidateRearm.D*(2*W+4)+1:=by
    unfold TwoCandidateRearm.copyPrice
    apply le_trans (TwoLoopClock.copy_price (TwoCandidateRearm.routeFin false) ⟨0,TwoCandidateRearm.nonempty_scratch⟩
      (fun j=>TwoCandidateRearm.sourceWords tmpl (fun _=>[]) (TwoCandidateRearm.sourceEquiv.symm j)) W ?_) (by simp)
    intro j
    cases h:TwoCandidateRearm.sourceEquiv.symm j with
    | inl j=>exact hIn j.val
    | inr j=>simp [TwoCandidateRearm.sourceWords]
  have hPacket:(gO packetBank).length≤TwoWidthMajorant.candidateMajorant X V:=by
    have h:=TwoWidthMajorant.candidate_record_bound X B l k i.val T (Fin.snoc pre i) hR hr hN hNX hRX hrX hB
      (i.isLt.le.trans hNX) hf hk
    change (candidate T k B l pre i hR hr).wire.length≤_ at h
    have hh:=TwoTableCandidate.actual_stream T k B l (Fin.snoc pre i) hR hr
    rw [show gO=(TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk from rfl,packetBank,hh]
    apply le_trans _ h
    simp [candidate,RawArgmax.Candidate.wire]
    omega
  refine ⟨_,?_,ticks_join hall (ticks_one rfl),hEnd⟩
  unfold cycleClock
  have hi:i.val≤N:=i.isLt.le
  have hlen:rank.length=i.val:=List.length_replicate
  change t≤G X B V l W T pre at ht
  have hp:(PrefixRankAppend.wire (TwoColumnSource.ranks pre)).length=(TwoTableJob.prefixWire pre).length:=rfl
  rw [hlen,hp]
  omega


theorem cycle_relocated (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (i:Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hB:B≤X)
    (hf:∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W) (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W)
    (g:CBank→List Bool) (out:List Bool)
    (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j)
    (hgB:Bounded g (A X B (TwoScoreSource.scaleWidth N B R r) l W T pre)):
    let V:=TwoScoreSource.scaleWidth N B R r
    let gO:=(TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk
    ∃ t≤cycleClock X B V l W T pre,Ticks (TM2.step TwoAllCandidates.machine) t
      (TwoAllCandidates.state (.cycle start) g (template T k B l pre hR hr) i.val out)
      (TwoAllCandidates.state .next gO (template T k B l pre hR hr) i.val ((candidate T k B l pre i hR hr).wire++out)) ∧
      Bounded gO (A X B V l W T pre):=by
  intro V gO
  obtain ⟨t,ht,h,hEnd⟩:=actual_cycle_bounded X T k B l pre i hR hr hN hNX hRX hrX hB hf hk W hW hIn g out hg hgB
  have hb:Related TwoAllCandidates.layout TwoAllCandidates.Phase.cycle (fun _=>.next)
      (cfg start g (template T k B l pre hR hr) (List.replicate i.val false) [] [] [] out)
      (TwoAllCandidates.state (.cycle start) g (template T k B l pre hR hr) i.val out):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (_:List Bool).map id=_;rw [List.map_id];rfl
  obtain ⟨u,hu,hp,_⟩:=halt_to_next TwoAllCandidates.layout TwoAllCandidates.Phase.cycle (fun _=>.next)
    TwoCandidateCycle.machine TwoAllCandidates.machine (fun _=>rfl) h hb
  have he:u=owners gO (template T k B l pre hR hr) (List.replicate i.val false) [] [] [] ((candidate T k B l pre i hR hr).wire++out):=by
    funext j;have h:=congrFun hp j;change (u j).map id=_ at h;rw [List.map_id] at h;exact h
  subst u;exact ⟨t,ht,hu,hEnd⟩

theorem loop_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hB:B≤X)
    (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W) (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W)
    (n:ℕ) (hn:n≤N) (g:CBank→List Bool) (out:List Bool)
    (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j)
    (hgB:Bounded g (A X B (TwoScoreSource.scaleWidth N B R r) l W T pre)):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∃ t≤n*(cycleClock X B V l W T pre+1)+2,∃ g',
      Ticks (TM2.step TwoAllCandidates.machine) t (TwoAllCandidates.state .next g (template T k B l pre hR hr) n out)
      ⟨none,none,owners g' (template T k B l pre hR hr) [] [] [] []
        ((TwoAllCandidates.candidates T k B l pre hR hr n hn).flatMap RawArgmax.Candidate.wire++out)⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j) ∧
      Bounded g' (A X B V l W T pre):=by
  intro V
  induction n generalizing g out with
  | zero=>
    refine ⟨2,by simp,g,?_,hg,hgB⟩
    have h:=ticks_join (ticks_one (TwoAllCandidates.pop_zero .next (.inl rfl) g (template T k B l pre hR hr) out))
      (ticks_one (show TM2.step TwoAllCandidates.machine (TwoAllCandidates.state .done g (template T k B l pre hR hr) 0 out)=
        some ⟨none,none,owners g (template T k B l pre hR hr) [] [] [] [] out⟩ from rfl))
    simpa [TwoAllCandidates.candidates] using h
  | succ n ih=>
    let i:Fin N:=⟨n,by omega⟩
    let g':=(TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk
    let out':=(candidate T k B l pre i hR hr).wire++out
    have h1:=ticks_one (TwoAllCandidates.pop_succ .next (.inl rfl) g (template T k B l pre hR hr) n out)
    obtain ⟨t,ht,h2,hEnd⟩:=cycle_relocated X T k B l pre i hR hr hN hNX hRX hrX hB (hf i) hk W hW hIn g out hg hgB
    obtain ⟨u,hu,g'',h3,hg',hgB'⟩:=ih (by omega) g' out' (preserved T k B l pre i hR hr) hEnd
    refine ⟨1+t+u,?_,g'',?_,hg',hgB'⟩
    · rw [Nat.add_mul,Nat.one_mul]
      change t≤cycleClock X B V l W T pre at ht
      omega
    · rw [TwoAllCandidates.candidates_succ T k B l pre hR hr n hn,List.flatMap_append]
      simpa [out',i,List.append_assoc,g'] using ticks_join (ticks_join h1 h2) h3

theorem actual_all_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hB:B≤X)
    (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W) (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W):
    let V:=TwoScoreSource.scaleWidth N B R r
    let g:=(TwoTableCandidate.input T k B l pre hR hr).stk
    ∃ t≤N*(cycleClock X B V l W T pre+1)+2,∃ g',
      Ticks (TM2.step TwoAllCandidates.machine) t (TwoAllCandidates.state .next g (template T k B l pre hR hr) N [false])
      ⟨none,none,owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire (TwoAllCandidates.candidates T k B l pre hR hr N le_rfl))⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=g j) ∧ Bounded g' (A X B V l W T pre):=by
  intro V g
  refine loop_bounded X T k B l pre hR hr hN hNX hRX hrX hB hf hk W hW hIn N le_rfl g [false] (fun _ _=>rfl) ?_
  intro j;exact (hIn j).trans (by unfold A;omega)

end SharpSparseBases.Algorithm.Binary.TwoAllClock
