module
public import SharpSparseBases.AlgorithmMachineTwoDirectOuterStages

/-! Actual repeated direct finite-50 loop with immutable retained
scratch template. Source rearm equality is supplied by a separate
exact static-layout theorem; every refresh itself is charged physical
drain/fanout. Fuel decreases by a literal pop and residual by actual
positive-mark feedback. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectOuter
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource TwoDirectFeedback
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
local instance hEq3:DecidableEq H:=TwoDirectOuter.hEq
local instance hFinite3:Fintype H:=TwoDirectOuter.hFinite
variable {N r:ℕ}
def answer (valid:Bool) (T:TwoTable N r N) (x:Fin N) (n:ℕ) (S:Finset (Fin r)) (cur old:TwoBox N N):TwoBox N N:=
  if valid then TwoCompletionCompare.minBox old (directComplete T x n S cur) else directComplete T x n S cur
theorem answer_step (T:TwoTable N r N) (x:Fin N) (n:ℕ) (S:Finset (Fin r)) (cur old:TwoBox N N) (valid:Bool)
    (hS:S.Nonempty) (best:TwoTrial N r N) (hb:bestTrial S (ts T x S)=some best):
    answer valid T x (n+1) S cur old=
      answer true T x n (S\best.marks) (unionGridBox cur best.box) (TwoDirectRoundHost.nextBest T S x cur old valid):=by
  have he:S≠∅:=Finset.ne_empty_iff_nonempty.mpr hS
  have hs:bestTrial S (directResidualTrials T x S)=some best:=hb
  cases valid
  · simp [answer,directComplete,he,hs,TwoDirectRoundHost.nextBest,TwoCompletionCompare.minBox]
  · simp only [answer,ite_true,directComplete,he,ite_false,hs,TwoDirectRoundHost.nextBest]
    rw [TwoCompletionCompare.min_assoc]
    rfl
theorem card_decreases (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r)) (hS:S.Nonempty)
    (best:TwoTrial N r N) (hb:bestTrial S (ts T x S)=some best):
    (S\best.marks).card<S.card:=by
  obtain ⟨t,ht,_,hp,_⟩:=bestTrial_correct S (ts T x S) (residualTrial_fallback T x S hS)
  have e:t=best:=Option.some.inj (ht.symm.trans hb)
  subst t
  have hsub:S\best.marks⊆S:=Finset.sdiff_subset
  have hproper:S\best.marks⊂S:=by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
    intro he
    obtain ⟨a,ha⟩:=Finset.card_pos.mp hp
    have h:=Finset.mem_inter.mp ha
    have hn:a∈S\best.marks:=he.symm ▸ h.1
    exact (Finset.mem_sdiff.mp hn).2 h.2
  exact Finset.card_lt_card hproper
theorem answer_zero (T:TwoTable N r N) (x:Fin N) (cur old:TwoBox N N) (valid:Bool):
    answer valid T x 0 ∅ cur old=terminalBest true valid T x cur old:=by rfl
theorem answer_empty (T:TwoTable N r N) (x:Fin N) (n:ℕ) (cur old:TwoBox N N) (valid:Bool):
    answer valid T x (n+1) ∅ cur old=terminalBest false valid T x cur old:=by
  simp [answer,directComplete,terminalBest,terminalChoice]
def refreshUpper (X w:ℕ):ℕ:=TwoDirectRoundHost.inputMax X w+5*TwoDirectRoundHost.clockMax X w
def refreshClock (X w V:ℕ):ℕ:=Fintype.card H*(refreshUpper X w+1)+1+(Fintype.card H*(2*V+4)+3)
def cycleClock (X w V:ℕ):ℕ:=1+(2*X+3)+1+TwoDirectRoundHost.clockMax X w+refreshClock X w V
def terminalClock (X:ℕ):ℕ:=1+(2*X+3)+1+TwoCompletionLedger.price (2*X) X X (2*X)+1
def loopClock (X w V n:ℕ):ℕ:=n*cycleClock X w V+terminalClock X
def templateFits (keep:H→Bool) (template:H→List Bool) (V:ℕ):Prop:=
  ∀k,keep k=false→(template k).length≤V
def rearmCorrect (keep:H→Bool) (template:H→List Bool) (T:TwoTable N r N) (x:Fin N) (w:ℕ):Prop:=
  ∀side S cur old valid best,
    StaticFrameRefresh.refreshed keep (TwoDirectRoundHost.output side T S x w cur old valid best).stk template=
      (TwoDirectRoundHost.input (!side) T (S\best.marks) x w (unionGridBox cur best.box)
        (TwoDirectRoundHost.nextBest T S x cur old valid) true).stk
theorem run (keep:H→Bool) (template:H→List Bool) (X J w V:ℕ) (T:TwoTable N r N) (x:Fin N)
    (hw:AxisCompactWidth.pivotWidth 0 J X≤w) (hwpos:0<w) (hP:X<2^w)
    (hNX:N≤X) (hrX:r≤X) (hN:0<N) (hD:0<StaticFrameRefresh.D keep)
    (hV:templateFits keep template V) (hCorrect:rearmCorrect keep template T x w)
    (n:ℕ) (S:Finset (Fin r)) (hcard:S.card≤n) (side:Bool) (cur old:TwoBox N N) (valid:Bool):
    ∃ t≤loopClock X w V n,∃ z,
      Ticks (TM2.step (machine keep)) t
        (cfg (some (.head side)) none (TwoDirectRoundHost.input side T S x w cur old valid).stk
          (StaticFrameRefresh.source keep template) (List.replicate n false) (terminalSeedRow x) (terminalSeedCol N))
        z ∧ z.l=none ∧ z.var=none ∧ z.stk bestKey=Recount.sourceRow (order N) (answer valid T x n S cur old):=by
  let src:=StaticFrameRefresh.source keep template
  let row:=terminalSeedRow x
  let col:=terminalSeedCol N
  have hL:TwoCompletionLedger.price (2*N) N N (2*N)≤TwoCompletionLedger.price (2*X) X X (2*X):=by
    unfold TwoCompletionLedger.price;gcongr
  induction n generalizing S side cur old valid with
  | zero=>
    have h0:S=∅:=Finset.card_eq_zero.mp (by omega)
    subst S
    let host:=(TwoDirectRoundHost.input side T ∅ x w cur old valid).stk
    have h1:=head_zero keep side host src row col
    obtain ⟨t,ht,z,h2,hz,hv,hb⟩:=terminal_stage keep side true T x w cur old valid src []
    refine ⟨1+t,?_,z,ticks_join h1 h2,hz,hv,?_⟩
    · simp [loopClock,terminalClock];omega
    · rw [answer_zero];exact hb
  | succ n ih=>
    let host:=(TwoDirectRoundHost.input side T S x w cur old valid).stk
    let fuel:=List.replicate n false
    have h1:=head_succ keep side host src fuel row col
    have h2:=check_run keep side host src fuel row col
    have hmask:host (.inl (TwoDirectRoundHost.residualKey side))=Bitmap.mask S:=TwoDirectRoundHost.residual_exact side T S cur [false]
    rw [hmask] at h2
    dsimp only at h2
    rw [Bitmap.mask_length,ResidualCheck.bitmap_any] at h2
    by_cases hS:S.Nonempty
    · simp only [hS,decide_true] at h2
      have h3:=dispatch keep side true host src fuel row col
      obtain ⟨best,hbest,t,ht,h4⟩:=TwoDirectRoundHost.actual X J w side T S x cur old valid hw hwpos hP hNX hrX hN hS
      let next:=(TwoDirectRoundHost.output side T S x w cur old valid best)
      have ht':t≤TwoDirectRoundHost.clockMax X w:=ht.trans (TwoDirectRoundHost.clock_le X w T S x hNX hrX)
      have h5:=round_stage keep side _ next t rfl rfl rfl rfl h4 src fuel row col
      have hU:∀k,keep k=false→(next.stk k).length≤refreshUpper X w:=by
        intro k hk
        have hA:=TwoDirectRoundHost.input_bound side X w T S x cur old valid hNX hrX k
        have hB:=run_bound_at TwoDirectRoundHost.machine h4 5 TwoDirectRoundHost.calls k
        change (next.stk k).length≤_ at hB
        unfold refreshUpper
        omega
      obtain ⟨q,hq,h6⟩:=refresh_stage keep (!side) next.stk template (refreshUpper X w) V hD hU hV fuel row col
      have hNext:=hCorrect side S cur old valid best
      change StaticFrameRefresh.refreshed keep next.stk template=_ at hNext
      rw [hNext] at h6
      have hcard':(S\best.marks).card≤n:=by have h:=card_decreases T x S hS best hbest;omega
      obtain ⟨p,hp,z,h7,hz,hv,hb⟩:=ih (S\best.marks) hcard' (!side) (unionGridBox cur best.box)
          (TwoDirectRoundHost.nextBest T S x cur old valid) true
      refine ⟨1+(2*r+3)+1+t+q+p,?_,z,?_,hz,hv,?_⟩
      · have hcy:1+(2*r+3)+1+t+q≤cycleClock X w V:=by
          unfold cycleClock refreshClock
          omega
        calc
          _≤cycleClock X w V+loopClock X w V n:=Nat.add_le_add hcy hp
          _=loopClock X w V (n+1):=by unfold loopClock;rw [Nat.add_mul,Nat.one_mul];omega
      · simpa [fuel,host,src,row,col,List.replicate_succ] using
          ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h5) h6) h7
      · rw [answer_step T x n S cur old valid hS best hbest];exact hb
    · have he:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simp only [Finset.not_nonempty_empty,decide_false] at h2
      have h3:=dispatch keep side false host src fuel row col
      obtain ⟨p,hp,z,h4,hz,hv,hb⟩:=terminal_stage keep side false T x w cur old valid src fuel
      refine ⟨1+(2*r+3)+1+p,?_,z,?_,hz,hv,?_⟩
      · unfold loopClock terminalClock
        omega
      · simpa [fuel,host,src,row,col,List.replicate_succ] using ticks_join (ticks_join (ticks_join h1 h2) h3) h4
      · rw [answer_empty];exact hb
end SharpSparseBases.Algorithm.Binary.TwoDirectOuter
