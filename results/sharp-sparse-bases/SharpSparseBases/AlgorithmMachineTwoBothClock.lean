module
public import SharpSparseBases.AlgorithmMachineTwoLoopSourceClock
public import SharpSparseBases.AlgorithmMachineTwoTableBoth

/-! Actual two-branch loop bounded clock, including the physical
shared output handoff. Bounds on the static original input banks
are explicit and are not bounds on any uncomputed score. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoBothClock
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open TwoTableBoth TwoTableLoopSource TwoLoopClock TwoLoopSourceClock
variable {N R r p:ℕ} {Z:Fin 0→Type}

def c (pair:Bool) (R r:ℕ):ℕ :=
  LocalOdometer.capacity (LocalOdometer.initialState (rad pair R r))
def J (X B V l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N):ℕ :=
  jobBound N r p (TwoCountJobs.width N B) l (TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length
    (TwoTableJob.prefixWire pre).length (RawScoreLoop.packetLimit (TwoWidthMajorant.base X+V))
def branchClock (pair:Bool) (R r W J:ℕ):ℕ:=c pair R r * oneBound TwoFrameRearm.D (W+c pair R r*5*J) (max R r+1) J+1
def branchFinal (pair:Bool) (R r W J:ℕ):ℕ:=W+c pair R r*5*J

theorem after_pair_exact (join pairSign:Bool) (B V l k firstWeight pairWeight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    let left:=branchIn false B V l k firstWeight T pre hR hr [false]
    let q:=branchOut true pairSign B V l k pairWeight T pre hR hr [false]
    let tail:=if join then pairWire pairSign B V l k pairWeight T pre hR hr else [false]
    afterPair join left q=branchIn false B V l k firstWeight T pre hR hr tail:=by
  intro left q tail
  funext j
  by_cases hj:shared join j=true
  · have H:j=tableBank ∨ j=prefixBank ∨ (join=true ∧ j=outputBank):=by simpa [shared] using hj
    rw [afterPair,ite_eq_left hj]
    rcases H with rfl|rfl|⟨rfl,rfl⟩
    · exact jobs_table true pairSign B V l k pairWeight T pre hR hr [false] _
    · exact jobs_prefix true pairSign B V l k pairWeight T pre hR hr [false] _
    · exact generated_stream true pairSign B V l k pairWeight T pre hR hr [false]
  · simp [afterPair,hj]
    have ho:join=true→j≠outputBank:=by intro h e;apply hj;simp [shared,h,e]
    cases j with
    | job j=>
      by_cases h:j=TwoFrameRearm.outBank
      · subst j;cases join <;> first | rfl | exact False.elim (ho rfl rfl)
      · cases j with
        | job j=>
          change initialJob T pre [false] (.job j)=initialJob T pre tail (.job j)
          simp [initialJob,h]
        | table | «prefix» | index _ | saved | other | work=>rfl
    | template j=>rfl
    | od j=>rfl
    | work=>rfl

def bothClock (R r W J:ℕ):ℕ:=
  branchClock true R r W J+branchClock false R r (branchFinal true R r W J) J+1

theorem both_bounded (join pairSign firstSign:Bool) (X B V l k firstWeight pairWeight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hB:B≤X)
    (hf:∀ j,occurrenceCount pre j+l≤B) (hk:k≤B+1) (hV:TwoCountJobs.width N B≤V)
    (hwf:firstWeight<2^V) (hwp:pairWeight<2^V)
    (W:ℕ) (hW:max R r+1≤W) (hI:Bounded (initialJob T pre [false]) W)
    (hTmp:∀ side j,((template side B V l k (if side then pairWeight else firstWeight) T pre hR hr) j).length≤W):
    ∃ t≤bothClock R r W (J X B V l T pre),Ticks (TM2.step (machine join pairSign firstSign)) t
      (input join B V l k firstWeight pairWeight T pre hR hr)
      (output join pairSign firstSign B V l k firstWeight pairWeight T pre hR hr):=by
  let left:=branchIn false B V l k firstWeight T pre hR hr [false]
  let right:=branchIn true B V l k pairWeight T pre hR hr [false]
  let q:=branchOut true pairSign B V l k pairWeight T pre hR hr [false]
  let tail:=if join then pairWire pairSign B V l k pairWeight T pre hR hr else [false]
  let nextIn:=branchIn false B V l k firstWeight T pre hR hr tail
  let final:=branchOut false firstSign B V l k firstWeight T pre hR hr tail
  let J0:=J X B V l T pre
  let W2:=branchFinal true R r W J0
  obtain ⟨t,hbt,h,hGrow⟩:=actual_loop_bounded true pairSign X B V l k pairWeight T pre hR hr [false] hN hNX hB hf hk hV hwp W hW hI (fun j=>hTmp true j)
  have ht:=pair_run join pairSign firstSign left right q t h
  have hW2:W≤W2:=by unfold W2 branchFinal;omega
  have htail:tail.length≤W2:=by
    cases join
    · change 1≤W2;omega
    · change (pairWire pairSign B V l k pairWeight T pre hR hr).length≤W2
      have h:=hGrow TwoFrameRearm.outBank
      have he:=generated_stream true pairSign B V l k pairWeight T pre hR hr [false]
      change (actualJobs true pairSign B V l k pairWeight T pre hR hr [false] (c true R r) TwoFrameRearm.outBank).length≤W2 at h
      rw [show c true R r=count true R r from rfl,he] at h
      exact h
  have hI2:Bounded (initialJob T pre tail) W2:=by
    intro j
    by_cases hj:j=TwoFrameRearm.outBank
    · subst j;exact htail
    · have h:=hI j
      have he:initialJob T pre tail j=initialJob T pre [false] j:=by simp [initialJob,hj]
      rw [he];exact h.trans hW2
  obtain ⟨u,hbu,hu,_⟩:=actual_loop_bounded false firstSign X B V l k firstWeight T pre hR hr tail hN hNX hB hf hk hV hwf W2 (hW.trans hW2) hI2
    (fun j=>(hTmp false j).trans hW2)
  have he:afterPair join left q=nextIn:=after_pair_exact join pairSign B V l k firstWeight pairWeight T pre hR hr
  change Ticks (TM2.step (TwoTableLoop.machine false firstSign)) u ⟨some TwoTableLoop.start,none,nextIn⟩ ⟨none,none,final⟩ at hu
  rw [←he] at hu
  refine ⟨t+(u+1),?_,ticks_join ht (first_run join pairSign firstSign left q final u hu)⟩
  change t≤branchClock true R r W J0 at hbt
  change u≤branchClock false R r W2 J0 at hbu
  unfold bothClock;change _≤branchClock true R r W J0+branchClock false R r W2 J0+1
  omega
end SharpSparseBases.Algorithm.Binary.TwoBothClock
