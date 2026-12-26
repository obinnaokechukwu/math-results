module
public import SharpSparseBases.AlgorithmMachineTwoAllClock
public import SharpSparseBases.AlgorithmMachineRawScoreTape

/-! Genuine ordinary one-tape compiler of the actual h2 source
candidate generator. Finite control and tape support are explicit;
the polynomial clock includes the literal physical initial frame. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
set_option synthInstance.maxSize 10000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
noncomputable section
namespace HistogramCountWord
deriving instance Fintype for Phase
end HistogramCountWord
namespace TwoKindRead
deriving instance Fintype for Phase
end TwoKindRead
namespace TwoColumnRows
deriving instance Fintype for Phase
end TwoColumnRows
namespace TwoRowMasks
deriving instance Fintype for Phase
end TwoRowMasks
namespace TwoSourceRow
deriving instance Fintype for Phase
end TwoSourceRow
namespace TwoJobPack
deriving instance Fintype for Phase
end TwoJobPack
namespace TwoSourceJob
deriving instance Fintype for Phase
end TwoSourceJob
namespace TwoTableRead
deriving instance Fintype for Phase
end TwoTableRead
namespace TwoTableJob
deriving instance Fintype for Phase
end TwoTableJob
namespace TwoFrameRearm
deriving instance Fintype for Phase
end TwoFrameRearm
namespace TwoTableLoop
deriving instance Fintype for Phase
end TwoTableLoop
namespace TwoTableBoth
deriving instance Fintype for Phase
end TwoTableBoth
namespace TwoTableCandidate
deriving instance Fintype for Phase
end TwoTableCandidate
namespace TwoCandidateRearm
deriving instance Fintype for Phase
end TwoCandidateRearm
namespace TwoCandidateCycle
deriving instance Fintype for Phase
end TwoCandidateCycle
namespace TwoAllCandidates
deriving instance Fintype for Phase
end TwoAllCandidates
namespace TwoAllCandidates
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoCandidateCycle TwoAllClock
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

variable {N R r p:ℕ} {Z:Fin 0→Type}
def input (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):Cfg :=
  state .next (TwoTableCandidate.input T k B l pre hR hr).stk (template T k B l pre hR hr) N [false]

theorem frame_bound (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (W:ℕ)
    (hW:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W):
    Bounded (input T k B l pre hR hr).stk (W+N+1):=by
  intro j
  cases j with
  | core j=>cases j with
    | job j=>exact (hW j).trans (by omega)
    | template j=>exact (hW j.val).trans (by omega)
    | rank _ | work=>simp [input,state,owners,TwoCandidateRearm.owners]
  | rank=>simp [input,state,owners];omega
  | rankCopy | temp | work | out=>simp [input,state,owners]

def tapeClock (T L:ℕ):ℕ:=T*(1+5*(2*(L+5*T)+3))
theorem actual_all_one_tape (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hB:B≤X)
    (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W) (hIn:Bounded (TwoTableCandidate.input T k B l pre hR hr).stk W):
    let V:=TwoScoreSource.scaleWidth N B R r
    let clock:=N*(cycleClock X B V l W T pre+1)+2
    ∃ g',∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock clock (W+N+1),
      TrCfg ⟨none,none,owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire (candidates T k B l pre hR hr N le_rfl))⟩ z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (W+N+1) (input T k B l pre hR hr)) z ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j):=by
  intro V clock
  obtain ⟨n,hn,g',h,hKeep,_⟩:=actual_all_bounded X T k B l pre hR hr hN hNX hRX hrX hB hf hk W hW hIn
  have hB:=frame_bound T k B l pre hR hr W hIn
  obtain ⟨z,m,hm,hr',hT⟩:=translate_run machine h (packedTape_related _ _ hB) _ 5 hB stack_calls
  refine ⟨g',z,m,hm.trans ?_,hr',hT,hKeep⟩
  unfold tapeClock
  change n*(1+5*(2*(W+N+1+n*5)+3))≤clock*(1+5*(2*(W+N+1+5*clock)+3))
  change n≤clock at hn
  exact Nat.mul_le_mul hn (by omega)
end TwoAllCandidates
end
end SharpSparseBases.Algorithm.Binary
