module
public import SharpSparseBases.AlgorithmMachineTwoPrefixRepeatClock
public import SharpSparseBases.AlgorithmMachinePrefixSelectSource

/-! Ordinary single-tape compilation of the actual repeated H2 prefix
machine. The initial tape contains the literal physical input owners;
the uniform clock charges all rounds, including every generated
candidate and the physical source template decrements. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
set_option synthInstance.maxSize 10000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
noncomputable section
namespace TwoPrefixStep
deriving instance Fintype for Phase
end TwoPrefixStep
namespace TwoPrefixRepeat
deriving instance Fintype for Phase
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open TwoCandidateCycle TwoPrefixReuseClock TwoPrefixRepeatClock TwoCountJobs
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
def start (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B q:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (g:CBank→List Bool):Cfg :=
  cfg .next (source g (template T k B (q-1) pre hR hr) (TwoScoreSource.scaleWidth N B R r) [] [])
    (List.replicate N false) (List.replicate q false)

theorem actual_repeat_one_tape (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X) (hBX:B≤X)
    (q:ℕ) (pre:Fin p→Fin N) (hp:p+q≤B)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B (q-1) pre hR hr).stk j)
    (hgB:Bounded g (scratchMax X)) (L:ℕ)
    (hIn:Bounded (start T k B q pre hR hr g).stk L):
    ∃ w:Fin q→Fin N,selectedCountWord (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) k q (occurrenceCount pre)=some w ∧
      ∃ z:Cfg,∃ z':TapeCfg Alphabet Phase Reg,∃ t≤TwoAllCandidates.tapeClock (q*roundMax X+2) L,
      TrCfg z z' ∧ Ticks (TM1.step (tr machine)) t (packedTape L (start T k B q pre hR hr g)) z' ∧
      z.l=none ∧ z.var=none ∧
      z.stk (.step (.inl TwoPrefixStep.prefixTemplate))=PrefixRankAppend.wire (TwoColumnSource.ranks pre++TwoColumnSource.ranks w) ∧
      (∀ j,TwoCandidateRearm.kept j=true → z.stk (.step (.inl (.core (.job j))))=(TwoTableCandidate.input T k B (q-1) pre hR hr).stk j):=by
  obtain ⟨w,hw,n,hn,z,h,hz,hv,hpre,hKeep⟩:=actual_repeat_bounded X T k B hR hr hN hk hJ hNX hRX hrX hBX q pre hp g hg hgB
  change Ticks (TM2.step machine) n (start T k B q pre hR hr g) z at h
  obtain ⟨z',m,hm,hr',ht⟩:=translate_run machine h (packedTape_related _ _ hIn) _ 5 hIn stack_calls
  refine ⟨w,hw,z,z',m,hm.trans ?_,hr',ht,hz,hv,hpre,hKeep⟩
  unfold TwoAllCandidates.tapeClock
  exact Nat.mul_le_mul hn (by omega)
end TwoPrefixRepeat
end
end SharpSparseBases.Algorithm.Binary
