module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixFlags
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixFlags
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorPrefixInput DescriptorCandidateCycle
open SharpSparseBases.Algorithm
theorem neg_flag (J:ℤ):(!decide (0≤J)||!decide (0<J.natAbs))=decide (0≤(-(J:ℚ)).num):=by
  have hnum:(-(J:ℚ)).num=-J:=by simp
  rw [hnum]
  by_cases h:J=0
  · subst J;decide
  · have hn:0<J.natAbs:=by omega
    by_cases hp:0≤J
    · simp [hp,hn];omega
    · simp [hp];omega
theorem common_flag (K:ℕ):decide (0≤(K:ℚ).num)=true:=by simp
theorem scan_source {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (a:Fin N) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let common:=DescriptorActualTerms.common B g k I marks
    let w:=source I marks y c g k hR hP hK
    let s:=(DescriptorPrefixPreparedRun.input w).stk
    Ticks (TM2.step machine) (4*V+9)
      (cfg (some .start) (some (decide (0≤J))) s)
      (cfg (some (.prefix (decide (0≤J)) (decide (0<J.natAbs)) (decide (0<common)) (.fan fanStart))) none s):=by
  intro V J common w s
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  have hRpos:0<R:=Nat.zero_lt_of_lt y.isLt
  obtain ⟨_,_,hCfit,hJfit⟩:=WeightedScale.source_fits (b:=B) hN hRpos g k I marks
  change common<2^V at hCfit
  change J.natAbs<2^V at hJfit
  have hj:owners s (wordKey false)=(bits V J.natAbs).reverse:=by
    change w ((Fintype.equivFin Source).symm ((Fintype.equivFin Source) Source.jmag))=_
    rw [Equiv.symm_apply_apply];rfl
  have hk:owners s (wordKey true)=(bits V common).reverse:=by
    change w ((Fintype.equivFin Source).symm ((Fintype.equivFin Source) Source.common))=_
    rw [Equiv.symm_apply_apply];rfl
  have h:=flags_run s (decide (0≤J)) _ _ hj hk
  rw [List.length_reverse,List.length_reverse,bits_length,bits_length,WordNonzero.reverse_any,WordNonzero.reverse_any,
    WordNonzero.any_value,WordNonzero.any_value,value_bits hJfit,value_bits hCfit] at h
  convert h using 1;omega
theorem encoded_source {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let w:=source I marks y c g k hR hP hK
    let U:=outputP X
    ∃ word:List (ColumnToken B N),word.length=B ∧
      chooseScore (signedTerms B g k I marks) [] (columnSupports B N)=some word ∧
      ∃ n≤4*V+11+fanPrice w+B*DescriptorPrefixRepeat.roundP X U,∃ s:PBank→List Bool,
      Ticks (TM2.step machine) n
        (cfg (some .start) (some (decide (0≤J))) (DescriptorPrefixPreparedRun.input w).stk)
        (cfg none none (DescriptorPrefixPreparedRun.output w s).stk) ∧
      s DescriptorPrefixPreparedRun.prefixOwner=PrefixRankAppend.wire (PrefixSelect.ranks word):=by
  intro V J w U
  let common:=DescriptorActualTerms.common B g k I marks
  obtain ⟨word,hLen,hw,n,hn,s,h,hpre⟩:=DescriptorPrefixPreparedRun.encoded_source X I marks y c i j a d g k
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  have hflags:=scan_source I marks y c a g k hR hP hK
  have h':Ticks (TM2.step (DescriptorPrefixPreparedRun.machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
      (!decide (0≤J)||!decide (0<J.natAbs)) true)) n
      ⟨some (.fan fanStart),none,(DescriptorPrefixPreparedRun.input w).stk⟩
      ⟨none,none,(DescriptorPrefixPreparedRun.output w s).stk⟩:=by
    rw [neg_flag,←common_flag common];exact h
  have hrun:=prefix_run _ _ _ _ _ n h'
  change n≤fanPrice w+B*DescriptorPrefixRepeat.roundP X U+1 at hn
  exact ⟨word,hLen,hw,(4*V+9)+(n+1),by omega,s,ticks_join hflags hrun,hpre⟩
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixFlags
