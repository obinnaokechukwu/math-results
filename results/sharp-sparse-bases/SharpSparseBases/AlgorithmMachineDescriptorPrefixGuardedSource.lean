module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixGuarded
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixGuarded
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorPrefixInput DescriptorCandidateCycle
open SharpSparseBases.Algorithm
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
theorem guard_exact {R C N B:ℕ} (hN:0<N) (hg:0<g) (hk:0<k)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let common:=DescriptorActualTerms.common B g k I marks
    (decide (0≤J) && decide (0<J.natAbs) && decide (0<common))=
      decide (0<Jmean B g k I marks ∧ 0<Kmean B k I marks):=by
  intro J common
  have hJ: (0<J)↔0<Jmean B g k I marks:=by
    have he:=WeightedIntegerScore.Jnum_value (b:=B) g k I marks hN
    have hN':(0:ℚ)<N:=by exact_mod_cast hN
    have hpow:0<(N:ℚ)^B:=pow_pos hN' _
    constructor
    · intro h
      have h':(0:ℚ)<J:=by exact_mod_cast h
      rw [he] at h'
      exact pos_of_mul_pos_left h' hpow.le
    · intro h
      have h':(0:ℚ)<J:=by rw [he];exact mul_pos h hpow
      exact_mod_cast h'
  let K:=WeightedIntegerScore.Knum B k I marks
  have hK:0≤K:=WeightedScale.Knum_nonneg (b:=B) hN k I marks
  have hK':(0<K)↔0<Kmean B k I marks:=by
    have he:=WeightedIntegerScore.Knum_value (b:=B) k I marks hN
    have hN':(0:ℚ)<N:=by exact_mod_cast hN
    have hpow:0<(N:ℚ)^B:=pow_pos hN' _
    constructor
    · intro h
      have h':(0:ℚ)<K:=by exact_mod_cast h
      rw [he] at h'
      exact pos_of_mul_pos_left h' hpow.le
    · intro h
      have h':(0:ℚ)<K:=by rw [he];exact mul_pos h hpow
      exact_mod_cast h'
  have hCommon:0<common ↔ 0<K:=by
    change 0<2*(K.natAbs*(g*k))↔0<K
    constructor
    · intro hh
      by_contra! hn
      have he:K=0:=by omega
      simp [he] at hh
    · intro hh
      have hp:0<K.natAbs:=by omega
      exact Nat.mul_pos (by decide) (Nat.mul_pos hp (Nat.mul_pos hg hk))
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [←hJ,←hK',hCommon]
  omega
theorem encoded_source {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (hg:0<g) (hk:0<k)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let w:=source I marks y c g k hR hP hK
    let U:=outputP X
    let ok:=decide (0<Jmean B g k I marks ∧ 0<Kmean B k I marks)
    ∃ n≤4*V+11+fanPrice w+B*DescriptorPrefixRepeat.roundP X U,∃ s:CBank→List Bool,
      Ticks (TM2.step machine) n
        (cfg (some .start) (some (decide (0≤J))) (DescriptorPrefixPreparedRun.input w).stk)
        (cfg none (some ok) s) ∧
      (if ok then ∃ word:List (ColumnToken B N),word.length=B ∧
         chooseScore (signedTerms B g k I marks) [] (columnSupports B N)=some word ∧
         s (.child DescriptorPrefixPreparedRun.prefixOwner)=PrefixRankAppend.wire (PrefixSelect.ranks word)
       else s=(DescriptorPrefixPreparedRun.input w).stk):=by
  intro V J w U ok
  let common:=DescriptorActualTerms.common B g k I marks
  let jp:=decide (0≤J);let jnz:=decide (0<J.natAbs);let nz:=decide (0<common)
  have hgate:(jp && jnz && nz)=ok:=guard_exact (B:=B) (Nat.zero_lt_of_lt a.isLt) hg hk I marks
  have hflags:=scan_source I marks y c a g k hR hP hK
  cases hO:ok with
  | false=>
    have hg':(jp&&jnz&&nz)=false:=hgate.trans hO
    have hstop:TM2.step machine (cfg (some (.prefix jp jnz nz (.fan fanStart))) none (DescriptorPrefixPreparedRun.input w).stk)=
      some (cfg none (some false) (DescriptorPrefixPreparedRun.input w).stk):=by
      simp [cfg,TM2.step,machine,hg',TM2.stepAux]
    refine ⟨4*V+10,by omega,_,?_,rfl⟩
    have h:=ticks_join hflags (ConditionalTM2.ticks_one hstop)
    convert h using 1
  | true=>
    have hg':(jp&&jnz&&nz)=true:=hgate.trans hO
    obtain ⟨word,hLen,hw,n,hn,s,h,hpre⟩:=DescriptorPrefixPreparedRun.encoded_source X I marks y c i j a d g k
      hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
    have h':Ticks (TM2.step (DescriptorPrefixPreparedRun.machine nz jp jnz (!jp||!jnz) true)) n
        ⟨some (.fan fanStart),none,(DescriptorPrefixPreparedRun.input w).stk⟩
        ⟨none,none,(DescriptorPrefixPreparedRun.output w s).stk⟩:=by
      rw [show (!jp||!jnz)=decide (0≤(-(J:ℚ)).num) by exact DescriptorPrefixFlags.neg_flag J,
        ←DescriptorPrefixFlags.common_flag common];exact h
    have hrun:=prefix_run jp jnz nz _ _ n hg' h'
    change n≤fanPrice w+B*DescriptorPrefixRepeat.roundP X U+1 at hn
    refine ⟨(4*V+9)+(n+1),by omega,_,ticks_join hflags hrun,word,hLen,hw,hpre⟩
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixGuarded
