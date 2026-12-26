module
public import SharpSparseBases.AlgorithmMachineWeightedScale
public import SharpSparseBases.AlgorithmMachineIntegerPrefix
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedScale
open WeightedMarked WeightedGreedy
open Turing
open ConditionalTM2 (Ticks)
theorem Knum_nonneg {b N C R:ℕ} (hN:0<N) (k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    0≤WeightedIntegerScore.Knum b k I marks := by
  have h:0≤Kmean b k I marks:=by
    have hm:=Kmean_exact (b:=b) k I marks
    have hr:0≤(Kmean b k I marks:ℝ):=by
      rw [hm]
      unfold average
      exact div_nonneg (Finset.sum_nonneg (fun Y _=>K_nonneg I marks Y)) (by positivity)
    exact_mod_cast hr
  have hr:0≤(WeightedIntegerScore.Knum b k I marks:ℚ):=by
    rw [WeightedIntegerScore.Knum_value _ _ _ _ hN]
    positivity
  exact_mod_cast hr

theorem Jnum_fits {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (WeightedIntegerScore.Jnum b g k I marks).natAbs≤2^(RawScoreLoop.integerWidth R C N b g k) :=by
  have hh:=RationalFits_mul (Jmean_rational_fits (b:=b) hN g k I marks) (RawScoreLoop.integer_scale_fits N b)
  rw [←WeightedIntegerScore.Jnum_value _ _ _ _ _ hN] at hh
  have hf: RationalFits (RawScoreLoop.integerWidth R C N b g k) (WeightedIntegerScore.Jnum b g k I marks:ℚ):=
    RationalFits_mono (by unfold RawScoreLoop.integerWidth signedTermWidth;omega) hh
  simpa using (RationalFits_normalized hf).1

theorem common_fits {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    2*((WeightedIntegerScore.Knum b k I marks).natAbs*(g*k))≤2^(RawScoreLoop.integerWidth R C N b g k) :=by
  have hK:=RationalFits_mul (Kmean_rational_fits (b:=b) hN k I marks) (RawScoreLoop.integer_scale_fits N b)
  rw [←WeightedIntegerScore.Knum_value _ _ _ _ hN] at hK
  have hh:=RationalFits_mul (RationalFits_nat 2) (RationalFits_mul hK (RationalFits_mul (RationalFits_nat g) (RationalFits_nat k)))
  have hfit:RationalFits (RawScoreLoop.integerWidth R C N b g k)
      ((2:ℚ)*((WeightedIntegerScore.Knum b k I marks:ℚ)*((g:ℚ)*(k:ℚ)))):=
    RationalFits_mono (by unfold RawScoreLoop.integerWidth signedTermWidth;omega) hh
  have he:((2:ℚ)*((WeightedIntegerScore.Knum b k I marks:ℚ)*((g:ℚ)*(k:ℚ))))=
      ((2*((WeightedIntegerScore.Knum b k I marks)*(g*k)):ℤ):ℚ):=by push_cast;ring
  rw [he] at hfit
  have h:=(RationalFits_normalized hfit).1
  change (2 * (WeightedIntegerScore.Knum b k I marks * ((g:ℤ) * (k:ℤ)))).natAbs≤_ at h
  simpa only [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs=2 by decide] using h

end SharpSparseBases.Algorithm.Binary.WeightedScale

namespace SharpSparseBases.Algorithm.Binary.WeightedScale
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
theorem Knum_fits {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (WeightedIntegerScore.Knum b k I marks).natAbs≤2^(RawScoreLoop.integerWidth R C N b g k) :=by
  have hh:=RationalFits_mul (Kmean_rational_fits (b:=b) hN k I marks) (RawScoreLoop.integer_scale_fits N b)
  rw [←WeightedIntegerScore.Knum_value _ _ _ _ hN] at hh
  have hf:RationalFits (RawScoreLoop.integerWidth R C N b g k) (WeightedIntegerScore.Knum b k I marks:ℚ):=
    RationalFits_mono (by unfold RawScoreLoop.integerWidth signedTermWidth;omega) hh
  simpa using (RationalFits_normalized hf).1
theorem source_width {R C N b g k:ℕ} (hR:0<R):
    RawScoreLoop.integerWidth R C N b g k<PrefixSelect.integerCandidateWidth R C N b g k:=by
  let A:=RawScoreLoop.integerWidth R C N b g k
  have hcount:1≤RawArgmax.termCount R C N b:=by
    unfold RawArgmax.termCount
    have h:=Nat.mul_le_mul_left R (Nat.le_add_right 1 (b*b*N*N))
    omega
  have h:=Nat.mul_le_mul_right A hcount
  change A<clearedWidth (RawArgmax.termCount R C N b) A (b*(N+4)+1)+1
  unfold clearedWidth
  omega
theorem source_fits {b N C R:ℕ} (hN:0<N) (hR:0<R) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    let w:=PrefixSelect.integerCandidateWidth R C N b g k
    (WeightedIntegerScore.Knum b k I marks).natAbs<2^w ∧
      g*k<2^w ∧ 2*((WeightedIntegerScore.Knum b k I marks).natAbs*(g*k))<2^w ∧
      (WeightedIntegerScore.Jnum b g k I marks).natAbs<2^w :=by
  intro w
  have hw:2^(RawScoreLoop.integerWidth R C N b g k)<2^w:=
    Nat.pow_lt_pow_right (by decide) (source_width hR)
  have hg:g*k≤2^(RawScoreLoop.integerWidth R C N b g k):=by
    have h: g*k≤2^(g+k):=by rw [pow_add];exact Nat.mul_le_mul ((Nat.le_succ g).trans (pow_two_ge_succ g)) ((Nat.le_succ k).trans (pow_two_ge_succ k))
    exact h.trans (Nat.pow_le_pow_right (by decide) (by unfold RawScoreLoop.integerWidth signedTermWidth;omega))
  exact ⟨(Knum_fits hN g k I marks).trans_lt hw,hg.trans_lt hw,(common_fits hN g k I marks).trans_lt hw,(Jnum_fits hN g k I marks).trans_lt hw⟩

def phaseCode : Phase→MultiplicationTM2.Phase ⊕ ReverseMove.Phase ⊕ Fin 3
  | .mul p=>.inl p | .move p=>.inr (.inl p) | .shift=>.inr (.inr 0) | .strip=>.inr (.inr 1) | .done=>.inr (.inr 2)
theorem phaseCode_inj:Function.Injective phaseCode:=by intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
instance : Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
theorem input_bound (w K G:ℕ):Bounded (input w K G).stk w:=by
  intro k
  cases k with
  | mul k=>exact MultiplicationTM2.encodedInput_bound w K G k
  | out=>exact Nat.zero_le _
def clock (w:ℕ):ℕ:=let T:=20*w^2+18*w+10;T*(1+2*(2*(w+T*2)+3))
theorem encoded_one_tape (w K G:ℕ) (hK:K<2^w) (hG:G<2^w) (hP:2*(K*G)<2^w):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤clock w,
      TrCfg (output w G (K*G)) z ∧ Ticks (TM1.step (tr machine)) t (packedTape w (input w K G)) z :=by
  obtain ⟨n,hn,h⟩:=encoded w K G hK hG hP
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine h (packedTape_related _ _ (input_bound w K G)) w 2 (input_bound w K G) stack_calls
  exact ⟨z,t,ht.trans (by unfold clock;dsimp only;gcongr),hr,hs⟩
theorem encoded_source_one_tape {b N C R:ℕ} (hN:0<N) (hR:0<R) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    let w:=PrefixSelect.integerCandidateWidth R C N b g k
    let K:=(WeightedIntegerScore.Knum b k I marks).natAbs
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤clock w,
      TrCfg (output w (g*k) (K*(g*k))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape w (input w K (g*k))) z :=by
  intro w K
  obtain ⟨hK,hG,hP,_⟩:=source_fits hN hR g k I marks
  exact encoded_one_tape w K (g*k) hK hG hP
end SharpSparseBases.Algorithm.Binary.WeightedScale
