module
public import SharpSparseBases.AlgorithmMachineGridBFinite
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridBMachine
noncomputable section
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker GridJobs
open CountedTapeShuttle (TapeCfg)
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (k a:ℕ):∃ S,TM1.Supports (tr (machine k a)) S:=by
  have h:TM2.Supports (machine k a) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports (machine k a) h⟩
def tapeClock (k a L T:ℕ):ℕ:=T*(1+calls k a*(2*(L+T*calls k a)+3))
theorem ordinary_run (k a:ℕ) (x y:Cfg) (n L T:ℕ)
    (h:Ticks (TM2.step (machine k a)) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock k a L T,TrCfg y z ∧
      Ticks (TM1.step (tr (machine k a))) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine k a) h (packedTape_related _ _ hL) _ (calls k a) hL (stack_calls k a)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock;gcongr
theorem initial_bound (w N T:ℕ):
    Bounded ((cfg (some (.root (.copy false (.copy .take)))) none (start w N T)).stk) (w+T):=by
  intro j
  have hw:w≤w+T:=by omega
  have ht:T≤w+T:=by omega
  cases j with
  | inr j=>exact Nat.zero_le _
  | inl j=>cases j with
    | root j=>cases j with
      | inr j=>exact Nat.zero_le _
      | inl j=>cases j with
        | inl j=>cases j with
          | inl j=>cases j <;> exact Nat.zero_le _
          | inr j=>cases j <;> exact Nat.zero_le _
        | inr j=>cases j <;> first | exact Nat.zero_le _ | (simpa only [cfg,start,rootReady,rootFrame,words,GridRootMachine.words,GridInitCommand.owners,bits_length] using hw)
    | div j=>cases j <;> exact Nat.zero_le _
    | power j=>cases j with
      | inl j=>cases j <;> exact Nat.zero_le _
      | inr j=>cases j <;> exact Nat.zero_le _
    | ext j=>cases j <;> first | exact Nat.zero_le _ | (simp [cfg,start,words,GridInitCommand.owners,UnaryFloorDiv.tok,bits_length])
theorem encoded_B_one_tape (k a w N T:ℕ) (hk:0<k) (hN:0<N) (hNw:N<2^w) (h1:1<2^w)
    (hfit:N^k<2^w) (hT:T<2^w) (hB:(T/(2*ceilRoot k N))^a<2^w):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock k a (w+T) (price k a w N T),
      TrCfg (cfg none none (output k a w N T)) z ∧
      Ticks (TM1.step (tr (machine k a))) t
        (packedTape (w+T) (cfg (some (.root (.copy false (.copy .take)))) none (start w N T))) z:=by
  obtain ⟨t,ht,h⟩:=encoded_B k a w N T hk hN hNw h1 hfit hT hB
  exact ordinary_run k a _ _ t (w+T) _ h ht (initial_bound w N T)
theorem source_fits {d:ℕ} (hd:0<d) (b:Fin d→ℕ) (r globalN m S w:ℕ)
    (_hg0:0<globalN) (hm:m≤S) (hr:r≤m) (hb:∀i,b i≤r) (hg:globalN≤m^(2*(d+2)))
    (hw:gridRawWord d (GridPrep.sampleA d) S≤w):
    globalN<2^w ∧ 1<2^w ∧ globalN^(4*(d+2))<2^w ∧ GridPrep.sampleT b r<2^w ∧ GridPrep.sampleB b r globalN<2^w:=by
  let U:=rawGridBound d S
  let a:=GridPrep.sampleA d
  let p:=U^(a+2)
  obtain ⟨_,hgU⟩:=bounded_raw_sizes d S m globalN hm hg
  obtain ⟨_,hTU⟩:=sourceT_bound b hm hr hb
  obtain ⟨hUp,hpow,hp2w,h1⟩:=GridPrep.source_width_fit d a S w hw
  have hU:=rawGridBound_pos d S
  have hp:U≤p:=by calc U=U^1:=by simp
                      _≤p:=Nat.pow_le_pow_right hU (by omega)
  have hroot:4*(d+2)≤2*(a+1)*d:=by
    have h:=Nat.mul_le_mul_left (2*(a+1)) (show 1≤d by omega)
    rw [Nat.mul_one] at h
    unfold a GridPrep.sampleA at h ⊢
    omega
  have hB:GridPrep.sampleB b r globalN≤p:=(GridPrep.sample_coeff_bounds b 0 r globalN m S hm hr hb (Nat.zero_le _)).1
  exact ⟨(hgU.trans hp).trans_lt hp2w,h1,((Nat.pow_le_pow_left hgU _).trans (Nat.pow_le_pow_right hU hroot)).trans_lt hpow,
    (hTU.trans hp).trans_lt hp2w,hB.trans_lt hp2w⟩
theorem encoded_sample_B {d:ℕ} (hd:0<d) (b:Fin d→ℕ) (r globalN m S w:ℕ)
    (hg0:0<globalN) (hm:m≤S) (hr:r≤m) (hb:∀i,b i≤r) (hg:globalN≤m^(2*(d+2)))
    (hw:gridRawWord d (GridPrep.sampleA d) S≤w):
    let k:=4*(d+2)
    let a:=GridPrep.sampleA d
    let T:=GridPrep.sampleT b r
    ∃ t≤price k a w globalN T,Ticks (TM2.step (machine k a)) t
      (cfg (some (.root (.copy false (.copy .take)))) none (start w globalN T)) (cfg none none (output k a w globalN T)):=by
  dsimp only
  obtain ⟨hN,h1,hpow,hT,hB⟩:=source_fits hd b r globalN m S w hg0 hm hr hb hg hw
  exact encoded_B _ _ _ _ _ (by omega) hg0 hN h1 hpow hT hB
end
end SharpSparseBases.Algorithm.Binary.GridBMachine
