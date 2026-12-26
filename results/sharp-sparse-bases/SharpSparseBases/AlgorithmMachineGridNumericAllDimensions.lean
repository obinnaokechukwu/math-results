module
public import SharpSparseBases.AlgorithmMachineGridNumericAutoClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridBMachine
open GridJobs GridPrep
/-- The two-factor weighted case has no intermediate lists (d=0).
It still uses the same true root scan and scalar B/RT computation. -/
theorem root_width_zero (S w N:ℕ) (hN:N≤rawGridBound 0 S)
    (hw:gridRawWord 0 (sampleA 0) S≤w):N^(4*(0+2))<2^w:=by
  let U:=rawGridBound 0 S
  let p:=U^(sampleA 0+2)
  have hU:0<U:=rawGridBound_pos 0 S
  obtain ⟨hUp,_,_,h1⟩:=source_width_fit 0 (sampleA 0) S w hw
  change U≤2^p at hUp
  change N^8<2^w
  by_cases he:U=1
  · have h0:N≤1:=by change N≤U at hN;omega
    exact (Nat.pow_le_pow_left h0 8).trans_lt (by simpa using h1)
  · have h2:2≤U:=by omega
    have hJ:8≤gridJobMajorant 0 (sampleA 0) U:=by
      unfold gridJobMajorant sampleA
      change 8≤2*U^53
      have H:4≤U^53:=calc
        4=(2:ℕ)^2:=rfl
        _≤U^2:=Nat.pow_le_pow_left h2 _
        _≤U^53:=Nat.pow_le_pow_right hU (by decide)
      omega
    have hL:gridLocalWidth 0 (sampleA 0) U=p:=by unfold gridLocalWidth p;simp
    have hw':scoreWidth (gridJobMajorant 0 (sampleA 0) U) p+2≤w:=by
      change scoreWidth (gridJobMajorant 0 (sampleA 0) U) (gridLocalWidth 0 (sampleA 0) U)+2≤w at hw
      simpa only [hL] using hw
    have hpk:8*p<w:=by
      unfold scoreWidth at hw'
      have H:=Nat.mul_le_mul_right p (show 8≤gridJobMajorant 0 (sampleA 0) U+1 by omega)
      omega
    calc
      N^8≤U^8:=Nat.pow_le_pow_left hN _
      _≤(2^p)^8:=Nat.pow_le_pow_left hUp _
      _=2^(8*p):=by rw [←pow_mul,Nat.mul_comm p 8]
      _<2^w:=Nat.pow_lt_pow_right (by decide) hpk
theorem source_fits_all {d:ℕ} (b:Fin d→ℕ) (r globalN m S w:ℕ)
    (hg0:0<globalN) (hm:m≤S) (hr:r≤m) (hb:∀i,b i≤r) (hg:globalN≤m^(2*(d+2)))
    (hw:gridRawWord d (sampleA d) S≤w):
    globalN<2^w ∧ 1<2^w ∧ globalN^(4*(d+2))<2^w ∧ sampleT b r<2^w ∧ sampleB b r globalN<2^w:=by
  by_cases hd:0<d
  · exact source_fits hd b r globalN m S w hg0 hm hr hb hg hw
  have hd0:d=0:=by omega
  subst d
  obtain ⟨_,hgU⟩:=bounded_raw_sizes 0 S m globalN hm hg
  obtain ⟨_,hTU⟩:=sourceT_bound b hm hr hb
  obtain ⟨_,_,hp2w,h1⟩:=source_width_fit 0 (sampleA 0) S w hw
  let U:=rawGridBound 0 S
  let p:=U^(sampleA 0+2)
  have hp:U≤p:=by calc U=U^1:=by simp
                      _≤p:=Nat.pow_le_pow_right (rawGridBound_pos 0 S) (by omega)
  have hB:sampleB b r globalN≤p:=(sample_coeff_bounds b 0 r globalN m S hm hr hb (Nat.zero_le _)).1
  exact ⟨(hgU.trans hp).trans_lt hp2w,h1,root_width_zero S w globalN hgU hw,
    (hTU.trans hp).trans_lt hp2w,hB.trans_lt hp2w⟩
end SharpSparseBases.Algorithm.Binary.GridBMachine
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler GridPrep GridJobs
open CountedTapeShuttle (TapeCfg)
theorem source_fits_all {d:ℕ} (b:Fin d→ℕ) (R r globalN m S w:ℕ)
    (hg0:0<globalN) (hm:m≤S) (hr:r≤m) (hb:∀i,b i≤r) (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN)
    (hw:gridRawWord d (sampleA d) S≤w):
    globalN<2^w ∧ 1<2^w ∧ globalN^(4*(d+2))<2^w ∧ sampleT b r<2^w ∧ sampleB b r globalN<2^w ∧ R<2^w ∧ R*sampleT b r<2^w:=by
  obtain ⟨hN,h1,hPow,hT,hB⟩:=GridBMachine.source_fits_all b r globalN m S w hg0 hm hr hb hg hw
  obtain ⟨_,hgU⟩:=bounded_raw_sizes d S m globalN hm hg
  obtain ⟨_,hRT⟩:=sample_coeff_bounds b R r globalN m S hm hr hb (hRg.trans hgU)
  obtain ⟨_,_,hp2w,_⟩:=source_width_fit d (sampleA d) S w hw
  exact ⟨hN,h1,hPow,hT,hB,hRg.trans_lt hN,hRT.trans_lt hp2w⟩
theorem encoded_source_auto_all {d:ℕ} (w globalN R r A v:ℕ) (b:Fin d→ℕ) (m S:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hg0:0<globalN) (hm:m≤S) (hrm:r≤m) (hbr:∀i,b i≤r) (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN)
    (hw:gridRawWord d (sampleA d) S≤w):
    let U:=scalarU r A v
    let T:=sampleT b r
    let Q:=T/divisor A v
    ∃ t≤price w globalN R r A v b U U,∃ z,
      Ticks (TM2.step machine) t (initial w globalN R r A v b) (output z w globalN R T Q) ∧
      z (.child .T)=List.replicate T true ∧ z (.child (SampleT0.quotaKey d))=List.replicate Q true ∧
      ∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b) j:=by
  obtain ⟨hU,hV,hL⟩:=source_caps_bounds r A v b hbr
  obtain ⟨hN,h1,hPow,hT,hB,hR,hRT⟩:=source_fits_all b R r globalN m S w hg0 hm hrm hbr hg hRg hw
  exact encoded_guarded w globalN R r A v b _ _ hr hA hb hU hV hL hg0 hN h1 hPow hT hB hR hRT
theorem encoded_source_auto_one_tape_all {d:ℕ} (w globalN R r A v:ℕ) (b:Fin d→ℕ) (m S:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hg0:0<globalN) (hm:m≤S) (hrm:r≤m) (hbr:∀i,b i≤r) (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN)
    (hw:gridRawWord d (sampleA d) S≤w):
    let U:=scalarU r A v
    let T:=sampleT b r
    let Q:=T/divisor A v
    let V:=uniformV d U U globalN R
    ∃ z,∃ tape:TapeCfg Alphabet (Phase d) Reg,∃ t≤tapeClock d (w+R+U) (budgetP d V w),
      TrCfg (output z w globalN R T Q) tape ∧
      Ticks (TM1.step (tr machine)) t (packedTape (w+R+U) (initial w globalN R r A v b)) tape ∧
      z (.child .T)=List.replicate T true ∧ z (.child (SampleT0.quotaKey d))=List.replicate Q true ∧
      ∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b) j:=by
  dsimp only
  obtain ⟨hU,hV,hL⟩:=source_caps_bounds r A v b hbr
  obtain ⟨t,ht,z,h,hT,hQ,hs⟩:=encoded_source_auto_all w globalN R r A v b m S hr hA hb hg0 hm hrm hbr hg hRg hw
  obtain ⟨tape,n,hn,hcfg,hrun⟩:=ordinary_run _ _ t _ _ h (ht.trans (price_uniform w globalN R r A v b _ _ hr hU hV hL)) (initial_bound w globalN R r A v b _ hU hV)
  exact ⟨z,tape,n,hn,hcfg,hrun,hT,hQ,hs⟩
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
