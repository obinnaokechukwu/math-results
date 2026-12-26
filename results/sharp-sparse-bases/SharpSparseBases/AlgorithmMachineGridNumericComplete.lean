module
public import SharpSparseBases.AlgorithmMachineGridNumericTrace
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
open Turing ConditionalTM2 StackLinker GridJobs
def divisor (A v:ℕ):ℕ:=2^v*(32*A*(v+1)^2)
noncomputable def capsPrice {d:ℕ} (r A v:ℕ) (b:Fin d→ℕ) (U L:ℕ):ℕ:=
  let T:=GridPrep.sampleT b r
  let D:=divisor A v
  let full:=SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b)
  33+PivotAllFanout.price SampleT0Caps.route full+Fintype.card (SampleT0Caps.Key d)*(L+3)+
      T*CapacityUnary.stageClock (d+1) U+1+(3*T+4)+D*CapacityUnary.stageClock 5 U+1+(T+1)*(3*D+5)+5
noncomputable def price {d:ℕ} (w globalN R r A v:ℕ) (b:Fin d→ℕ) (U L:ℕ):ℕ:=
  capsPrice r A v b U L+1+GridBMachine.price (4*(d+2)) (GridPrep.sampleA d) w globalN (GridPrep.sampleT b r)+
    GridRT.price w R (GridPrep.sampleT b r)+1
def output {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (w globalN R T Q:ℕ):Cfg d:=
  cfg none none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1)
    (if Q=0 then fun _=>[] else Bfinal d w globalN T)
    (if Q=0 then fun _=>[] else RTfinal w R T)
theorem encoded_guarded {d:ℕ} (w globalN R r A v:ℕ) (b:Fin d→ℕ) (U L:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hU:∀i,ParameterFloorProduct.sourceNumerator r b i≤U) (hV:∀i,ParameterFloorProduct.sourceDenominator A v i≤U)
    (hL:∀j,(SampleT0Caps.wordAt (SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b)) j).length≤L)
    (hN:0<globalN) (hNw:globalN<2^w) (h1:1<2^w) (hPow:globalN^(4*(d+2))<2^w)
    (hT:GridPrep.sampleT b r<2^w) (hB:GridPrep.sampleB b r globalN<2^w)
    (hR:R<2^w) (hRT:R*GridPrep.sampleT b r<2^w):
    let T:=GridPrep.sampleT b r
    let Q:=T/divisor A v
    ∃ t≤price w globalN R r A v b U L,∃ z,
      Ticks (TM2.step machine) t (initial w globalN R r A v b) (output z w globalN R T Q) ∧
      z (.child .T)=List.replicate T true ∧ z (.child (SampleT0.quotaKey d))=List.replicate Q true ∧
      ∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b) j:=by
  intro T Q
  obtain ⟨n,hn,z,hc,ht,hq,hs⟩:=SampleT0Caps.encoded_source r A v b U L hr hA hb hU hV hL
  have hn':n≤capsPrice r A v b U L:=hn
  have hT':z (.child .T)=List.replicate T true:=ht
  have hQ':z (.child (SampleT0.quotaKey d))=List.replicate Q true:=hq
  have hc':=caps_run w globalN R r A v b n z hc
  have hg:=guard_run z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) Q hQ'
  by_cases hQ:Q=0
  · have hg':Ticks (TM2.step machine) 1
        (cfg (some .guard) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (fun _=>[]) (fun _=>[]))
        (cfg (some (.done false)) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (fun _=>[]) (fun _=>[])):=by simpa [rawGuardNext,hQ] using hg
    have hh:Ticks (TM2.step machine) 1
        (cfg (some (.done false)) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (fun _=>[]) (fun _=>[]))
        (output z w globalN R T Q):=by unfold output;rw [ite_eq_left hQ,ite_eq_left hQ];exact ticks_one rfl
    exact ⟨n+1+1,by unfold price;omega,z,ticks_join (ticks_join hc' hg') hh,hT',hQ',hs⟩
  · have hg':Ticks (TM2.step machine) 1
        (cfg (some .guard) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (fun _=>[]) (fun _=>[]))
        (cfg (some (.B bStart)) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (fun _=>[]) (fun _=>[])):=by simpa [rawGuardNext,hQ] using hg
    obtain ⟨m,hm,hb⟩:=GridBMachine.encoded_B (4*(d+2)) (GridPrep.sampleA d) w globalN T (by omega) hN hNw h1 hPow hT hB
    obtain ⟨l,hl,hrt⟩:=GridRT.encoded w R T hR hT hRT
    have hb':=run_B z w globalN R T hT' m hb
    have hrt':=run_RT z w globalN R T hT' l hrt
    have hh:Ticks (TM2.step machine) 1
        (cfg (some (.done true)) none z (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (Bfinal d w globalN T) (RTfinal w R T))
        (output z w globalN R T Q):=by unfold output;rw [ite_eq_right hQ,ite_eq_right hQ];exact ticks_one rfl
    refine ⟨n+1+m+l+1,?_,z,ticks_join (ticks_join (ticks_join (ticks_join hc' hg') hb') hrt') hh,hT',hQ',hs⟩
    unfold price;change m≤GridBMachine.price (4*(d+2)) (GridPrep.sampleA d) w globalN (GridPrep.sampleT b r) at hm
    change l≤GridRT.price w R (GridPrep.sampleT b r) at hl;omega
theorem source_fits {d:ℕ} (hd:0<d) (b:Fin d→ℕ) (R r globalN m S w:ℕ)
    (hg0:0<globalN) (hm:m≤S) (hr:r≤m) (hb:∀i,b i≤r) (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN)
    (hw:gridRawWord d (GridPrep.sampleA d) S≤w):
    globalN<2^w ∧ 1<2^w ∧ globalN^(4*(d+2))<2^w ∧ GridPrep.sampleT b r<2^w ∧ GridPrep.sampleB b r globalN<2^w ∧ R<2^w ∧ R*GridPrep.sampleT b r<2^w:=by
  obtain ⟨hN,h1,hPow,hT,hB⟩:=GridBMachine.source_fits hd b r globalN m S w hg0 hm hr hb hg hw
  obtain ⟨_,hgU⟩:=bounded_raw_sizes d S m globalN hm hg
  obtain ⟨_,hRT⟩:=GridPrep.sample_coeff_bounds b R r globalN m S hm hr hb (hRg.trans hgU)
  obtain ⟨_,_,hp2w,_⟩:=GridPrep.source_width_fit d (GridPrep.sampleA d) S w hw
  exact ⟨hN,h1,hPow,hT,hB,hRg.trans_lt hN,hRT.trans_lt hp2w⟩
theorem encoded_source {d:ℕ} (hd:0<d) (w globalN R r A v:ℕ) (b:Fin d→ℕ) (U L m S:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hU:∀i,ParameterFloorProduct.sourceNumerator r b i≤U) (hV:∀i,ParameterFloorProduct.sourceDenominator A v i≤U)
    (hL:∀j,(SampleT0Caps.wordAt (SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b)) j).length≤L)
    (hg0:0<globalN) (hm:m≤S) (hrm:r≤m) (hbr:∀i,b i≤r) (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN)
    (hw:gridRawWord d (GridPrep.sampleA d) S≤w):
    let T:=GridPrep.sampleT b r
    let Q:=T/divisor A v
    ∃ t≤price w globalN R r A v b U L,∃ z,
      Ticks (TM2.step machine) t (initial w globalN R r A v b) (output z w globalN R T Q) ∧
      z (.child .T)=List.replicate T true ∧ z (.child (SampleT0.quotaKey d))=List.replicate Q true ∧
      ∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b) j:=by
  obtain ⟨hN,h1,hPow,hT,hB,hR,hRT⟩:=source_fits hd b R r globalN m S w hg0 hm hrm hbr hg hRg hw
  exact encoded_guarded w globalN R r A v b U L hr hA hb hU hV hL hg0 hN h1 hPow hT hB hR hRT
theorem output_B_RT {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (w globalN R T Q:ℕ) (hQ:0<Q):
    (output z w globalN R T Q).stk Bword=bits w ((T/(2*ceilRoot (4*(d+2)) globalN))^(GridPrep.sampleA d)) ∧
    (output z w globalN R T Q).stk RTword=bits w (R*T):=by
  unfold output cfg
  rw [ite_eq_right (Nat.ne_of_gt hQ),ite_eq_right (Nat.ne_of_gt hQ)]
  exact ⟨result_B z w globalN R T,result_RT z w globalN R T⟩
theorem output_zero_B_RT {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (w globalN R T:ℕ):
    (output z w globalN R T 0).stk Bword=[] ∧ (output z w globalN R T 0).stk RTword=[]:=⟨rfl,rfl⟩
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
