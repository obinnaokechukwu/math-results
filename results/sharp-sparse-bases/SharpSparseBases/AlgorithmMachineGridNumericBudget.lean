module
public import SharpSparseBases.AlgorithmMachineGridNumericFinite
public import SharpSparseBases.AlgorithmMachinePivotRawAttemptSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler GridPrep GridJobs
open CountedTapeShuttle (TapeCfg)
theorem source_products_le {d:ℕ} (r A v:ℕ) (b:Fin d→ℕ) (U:ℕ)
    (hU:∀i,ParameterFloorProduct.sourceNumerator r b i≤U) (hV:∀i,ParameterFloorProduct.sourceDenominator A v i≤U):
    sampleT b r≤U^(d+1) ∧ divisor A v≤U^5:=by
  have p {K:ℕ} (f:Fin K→ℕ) (hf:∀i,f i≤U):(List.ofFn f).prod≤U^K:=by
    rw [List.prod_ofFn]
    calc ∏i,f i≤∏_i:Fin K,U:=Finset.prod_le_prod fun i _=>hf i
         _=_:=by simp
  have hp:=p (ParameterFloorProduct.sourceNumerator r b) hU
  have hq:=p (ParameterFloorProduct.sourceDenominator A v) hV
  rw [ParameterFloorProduct.numerator_exact] at hp
  rw [ParameterFloorProduct.denominator_exact] at hq
  exact ⟨hp,hq⟩
def budgetP (d V w:ℕ):ℕ:=
  33+(Fintype.card (SampleT0Caps.Key d)*(2*V+4)+2)+Fintype.card (SampleT0Caps.Key d)*(V+3)+
    V*CapacityUnary.stageClock (d+1) V+1+(3*V+4)+V*CapacityUnary.stageClock 5 V+1+(V+1)*(3*V+5)+5+
    1+GridBMachine.price (4*(d+2)) (sampleA d) w V V+GridRT.price w V V+1
theorem price_le {d:ℕ} (w globalN R r A v:ℕ) (b:Fin d→ℕ) (U L V:ℕ)
    (hU:U≤V) (hL:L≤V) (hN:globalN≤V) (hR:R≤V) (hT:sampleT b r≤V) (hD:divisor A v≤V)
    (hc:∀j,(SampleT0Caps.wordAt (SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b)) j).length≤L):
    price w globalN R r A v b U L≤budgetP d V w:=by
  have hcopy:=PivotRawAttemptMachine.route_price_bound SampleT0Caps.route
    (SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b)) L hc
  have hb:=GridBMachine.price_mono (4*(d+2)) (sampleA d) w globalN (sampleT b r) V hN hT
  have hrt:=GridRT.price_mono (w:=w) (R:=R) (T:=sampleT b r) (W:=w) (P:=V) (Q:=V) le_rfl hR hT
  unfold price capsPrice budgetP
  dsimp only
  have hcap1:CapacityUnary.stageClock (d+1) U≤CapacityUnary.stageClock (d+1) V:=by unfold CapacityUnary.stageClock;gcongr
  have hcap2:CapacityUnary.stageClock 5 U≤CapacityUnary.stageClock 5 V:=by unfold CapacityUnary.stageClock;gcongr
  have hcopy':PivotAllFanout.price SampleT0Caps.route (SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b))≤
      Fintype.card (SampleT0Caps.Key d)*(2*V+4)+2:=hcopy.trans (by gcongr)
  gcongr
def uniformV (d U L globalN R:ℕ):ℕ:=U^(d+6)+U+L+globalN+R+1
theorem price_uniform {d:ℕ} (w globalN R r A v:ℕ) (b:Fin d→ℕ) (U L:ℕ)
    (hr:0<r) (hU:∀i,ParameterFloorProduct.sourceNumerator r b i≤U) (hV:∀i,ParameterFloorProduct.sourceDenominator A v i≤U)
    (hL:∀j,(SampleT0Caps.wordAt (SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b)) j).length≤L):
    price w globalN R r A v b U L≤budgetP d (uniformV d U L globalN R) w:=by
  have hU0:0<U:=by have h:=hU 0;change r≤U at h;omega
  obtain ⟨ht,hd⟩:=source_products_le r A v b U hU hV
  apply price_le
  · unfold uniformV;omega
  · unfold uniformV;omega
  · unfold uniformV;omega
  · unfold uniformV;omega
  · exact (ht.trans (Nat.pow_le_pow_right hU0 (show d+1≤d+6 by omega))).trans (by unfold uniformV;omega)
  · exact (hd.trans (Nat.pow_le_pow_right hU0 (show 5≤d+6 by omega))).trans (by unfold uniformV;omega)
  · exact hL
theorem encoded_source_one_tape {d:ℕ} (hd:0<d) (w globalN R r A v:ℕ) (b:Fin d→ℕ) (U L m S:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hU:∀i,ParameterFloorProduct.sourceNumerator r b i≤U) (hV:∀i,ParameterFloorProduct.sourceDenominator A v i≤U)
    (hL:∀j,(SampleT0Caps.wordAt (SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b)) j).length≤L)
    (hg0:0<globalN) (hm:m≤S) (hrm:r≤m) (hbr:∀i,b i≤r) (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN)
    (hw:gridRawWord d (GridPrep.sampleA d) S≤w):
    let T:=sampleT b r
    let Q:=T/divisor A v
    let V:=uniformV d U L globalN R
    ∃ z,∃ tape:TapeCfg Alphabet (Phase d) Reg,∃ t≤tapeClock d (w+R+U) (budgetP d V w),
      TrCfg (output z w globalN R T Q) tape ∧
      Ticks (TM1.step (tr machine)) t (packedTape (w+R+U) (initial w globalN R r A v b)) tape ∧
      z (.child .T)=List.replicate T true ∧ z (.child (SampleT0.quotaKey d))=List.replicate Q true ∧
      ∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b) j:=by
  dsimp only
  obtain ⟨t,ht,z,h,hT,hQ,hs⟩:=encoded_source hd w globalN R r A v b U L m S hr hA hb hU hV hL hg0 hm hrm hbr hg hRg hw
  obtain ⟨tape,n,hn,hcfg,hrun⟩:=ordinary_run _ _ t (w+R+U) _ h (ht.trans (price_uniform w globalN R r A v b U L hr hU hV hL)) (initial_bound w globalN R r A v b U hU hV)
  exact ⟨z,tape,n,hn,hcfg,hrun,hT,hQ,hs⟩
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
