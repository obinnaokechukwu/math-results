module
public import SharpSparseBases.AlgorithmMachineGridBTape
public import SharpSparseBases.AlgorithmMachineGridChoosePolynomial
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridBMachine
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler GridJobs
open CountedTapeShuttle (TapeCfg)
theorem encoded_sample_B_one_tape {d:ℕ} (hd:0<d) (b:Fin d→ℕ) (r globalN m S w:ℕ)
    (hg0:0<globalN) (hm:m≤S) (hr:r≤m) (hb:∀i,b i≤r) (hg:globalN≤m^(2*(d+2)))
    (hw:gridRawWord d (GridPrep.sampleA d) S≤w):
    let k:=4*(d+2)
    let a:=GridPrep.sampleA d
    let T:=GridPrep.sampleT b r
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock k a (w+T) (price k a w globalN T),
      TrCfg (cfg none none (output k a w globalN T)) z ∧
      Ticks (TM1.step (tr (machine k a))) t
        (packedTape (w+T) (cfg (some (.root (.copy false (.copy .take)))) none (start w globalN T))) z:=by
  dsimp only
  obtain ⟨hN,h1,hpow,hT,hB⟩:=source_fits hd b r globalN m S w hg0 hm hr hb hg hw
  exact encoded_B_one_tape _ _ _ _ _ (by omega) hg0 hN h1 hpow hT hB
theorem price_mono (k a w N T U:ℕ) (hN:N≤U) (hT:T≤U):
    price k a w N T≤price k a w U U:=by unfold price;gcongr
theorem clock_mono (k a L T L' T':ℕ) (hL:L≤L') (hT:T≤T'):tapeClock k a L T≤tapeClock k a L' T':=by unfold tapeClock;gcongr
open GridPrep
theorem power_clock_poly (k:ℕ):Poly (fun _ w=>FixedPower.clock w k):=by
  unfold FixedPower.clock FixedPower.roundClock
  exact poly_add (poly_add (poly_mul (poly_const k) (poly_add (poly_add (poly_mul (poly_const 20) (poly_pow poly_w 2)) (poly_mul (poly_const 18) poly_w)) (poly_const 7))) (poly_mul (poly_const 2) poly_w)) (poly_const 4)
theorem root_scan_poly (k:ℕ):Poly (fun _ w=>GridRootMachine.scanPrice k w):=by
  unfold GridRootMachine.scanPrice GridRootMachine.trialPrice
  exact poly_add (poly_add (poly_add (poly_add (power_clock_poly k) (poly_mul (poly_const 9) poly_w)) (poly_const 20)) (poly_mul (poly_const 2) poly_w)) (poly_const 5)
theorem price_poly (k a:ℕ):Poly (fun U w=>price k a w U U):=by
  unfold price
  exact (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const 2) poly_w) (poly_const 5)) (poly_mul poly_U (root_scan_poly k))) (poly_const 1)) (poly_const 1)) (poly_add poly_w (poly_const 3))) (poly_mul (poly_add poly_w (poly_const 1)) (poly_add (poly_mul (poly_const 6) poly_U) (poly_const 4)))) (poly_const 2)) (poly_add (poly_mul (poly_const 2) poly_U) (poly_const 5))) (poly_mul (poly_add poly_U (poly_const 1)) (poly_add (poly_mul (poly_const 6) poly_U) (poly_const 5)))) (poly_const 1)) (poly_add (poly_mul (poly_const 2) poly_w) (poly_const 5))) (poly_mul poly_U (poly_add (poly_mul (poly_const 2) poly_w) (poly_const 3)))) (poly_const 2)) (poly_add (poly_mul (poly_const 2) poly_w) (poly_const 5))) (poly_const 1)) (power_clock_poly a)) (poly_const 1))
theorem tape_poly (k a:ℕ):Poly (fun U w=>tapeClock k a (w+U) (price k a w U U)):=by
  unfold tapeClock
  exact (poly_mul (price_poly k a) (poly_add (poly_const 1) (poly_mul (poly_const (calls k a)) (poly_add (poly_mul (poly_const 2) (poly_add (poly_add poly_w poly_U) (poly_mul (price_poly k a) (poly_const (calls k a))))) (poly_const 3)))))
theorem clock_compact (k a D q:ℕ):∃ C j:ℕ,∀ S d w N T,
    d+2≤a+2 → w≤D*(S+1)^q → N≤rawGridBound d S → T≤rawGridBound d S →
    tapeClock k a (w+T) (price k a w N T) ≤ C*(S+1)^j:=by
  obtain ⟨C,j,h⟩:=tape_poly k a
  let e:=2*(a+2)+a+1+q
  refine ⟨C*(D+2)^j,e*j,fun S d w N T hd hw hN hT=>?_⟩
  have hp:0<S+1:=by omega
  let U:=rawGridBound d S
  have hU:U≤(S+1)^e:=Nat.pow_le_pow_right hp (by unfold e;omega)
  have hw':w≤D*(S+1)^e:=hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by unfold e;omega)))
  have h1:1≤(S+1)^e:=Nat.one_le_pow _ _ hp
  have hbase:U+w+1≤(D+2)*(S+1)^e:=by rw [Nat.add_mul];omega
  calc
    _≤tapeClock k a (w+U) (price k a w U U):=clock_mono _ _ _ _ _ _ (Nat.add_le_add_left hT _) (price_mono _ _ _ _ _ _ hN hT)
    _≤C*(U+w+1)^j:=h U w
    _≤C*((D+2)*(S+1)^e)^j:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _=_:=by rw [mul_pow,pow_mul];ring
end SharpSparseBases.Algorithm.Binary.GridBMachine
