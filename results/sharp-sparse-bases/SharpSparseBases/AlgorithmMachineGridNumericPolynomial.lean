module
public import SharpSparseBases.AlgorithmMachineGridNumericBudget
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
open GridPrep
theorem rt_poly:Poly (fun V w=>GridRT.price w V V):=by
  unfold GridRT.price
  exact (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const 2) poly_U) (poly_const 3)) (poly_mul (poly_const 2) poly_w)) (poly_const 3)) (poly_mul poly_U (poly_add (poly_mul (poly_const 2) poly_w) (poly_const 3)))) (poly_const 2)) (poly_mul (poly_const 2) poly_U)) (poly_const 3)) (poly_mul (poly_const 2) poly_w)) (poly_const 3)) (poly_mul poly_U (poly_add (poly_mul (poly_const 2) poly_w) (poly_const 3)))) (poly_const 2)) (poly_const 1)) (GridBMachine.power_clock_poly 1)) (poly_const 1))
theorem budget_poly (d:ℕ):Poly (budgetP d):=by
  unfold budgetP CapacityUnary.stageClock
  exact (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_const 33) (poly_add (poly_mul (poly_const (Fintype.card (SampleT0Caps.Key d))) (poly_add (poly_mul (poly_const 2) poly_U) (poly_const 4))) (poly_const 2))) (poly_mul (poly_const (Fintype.card (SampleT0Caps.Key d))) (poly_add poly_U (poly_const 3)))) (poly_mul poly_U (poly_add (poly_mul (poly_const (d+1)) (poly_add poly_U (poly_const 2))) (poly_const 3)))) (poly_const 1)) (poly_add (poly_mul (poly_const 3) poly_U) (poly_const 4))) (poly_mul poly_U (poly_add (poly_mul (poly_const 5) (poly_add poly_U (poly_const 2))) (poly_const 3)))) (poly_const 1)) (poly_mul (poly_add poly_U (poly_const 1)) (poly_add (poly_mul (poly_const 3) poly_U) (poly_const 5)))) (poly_const 5)) (poly_const 1)) (GridBMachine.price_poly (4*(d+2)) (sampleA d))) (rt_poly)) (poly_const 1))
theorem tape_poly (d:ℕ):Poly (fun V w=>tapeClock d (w+2*V) (budgetP d V w)):=by
  unfold tapeClock
  exact (poly_mul (budget_poly d) (poly_add (poly_const 1) (poly_mul (poly_const (calls d)) (poly_add (poly_mul (poly_const 2) (poly_add (poly_add poly_w (poly_mul (poly_const 2) poly_U)) (poly_mul (budget_poly d) (poly_const (calls d))))) (poly_const 3)))))
theorem tape_compact (d D q:ℕ):∃ C j:ℕ,∀ S V w,
    V≤D*(S+1)^q → w≤D*(S+1)^q →
    tapeClock d (w+2*V) (budgetP d V w)≤C*(S+1)^j:=by
  obtain ⟨C,j,h⟩:=tape_poly d
  refine ⟨C*(2*D+1)^j,q*j,fun S V w hV hw=>?_⟩
  have hone:1≤(S+1)^q:=Nat.one_le_pow _ _ (by omega)
  have hbase:V+w+1≤(2*D+1)*(S+1)^q:=by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul];omega
  calc
    _≤C*(V+w+1)^j:=h V w
    _≤C*((2*D+1)*(S+1)^q)^j:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _=_:=by rw [mul_pow,pow_mul];ring
theorem uniformV_compact (d D q S U L globalN R:ℕ)
    (hU:U≤D*(S+1)^q) (hL:L≤D*(S+1)^q) (hN:globalN≤D*(S+1)^q) (hR:R≤D*(S+1)^q):
    uniformV d U L globalN R≤(D^(d+6)+4*D+1)*(S+1)^(q*(d+6)):=by
  have hp:0<S+1:=by omega
  have he:q≤q*(d+6):=by nlinarith
  have hpow:(S+1)^q≤(S+1)^(q*(d+6)):=Nat.pow_le_pow_right hp he
  have hsmall:D*(S+1)^q≤D*(S+1)^(q*(d+6)):=Nat.mul_le_mul_left D hpow
  have hbig:U^(d+6)≤D^(d+6)*(S+1)^(q*(d+6)):=by
    calc U^(d+6)≤(D*(S+1)^q)^(d+6):=Nat.pow_le_pow_left hU _
         _=_:=by rw [mul_pow,pow_mul]
  have hone:1≤(S+1)^(q*(d+6)):=Nat.one_le_pow _ _ hp
  unfold uniformV
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega
theorem source_clock_compact (d D q:ℕ):∃ C j:ℕ,∀ S U L globalN R w,
    U≤D*(S+1)^q→L≤D*(S+1)^q→globalN≤D*(S+1)^q→R≤D*(S+1)^q→w≤D*(S+1)^q→
    tapeClock d (w+R+U) (budgetP d (uniformV d U L globalN R) w)≤C*(S+1)^j:=by
  let D':=D^(d+6)+4*D+1
  let q':=q*(d+6)
  obtain ⟨C,j,hC⟩:=tape_compact d D' q'
  refine ⟨C,j,fun S U L globalN R w hU hL hN hR hw=>?_⟩
  let V:=uniformV d U L globalN R
  have hV:=uniformV_compact d D q S U L globalN R hU hL hN hR
  have hw':w≤D'*(S+1)^q':=hw.trans (Nat.mul_le_mul (by unfold D';omega)
    (Nat.pow_le_pow_right (by omega) (show q≤q' by unfold q';nlinarith)))
  have hh:w+R+U≤w+2*V:=by unfold V uniformV;omega
  have H:=hC S V w hV hw'
  unfold tapeClock at H ⊢;exact (by gcongr : budgetP d V w*(1+calls d*(2*(w+R+U+budgetP d V w*calls d)+3))≤budgetP d V w*(1+calls d*(2*(w+2*V+budgetP d V w*calls d)+3))).trans H
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
