module
public import SharpSparseBases.AlgorithmTwoRawClock
import Mathlib.Tactic

/-! # Ordinary physical source wire for each actual two-factor coefficient
request within the derived closed input and clock bounds. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Binary Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

def htwoAddressInputBound (N l B d D : ℕ) : ℕ :=
  htwoRawBound N l 0 B d D+D*(d*(B+1)+1)+2

theorem htwoAddressInput_bound (N l B d D : ℕ) (caps : Degree) (fs : List Factor)
    (hd : caps.length=d) (hD : (degrees caps).length=D)
    (hraw : (AddressAction.actionsWire (B+1) (htwoCoefficientWidth N B)
      (AddressAction.factorActions caps fs)).length≤htwoRawBound N l 0 B d D) :
    AddressAction.inputLength (B+1) (htwoCoefficientWidth N B) (baseTable caps)
      (AddressAction.factorActions caps fs) [false]≤htwoAddressInputBound N l B d D := by
  unfold AddressAction.inputLength htwoAddressInputBound
  rw [htwoAddressTable_length,hd,hD]
  simp only [List.length_singleton]
  omega

theorem htwoAddress_request_run (N l B d D : ℕ) (caps : Degree) (fs : List Factor)
    (hN : fs.length=N) (hd : caps.length=d) (hD : (degrees caps).length=D)
    (hraw : (AddressAction.actionsWire (B+1) (htwoCoefficientWidth N B)
      (AddressAction.factorActions caps fs)).length≤htwoRawBound N l 0 B d D)
    (hc : ∀ x∈caps,x<2^(B+1))
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^(B+1))
    (hM : ∀ f∈fs,f.length≤4*(l+1)) :
    let w:=htwoCoefficientWidth N B
    let prev:=baseTable caps
    let acts:=AddressAction.factorActions caps fs
    let L:=AddressAction.inputLength (B+1) w prev acts [false]
    L≤htwoAddressInputBound N l B d D ∧
    ∃ z : TapeCfg AddressAction.Alphabet AddressAction.Phase AddressAction.Reg,
      ∃ t≤htwoAddressClockBound N l B d D,
      TrCfg (AddressAction.output [] (AddressScan.records (AddressScan.degreeWords (B+1) prev))
        (FactorLoop.rawDPWire w caps fs)) z ∧
      Ticks (TM1.step (tr AddressAction.machine)) t (packedTape L
        (AddressAction.input (AddressAction.actionsWire (B+1) w acts)
          (AddressScan.records (AddressScan.degreeWords (B+1) prev)) [false] none)) z := by
  dsimp only
  refine ⟨htwoAddressInput_bound N l B d D caps fs hd hD hraw,?_⟩
  obtain ⟨z,t,ht,hr,hT⟩:=AddressAction.actual_DP_wire_one_tape (B+1) (htwoCoefficientWidth N B) (4*(l+1))
    caps fs hc hf hM
  rw [hd] at ht
  exact ⟨z,t,ht.trans (htwoAddressClock_bound N l B d D caps fs hN hd hD hraw),hr,hT⟩

end SharpSparseBases.Algorithm
