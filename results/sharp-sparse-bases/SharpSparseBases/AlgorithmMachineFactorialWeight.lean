module
public import SharpSparseBases.AlgorithmMachineFactorialRange
public import SharpSparseBases.AlgorithmMachinePreparedMultiplier

/-! Actual denominator-clearing factorial weight from binary i and unary
l-i, without supplied factorials or factor list. The range generator
emits exact positive words; its output aliases the actual multiplier. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FactorialWeightTM2
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

abbrev Bank := FactorialRange.Bank ⊕ PreparedMultiplier.Bank
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
inductive Phase | range (p : FactorialRange.Phase) | product (p : PreparedMultiplier.Phase) | done deriving DecidableEq, Repr
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def streamSlot : PreparedMultiplier.Bank := .inl MultiplierProduct.stream
def productSlot (k : PreparedMultiplier.Bank) : Bank := if k=streamSlot then .inl .out else .inr k
def rangeLayout : Layout FactorialRange.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def productLayout : Layout PreparedMultiplier.Alphabet Alphabet :=
  ⟨⟨productSlot,by
    intro a b h
    by_cases ha : a=streamSlot <;> by_cases hb : b=streamSlot
    · exact ha.trans hb.symm
    · simp [productSlot,ha,hb] at h
    · simp [productSlot,ha,hb] at h
    · simpa [productSlot,ha,hb] using h⟩,fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .range p=>relocate rangeLayout Phase.range (fun _=>.product (.product .next)) (FactorialRange.machine p)
  | .product p=>relocate productLayout Phase.product (fun _=>.done) (PreparedMultiplier.machine p)
  | .done=>.halt

def otherBanks (w : ℕ) (k : PreparedMultiplier.Bank) : List Bool :=
  if k=streamSlot then [] else (PreparedMultiplier.input w 1 []).stk k

def owners (range : FactorialRange.Bank→List Bool) (product : PreparedMultiplier.Bank→List Bool) : Bank→List Bool
  | .inl j=>range j | .inr j=>product j
def input (w i n : ℕ) : Cfg :=
  ⟨some (.range .next),none,owners (FactorialRange.input w i n).stk (otherBanks w)⟩

def output (w i n : ℕ) : Cfg :=
  ⟨none,none,owners (FactorialRange.owners (bits w (i+n)) [] [] [] [])
    (PreparedMultiplier.output w (factorialWeight (i+n) i)).stk⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | range p=>rw [machine,relocate_calls];exact FactorialRange.stack_calls p
  | product p=>rw [machine,relocate_calls];exact (PreparedMultiplier.stack_calls p).trans (by decide)
  | done=>decide

theorem encoded_weight (w i n : ℕ) (hw : 0<w) (hfit : i+n<2^w)
    (hp : factorialWeight (i+n) i<2^w) :
    ∃ t≤n*(6*w+11)+3+n*(20*w^2+21*w+9)+2*w+7,
      Ticks (TM2.step machine) t (input w i n) (output w i n) := by
  have h₁:=FactorialRange.encoded_range w i n hfit
  have hr : Related rangeLayout Phase.range (fun _=>.product (.product .next))
      (FactorialRange.input w i n) (input w i n) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((FactorialRange.input w i n).stk k).map id=_
    rw [List.map_id]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next rangeLayout Phase.range (fun _=>.product (.product .next))
    FactorialRange.machine machine (fun _=>rfl) h₁ hr
  have hL : ∀ k,s (.inl k)=(FactorialRange.output w i n).stk k := by
    intro k
    have h:=congrFun hsv k
    change (s (.inl k)).map id=_ at h
    simpa [FactorialRange.output] using h
  have hR : ∀ k,s (.inr k)=otherBanks w k := by
    intro k
    apply hsf
    intro j
    change Sum.inr k ≠ Sum.inl j
    intro h;cases h
  have hx : 1<2^w := by
    have hh:=Nat.pow_lt_pow_right (by decide : 1<2) hw
    simpa using hh
  have hds : ∀ y∈factorialTail i n,0<y ∧ y<2^w := fun y hy=>
    let h:=factorialTail_mem_bounds i n y hy
    ⟨h.1,h.2.trans_lt hfit⟩
  have hprod : 1*(factorialTail i n).prod<2^w := by simpa [factorialTail_weight] using hp
  obtain ⟨t,ht,hT⟩:=PreparedMultiplier.encoded w 1 (factorialTail i n) hx hds hprod
  have hr' : Related productLayout Phase.product (fun _=>.done)
      (PreparedMultiplier.input w 1 (factorialTail i n))
      ⟨some (.product (.product .next)),none,s⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (s (productSlot k)).map id=_
    rw [List.map_id]
    by_cases hk : k=streamSlot
    · subst k
      simp [productSlot,streamSlot,MultiplierProduct.stream,hL,FactorialRange.output,FactorialRange.owners,
        PreparedMultiplier.input,PreparedMultiplier.owners,MultiplierProduct.input,MultiplierProduct.cfg,MultiplierProduct.owners]
    · rw [productSlot,ite_eq_right hk,hR,otherBanks,ite_eq_right hk]
      cases k with
      | inr k=>cases k;rfl
      | inl j=>cases j with
        | inl k=>cases k <;> rfl
        | inr z=>cases z <;> first | exact False.elim (hk rfl) | rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next productLayout Phase.product (fun _=>.done)
    PreparedMultiplier.machine machine (fun _=>rfl) hT hr'
  have hprodEq : 1*(factorialTail i n).prod=factorialWeight (i+n) i := by simp [factorialTail_weight]
  rw [hprodEq] at huv
  have hpout (k : PreparedMultiplier.Bank) : u (productSlot k)=(PreparedMultiplier.output w (factorialWeight (i+n) i)).stk k := by
    have hh:=congrFun huv k
    change (u (productSlot k)).map id=(PreparedMultiplier.output w (factorialWeight (i+n) i)).stk k at hh
    simpa only [List.map_id] using hh
  have hfr (j : FactorialRange.Bank) (hj : j≠.out) : u (.inl j)=s (.inl j) := by
    apply huf
    intro k
    change Sum.inl j≠productSlot k
    unfold productSlot
    split
    · intro he;exact hj (Sum.inl.inj he)
    · intro he;cases he
  have heq : u=(output w i n).stk := by
    funext k
    cases k with
    | inl j=>
      by_cases hj : j=FactorialRange.Bank.out
      · subst j
        have hh:=hpout streamSlot
        change u (.inl .out)=[] at hh
        exact hh
      · rw [hfr j hj,hL]
        cases j with
        | out=>exact False.elim (hj rfl)
        | _=>rfl
    | inr j=>
      by_cases hj:j=streamSlot
      · subst j
        have hh : u (.inr streamSlot)=s (.inr streamSlot) := by
          apply huf
          intro k
          change Sum.inr streamSlot≠productSlot k
          unfold productSlot
          split
          · intro he;cases he
          · intro he;exact ‹k≠streamSlot› (Sum.inr.inj he).symm
        rw [hh,hR]
        rfl
      · have hh:=hpout j
        rw [productSlot,ite_eq_right hj] at hh
        exact hh
  subst u
  have hlast : TM2.step machine ⟨some .done,none,(output w i n).stk⟩=some (output w i n):=rfl
  refine ⟨n*(6*w+11)+3+t+1,?_,?_⟩
  · rw [factorialTail_length] at ht;omega
  · exact ticks_join (ticks_join hs hu) (ticks_one hlast)

end SharpSparseBases.Algorithm.Binary.FactorialWeightTM2
