module
public import SharpSparseBases.AlgorithmMachineScoreTerm
public import SharpSparseBases.AlgorithmMachineAddressSource

/-! # Physical raw degree-address preparation and score contribution.
The actual emitted rawDPWire bank is the identical physical score-DP
stream bank. The expanded exponent/action queue and degree records
are explicitly encoded inputs; no offset or previous coefficient
oracle. A paid reset transfers control to the exact score-term machine. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressScore
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker CountedStackCompiler

abbrev Bank := ScoreTerm.Bank ⊕ AddressAction.Bank
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | address (p : AddressAction.Phase) | reset | score (p : ScoreTerm.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def streamBank : ScoreTerm.Bank := .inl (.inl (.inl (.core .stream)))
def addressSlot (b : AddressAction.Bank) : Bank :=
  if b=some .stream then .inl streamBank else .inr b
def addressLayout : Layout AddressAction.Alphabet Alphabet :=
  ⟨⟨addressSlot,by
    intro a b h
    by_cases ha:a=some .stream <;> by_cases hb:b=some .stream <;>
      simp_all [addressSlot]⟩,fun _=>Equiv.refl Bool⟩
def scoreLayout : Layout ScoreTerm.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .address p=>relocate addressLayout Phase.address (fun _=>.reset) (AddressAction.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.score (.coeff (.dp (.base .next))))
  | .score p=>relocate scoreLayout Phase.score (fun _=>.done) (ScoreTerm.machine p)
  | .done=>.halt

def owners (s : ∀ b,List (ScoreTerm.Alphabet b)) (queue table : List Bool) :
    ∀ b,List (Alphabet b)
  | .inl b=>s b
  | .inr b=>AddressQueueLoad.owners queue [] [] [] table [] b
def input (D w off p c a : ℕ) (queue table : List Bool) : Cfg :=
  ⟨some (.address .next),none,
    owners (ScoreTerm.input D w off p c a [false]).stk queue table⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | address p=>rw [machine,relocate_calls];exact (AddressAction.stack_calls p).trans (by decide)
  | score p=>rw [machine,relocate_calls];exact ScoreTerm.stack_calls p
  | reset=>decide
  | done=>decide

theorem encoded (caps : Degree) (fs : List Factor) (b T W M : ℕ)
    (hcap : ∀ x∈caps,x<2^b)
    (hmon : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W)
    (hM : ∀ f∈fs,f.length≤M)
    (q : Degree) (s : CoeffLoop.Split) (hq : CoeffLoop.splitTable q (coefficientDP caps fs)=some s)
    (p c a : ℕ) :
    let w:=FactorLoop.commonWidth fs T W
    let v:=w+p
    let D:=(degrees caps).length
    let off:=s.pre.length*w
    let x:=lookup (coefficientDP caps fs) q
    let table:=AddressScan.records (AddressScan.degreeWords b (baseTable caps))
    let queue:=AddressAction.actionsWire b w (AddressAction.factorActions caps fs)
    c<2^v→c*x+a<2^v→
    ∃ n≤AddressAction.price b w (baseTable caps) (AddressAction.factorActions caps fs) [false]+
        (D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*off+3*w+12+
          (2*w+p+4)+(20*v^2+26*v+11)+1)+2,
      ∃ r,Ticks (TM2.step machine) n (input D w off p c a queue table)
        ⟨none,r,owners (ScoreTerm.owners
            (CountCoefficient.output w (encodeRow w (coefficientDP caps fs)) []).stk
            (MulAdd.afterAdd v c x a) [] []) [] table⟩ := by
  intro w v D off x table queue hc hfit
  let wire:=FactorLoop.rawDPWire w caps fs
  obtain ⟨n,hn,ht⟩:=AddressAction.actual_DP_wire b w caps fs hcap hmon
  have hrel : Related addressLayout Phase.address (fun _=>.reset)
      (AddressAction.input queue table [false] none) (input D w off p c a queue table) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    by_cases h:k=some .stream
    · subst k
      rfl
    · change ((input D w off p c a queue table).stk (addressSlot k)).map id=_
      rw [List.map_id_fun]
      simp [addressSlot,h,input,owners,AddressAction.input,AddressAction.active]
      cases k
      · rfl
      · rename_i k
        cases k <;> first | rfl | (rename_i j; cases j <;> rfl)
  obtain ⟨u,hu,hview,hframe⟩:=halt_to_next addressLayout Phase.address (fun _=>.reset)
    AddressAction.machine machine (fun _=>rfl) ht hrel
  have hreset : TM2.step machine ⟨some .reset,some false,u⟩=
    some ⟨some (.score (.coeff (.dp (.base .next)))),none,u⟩ := rfl
  have hscore : Related scoreLayout Phase.score (fun _=>.done)
      (ScoreTerm.input D w off p c a wire) ⟨some (.score (.coeff (.dp (.base .next)))),none,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (u (.inl k)).map id=_
    rw [List.map_id_fun]
    by_cases h:k=streamBank
    · subst k
      have he:=congrFun hview (some AddressTerm.Bank.stream)
      change (u (.inl streamBank)).map id=wire at he
      rw [List.map_id_fun] at he
      exact he
    · rw [hframe (.inl k) (by
        intro j e
        change Sum.inl k=addressSlot j at e
        by_cases hj:j=some .stream
        · rw [addressSlot,ite_eq_left hj] at e
          exact h (Sum.inl.inj e)
        · rw [addressSlot,ite_eq_right hj] at e
          cases e)]
      change (ScoreTerm.input D w off p c a [false]).stk k=_
      cases k with
      | inr k=>cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
      | inl k=>
        cases k with
        | inr k=>rfl
        | inl k=>
          cases k with
          | inr k=>cases k <;> rfl
          | inl k=>
            cases k with
            | core k=>
              cases k with
              | stream=>exact False.elim (h rfl)
              | core k=>rfl
            | _=>rfl
  obtain ⟨m,hm,r,hmt⟩:=ScoreTerm.encoded caps fs T W M hT hW hM q s hq p c a hc hfit
  obtain ⟨z,hz,hzView,hzFrame⟩:=halt_to_next scoreLayout Phase.score (fun _=>.done)
    ScoreTerm.machine machine (fun _=>rfl) hmt hscore
  let fin:=ScoreTerm.owners (CountCoefficient.output w (encodeRow w (coefficientDP caps fs)) []).stk
            (MulAdd.afterAdd v c x a) [] []
  have he:z=owners fin [] table := by
    funext k
    cases k with
    | inl k=>
      have hh:=congrFun hzView k
      change (z (.inl k)).map id=fin k at hh
      rw [List.map_id_fun] at hh
      exact hh
    | inr k=>
      rw [hzFrame (.inr k) (by intro b e;cases e)]
      change u (.inr k)=_
      by_cases hk:k=some .stream
      · subst k
        rw [hframe _ (by
          intro j e
          change Sum.inr (some AddressTerm.Bank.stream)=addressSlot j at e
          by_cases hj:j=some .stream
          · rw [addressSlot,ite_eq_left hj] at e
            cases e
          · rw [addressSlot,ite_eq_right hj] at e
            exact hj (Sum.inr.inj e).symm)]
        rfl
      · have hh:=congrFun hview k
        change (u (addressSlot k)).map id=AddressQueueLoad.owners [] [] [] [] table wire k at hh
        simp only [List.map_id_fun,id_eq,addressSlot] at hh
        rw [ite_eq_right hk] at hh
        rw [hh]
        cases k with
        | none=>rfl
        | some k=>cases k <;> first | rfl | exact False.elim (hk rfl) |
          (rename_i j;cases j <;> rfl)
  have hhalt : TM2.step machine ⟨some .done,r,z⟩=some ⟨none,r,owners fin [] table⟩ := by
    rw [he];rfl
  refine ⟨n+1+m+1,?_,r,ticks_join (ticks_join (ticks_join hu (ticks_one hreset)) hz) (ticks_one hhalt)⟩
  change m≤D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*off+3*w+12+
          (2*w+p+4)+(20*v^2+26*v+11)+1 at hm
  omega

end SharpSparseBases.Algorithm.Binary.AddressScore
