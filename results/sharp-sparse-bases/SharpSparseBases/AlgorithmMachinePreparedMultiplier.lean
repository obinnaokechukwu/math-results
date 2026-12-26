module
public import SharpSparseBases.AlgorithmMachineReverseMove

/-! Actual cleared magnitude producer in the orientation used by the
score multiplier. The physical product output is the same reverse-move
input bank; no copying or re-encoding of the numeric result. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PreparedMultiplier
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker CountedStackCompiler

abbrev Bank := MultiplierProduct.Bank ⊕ Unit
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | product (p : MultiplierProduct.Phase) | move (p : ReverseMove.Phase) | done
deriving DecidableEq, Repr
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def productLayout : Layout MultiplierProduct.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def moveSlot : ReverseMove.Bank→Bank
  | .word=>.inl MultiplierProduct.result
  | .out=>.inr ()
def moveLayout : Layout ReverseMove.Alphabet Alphabet :=
  ⟨⟨moveSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .product p=>relocate productLayout Phase.product (fun _=>.move .move) (MultiplierProduct.machine p)
  | .move p=>relocate moveLayout Phase.move (fun _=>.done) (ReverseMove.machine p)
  | .done=>.halt
def owners (s : ∀ b,List (MultiplierProduct.Alphabet b)) (out : List Bool) : ∀ b,List (Alphabet b)
  | .inl b=>s b | .inr _=>out
def input (w x : ℕ) (ds : List ℕ) : Cfg :=
  ⟨some (.product .next),none,owners (MultiplierProduct.input w x ds).stk []⟩
def output (w x : ℕ) : Cfg :=
  ⟨none,none,owners (MultiplierProduct.owners [] [] [] [] []) (bits w x).reverse⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | product p=>rw [machine,relocate_calls];exact MultiplierProduct.stack_calls p
  | move p=>rw [machine,relocate_calls];exact ReverseMove.stack_calls p
  | done=>decide

theorem encoded (w x : ℕ) (ds : List ℕ) (hx:x<2^w)
    (hd : ∀ y∈ds,0<y ∧ y<2^w) (hprod:x*ds.prod<2^w) :
    ∃ n≤ds.length*(20*w^2+21*w+9)+2*w+6,
      Ticks (TM2.step machine) n (input w x ds) (output w (x*ds.prod)) := by
  obtain ⟨n,hn,ht⟩:=MultiplierProduct.encoded w x ds hx hd hprod
  have hrel : Related productLayout Phase.product (fun _=>.move .move)
      (MultiplierProduct.input w x ds) (input w x ds) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((MultiplierProduct.input w x ds).stk k).map id=_
    simp
  obtain ⟨u,hu,hv,hframe⟩:=halt_to_next productLayout Phase.product (fun _=>.move .move)
    MultiplierProduct.machine machine (fun _=>rfl) ht hrel
  have hp : ∀ b,u (.inl b)=(MultiplierProduct.output w (x*ds.prod)).stk b := by
    intro b
    have h:=congrFun hv b
    change (u (.inl b)).map id=_ at h
    simp only [List.map_id_fun,id_eq] at h
    exact h
  have hx' : u (.inr ())=[]:=hframe _ (by intro k e;cases e)
  have hm:=ReverseMove.encoded (bits w (x*ds.prod)) [] none
  have hr : Related moveLayout Phase.move (fun _=>.done)
      (ReverseMove.cfg (some .move) none (bits w (x*ds.prod)) [])
      ⟨some (.move .move),none,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (u (moveSlot k)).map id=_
    rw [List.map_id_fun]
    cases k with
    | word=>change u (.inl MultiplierProduct.result)=_;rw [hp];rfl
    | out=>exact hx'
  obtain ⟨z,hz,hzView,hzFrame⟩:=halt_to_next moveLayout Phase.move (fun _=>.done)
    ReverseMove.machine machine (fun _=>rfl) hm hr
  have he:z=(output w (x*ds.prod)).stk := by
    funext k
    cases k with
    | inr k=>
      cases k
      have h:=congrFun hzView ReverseMove.Bank.out
      change (z (.inr ())).map id=(bits w (x*ds.prod)).reverse++[] at h
      simp only [List.map_id_fun,id_eq,List.append_nil] at h
      exact h
    | inl k=>
      by_cases hk:k=MultiplierProduct.result
      · subst k
        have h:=congrFun hzView ReverseMove.Bank.word
        change (z (.inl MultiplierProduct.result)).map id=[] at h
        simp only [List.map_id_fun,id_eq] at h
        exact h
      · rw [hzFrame _ (by
          intro b e
          cases b with
          | word=>exact hk (Sum.inl.inj e)
          | out=>cases e)]
        change u (.inl k)=_
        rw [hp]
        cases k with
        | inl k=>cases k <;> rfl
        | inr k=>cases k <;> first | rfl | exact False.elim (hk rfl)
  have hhalt : TM2.step machine ⟨some .done,none,z⟩=some (output w (x*ds.prod)) := by rw [he];rfl
  refine ⟨n+(w+2)+1,?_,?_⟩
  · omega
  · simp only [bits_length] at hz
    exact ticks_join (ticks_join hu hz) (ticks_one hhalt)

end SharpSparseBases.Algorithm.Binary.PreparedMultiplier
