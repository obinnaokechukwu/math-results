module
public import SharpSparseBases.AlgorithmMachineDenominatorSelect
public import SharpSparseBases.AlgorithmMachinePreparedMultiplier

/-! Actual per-term cleared magnitude from one retained denominator
table and a unary selected index. The selected list's output bank is
the actual product's input stream. Denominator source remains intact;
the resulting word is physically reversed for the score multiplier. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SelectedMultiplier
open Turing
open StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

abbrev Bank := PreparedMultiplier.Bank ⊕ DenominatorSelect.Bank
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | select (p : DenominatorSelect.Phase) | product (p : PreparedMultiplier.Phase) | done
deriving DecidableEq, Repr
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
def streamBank : PreparedMultiplier.Bank := .inl MultiplierProduct.stream
def selectSlot : DenominatorSelect.Bank→Bank
  | .out=>.inl streamBank
  | b=>.inr b
def selectLayout : Layout DenominatorSelect.Alphabet Alphabet :=
  ⟨⟨selectSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def productLayout : Layout PreparedMultiplier.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def productStart : PreparedMultiplier.Phase := .product .next
def machine : Phase→Stmt
  | .select p=>relocate selectLayout Phase.select (fun _=>.product productStart) (DenominatorSelect.machine p)
  | .product p=>relocate productLayout Phase.product (fun _=>.done) (PreparedMultiplier.machine p)
  | .done=>.halt
def owners (s : ∀ b,List (PreparedMultiplier.Alphabet b)) (source index : List Bool) :
    ∀ b,List (Alphabet b)
  | .inl b=>s b
  | .inr b=>DenominatorSelect.owners source index [] [] [] b
def input (w x i : ℕ) (ds : List ℕ) : Cfg :=
  ⟨some (.select (.head false)),none,
    owners (PreparedMultiplier.owners (MultiplierProduct.owners (bits w x).reverse [] [] [] []) [])
      (MultiplierProduct.wire w ds) (List.replicate i false)⟩
def output (w x : ℕ) (ds : List ℕ) : Cfg :=
  ⟨none,none,owners (PreparedMultiplier.output w x).stk (MultiplierProduct.wire w ds) []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | select p=>rw [machine,relocate_calls];exact DenominatorSelect.stack_calls p
  | product p=>rw [machine,relocate_calls];exact (PreparedMultiplier.stack_calls p).trans (by decide)
  | done=>decide

theorem encoded (w x : ℕ) (pre post : List ℕ) (target : ℕ)
    (hx:x<2^w) (hd : ∀ y∈pre++post,0<y ∧ y<2^w)
    (hprod:x*(pre++post).prod<2^w) :
    ∃ n≤3*(MultiplierProduct.wire w (pre++target::post)).length+pre.length+5+
      (pre++post).length*(20*w^2+21*w+9)+2*w+7,
      Ticks (TM2.step machine) n (input w x pre.length (pre++target::post))
        (output w (x*(pre++post).prod) (pre++target::post)) := by
  let ds:=pre++target::post
  let ys:=pre++post
  obtain ⟨n,hn,ht⟩:=DenominatorSelect.actual_denominators w pre post target
  have hrel : Related selectLayout Phase.select (fun _=>.product productStart)
      (DenominatorSelect.cfg (some (.head false)) none (MultiplierProduct.wire w ds)
        (List.replicate pre.length false) [] [] []) (input w x pre.length ds) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((input w x pre.length ds).stk (selectSlot k)).map id=_
    rw [List.map_id_fun]
    cases k <;> rfl
  obtain ⟨u,hu,hview,hframe⟩:=halt_to_next selectLayout Phase.select (fun _=>.product productStart)
    DenominatorSelect.machine machine (fun _=>rfl) ht hrel
  have hsel : ∀ b,u (selectSlot b)=DenominatorSelect.owners (MultiplierProduct.wire w ds) [] [] []
      (MultiplierProduct.wire w ys) b := by
    intro b
    have h:=congrFun hview b
    change (u (selectSlot b)).map id=_ at h
    simp only [List.map_id_fun,id_eq] at h
    exact h
  have hp : Related productLayout Phase.product (fun _=>.done)
      (PreparedMultiplier.input w x ys) ⟨some (.product productStart),none,u⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (u (.inl k)).map id=_
    rw [List.map_id_fun]
    by_cases hk:k=streamBank
    · subst k
      exact hsel .out
    · rw [hframe (.inl k) (by
        intro b e
        cases b with
        | out=>exact hk (Sum.inl.inj e)
        | _=>cases e)]
      change (PreparedMultiplier.owners (MultiplierProduct.owners (bits w x).reverse [] [] [] []) []) k=_
      cases k with
      | inr k=>rfl
      | inl k=>
        cases k with
        | inr k=>cases k <;> first | exact False.elim (hk rfl) | rfl
        | inl k=>cases k <;> rfl
  obtain ⟨m,hm,hmt⟩:=PreparedMultiplier.encoded w x ys hx hd hprod
  obtain ⟨z,hz,hzView,hzFrame⟩:=halt_to_next productLayout Phase.product (fun _=>.done)
    PreparedMultiplier.machine machine (fun _=>rfl) hmt hp
  have he:z=(output w (x*ys.prod) ds).stk := by
    funext k
    cases k with
    | inl k=>
      have h:=congrFun hzView k
      change (z (.inl k)).map id=_ at h
      simp only [List.map_id_fun,id_eq] at h
      exact h
    | inr k=>
      rw [hzFrame (.inr k) (by intro b e;cases e)]
      change u (.inr k)=_
      cases k with
      | out=>
        rw [hframe (.inr .out) (by intro b e;cases b <;> cases e)]
        rfl
      | source=>exact hsel .source
      | index=>exact hsel .index
      | saved=>exact hsel .saved
      | rev=>exact hsel .rev
  have hh : TM2.step machine ⟨some .done,none,z⟩=some (output w (x*ys.prod) ds) := by rw [he];rfl
  refine ⟨n+m+1,?_,ticks_join (ticks_join hu hz) (ticks_one hh)⟩
  change m≤(pre++post).length*(20*w^2+21*w+9)+2*w+6 at hm
  omega

end SharpSparseBases.Algorithm.Binary.SelectedMultiplier
