module
public import SharpSparseBases.AlgorithmMachineTwoPowers
public import SharpSparseBases.AlgorithmMachineTwoPlanList

/-! Actual h2 local coefficient words feed the finite raw-kind emitter
by static bank aliasing. Neither coefficient powers nor monomials are
supplied. All arithmetic and term serialization is physically paid. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLocalTerms
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
abbrev Bank := TwoPowers.Bank ⊕ TwoPlanList.Bank
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | powers (p : TwoPowers.Phase) | terms (p : TwoPlanList.Phase) | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def weightSlot (p : Fin 3) : TwoPowers.Bank :=
  if p.val=0 then .weight else if p.val=1 then .mul false .accumulator else .mul true .accumulator
theorem weightSlot_inj : Function.Injective weightSlot := by
  intro p q h;fin_cases p <;> fin_cases q <;> first | rfl | cases h
def termSlot : TwoPlanList.Bank→Bank
  | .inl (.weight p)=>.inl (weightSlot p)
  | k=>.inr k
def powersLayout : Layout TwoPowers.Alphabet Alphabet := ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def termsLayout : Layout TwoPlanList.Alphabet Alphabet :=
  ⟨⟨termSlot,by
    intro a b h
    cases a with
    | inr a=>cases b <;> first | cases h;rfl | (rename_i j;cases j <;> cases h)
    | inl a=>
      cases a <;> cases b with
      | inr b=> cases h
      | inl b=>cases b <;> first | rfl | (apply congrArg Sum.inl;apply congrArg TwoMonomial.Bank.weight;apply weightSlot_inj;exact Sum.inl.inj h) | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .powers p=>relocate powersLayout Phase.powers (fun _=>.terms .mode) (TwoPowers.machine p)
  | .terms p=>relocate termsLayout Phase.terms (fun _=>.done) (TwoPlanList.machine p)
  | .done=>.halt
def owners (p : TwoPowers.Bank→List Bool) (q : TwoPlanList.Bank→List Bool) : Bank→List Bool
  | .inl b=>p b | .inr (.inl (.weight _))=>[] | .inr b=>q b
def termOwners (b w i n W : ℕ) (out raw : List Bool) : TwoPlanList.Bank→List Bool :=
  TwoPlanList.owners (TwoPlanList.state b w i n W out) raw
def input (b w i n W : ℕ) (out raw : List Bool) : Cfg :=
  ⟨some (.powers (.copy false (.read true))),none,
    owners (TwoPowers.input w W n).stk (termOwners b w i n W out raw)⟩
def output (b w i n W : ℕ) (out raw : List Bool) : Cfg :=
  ⟨none,none,owners (TwoPowers.output w W n).stk (termOwners b w i n W out raw)⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | powers p=>rw [machine,relocate_calls];exact TwoPowers.stack_calls p
  | terms p=>rw [machine,relocate_calls];exact TwoPlanList.stack_calls p
  | done=>decide

private theorem weight_value (w W n : ℕ) (p : Fin 3) :
    (TwoPowers.output w W n).stk (weightSlot p)=bits w (W*n^p.val) := by
  fin_cases p <;> simp [weightSlot,TwoPowers.output,TwoPowers.owners,pow_two,Nat.mul_assoc]

theorem encoded_terms (b w i n W : ℕ) (k : TwoPlanList.Kind) (out raw : List Bool)
    (hW : W<2^w) (hn : n<2^w) (h1 : W*n<2^w) (h2 : W*n*n<2^w) :
    ∃ t≤40*w^2+38*w+18+k.wire.length+TwoPlanList.prices b w k.plan,
      Ticks (TM2.step machine) t (input b w i n W out (k.wire++raw))
        (output b w i n W ((TwoPlanList.wires b w i n W k.plan).reverse++out) raw) := by
  obtain ⟨t,ht,h⟩:=TwoPowers.encoded_powers w W n hW hn h1 h2
  have hr : Related powersLayout Phase.powers (fun _=>.terms .mode)
      (TwoPowers.input w W n) (input b w i n W out (k.wire++raw)) := by
    refine ⟨rfl,rfl,?_⟩
    funext q;change ((TwoPowers.input w W n).stk q).map id=_;simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next powersLayout Phase.powers (fun _=>.terms .mode)
    TwoPowers.machine machine (fun _=>rfl) h hr
  have he : u=owners (TwoPowers.output w W n).stk (termOwners b w i n W out (k.wire++raw)) := by
    funext j
    cases j with
    | inl j=>have h:=congrFun huv j;change (u (.inl j)).map id=_ at h;simpa [owners,TwoPowers.output] using h
    | inr j=>
      rw [huf _ (by intro a; change Sum.inr j ≠ Sum.inl a; intro h;cases h)]
      cases j with
      | inl j=>cases j <;> rfl
      | inr j=>rfl
  subst u
  have hterm:=TwoPlanList.encoded_kind b w i n W k out raw none
  have hr' : Related termsLayout Phase.terms (fun _=>.done)
      (TwoPlanList.cfg .mode none b w i n W out (k.wire++raw))
      ⟨some (.terms .mode),none,owners (TwoPowers.output w W n).stk (termOwners b w i n W out (k.wire++raw))⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    change ((owners (TwoPowers.output w W n).stk (termOwners b w i n W out (k.wire++raw))) (termSlot j)).map id=_
    rw [List.map_id]
    cases j with
    | inr j=>rfl
    | inl j=>cases j <;> first | rfl | exact weight_value w W n _
  obtain ⟨v,hv,hvv,hvf⟩:=halt_to_next termsLayout Phase.terms (fun _=>.done)
    TwoPlanList.machine machine (fun _=>rfl) hterm hr'
  let newout:=(TwoPlanList.wires b w i n W k.plan).reverse++out
  have hget (j : TwoPlanList.Bank) : v (termSlot j)=termOwners b w i n W newout raw j := by
    have h:=congrFun hvv j;change (v (termSlot j)).map id=_ at h;simpa [termOwners,newout] using h
  have hframe (j : TwoPowers.Bank) (hj : ∀ p, j≠weightSlot p) :
      v (.inl j)=(TwoPowers.output w W n).stk j := by
    apply hvf
    intro q
    cases q with
    | inr q=>intro h;cases h
    | inl q=>cases q <;> first | exact fun h=>hj _ (Sum.inl.inj h) | (intro h;cases h)
  have hfin : v=(output b w i n W newout raw).stk := by
    funext j
    cases j with
    | inr j=>
      cases j with
      | inr j=>exact hget (.inr j)
      | inl j=>
        cases j with
        | weight p=>
          apply hvf
          intro q
          cases q with
          | inr q=>intro h;cases h
          | inl q=>cases q <;> intro h <;> cases h
        | index=>exact hget (.inl .index)
        | zero=>exact hget (.inl .zero)
        | one=>exact hget (.inl .one)
        | copyWork=>exact hget (.inl .copyWork)
        | word=>exact hget (.inl .word)
        | coordWork=>exact hget (.inl .coordWork)
        | degree=>exact hget (.inl .degree)
        | coeff=>exact hget (.inl .coeff)
        | monoWork=>exact hget (.inl .monoWork)
        | out=>exact hget (.inl .out)
    | inl j=>
      by_cases hh : ∃ p, j=weightSlot p
      · obtain ⟨p,rfl⟩:=hh
        have h:=hget (.inl (.weight p))
        change v (.inl (weightSlot p))=bits w (W*n^p.val) at h
        exact h.trans (weight_value w W n p).symm
      · exact hframe j (fun p h=>hh ⟨p,h⟩)
  rw [hfin] at hv
  have hlast : TM2.step machine ⟨some .done,none,(output b w i n W newout raw).stk⟩=
      some (output b w i n W newout raw):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join hu hv) (ticks_one hlast)⟩
end SharpSparseBases.Algorithm.Binary.TwoLocalTerms
