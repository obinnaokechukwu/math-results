module
public import SharpSparseBases.AlgorithmMachineFactorialWeight
public import SharpSparseBases.AlgorithmMachineTwoLocalTerms

/-! Complete local h2 term block from actual binary i, unary remaining
ell-i, actual completed draw count and raw column kinds. Factorial
weight is physically generated and reversed into the next child;
then actual powers and monomial words are emitted by the linked core. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFactorialTerms
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
abbrev Bank:=FactorialWeightTM2.Bank ⊕ TwoLocalTerms.Bank
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | factorial (p : FactorialWeightTM2.Phase) | reverse (p : ReverseMove.Phase)
  | terms (p : TwoLocalTerms.Phase) | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def weightReverse : FactorialWeightTM2.Bank:=.inr (.inr ())
def weight : TwoLocalTerms.Bank:=.inl .weight
def factorialLayout : Layout FactorialWeightTM2.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def reverseSlot : ReverseMove.Bank→Bank | .word=>.inl weightReverse | .out=>.inr weight
def reverseLayout : Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨reverseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def termsLayout : Layout TwoLocalTerms.Alphabet Alphabet:=
  ⟨⟨Sum.inr,fun _ _ h=>Sum.inr.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .factorial p=>relocate factorialLayout Phase.factorial (fun _=>.reverse .move) (FactorialWeightTM2.machine p)
  | .reverse p=>relocate reverseLayout Phase.reverse (fun _=>.terms (.powers (.copy false (.read true)))) (ReverseMove.machine p)
  | .terms p=>relocate termsLayout Phase.terms (fun _=>.done) (TwoLocalTerms.machine p)
  | .done=>.halt
def owners (a : FactorialWeightTM2.Bank→List Bool) (b : TwoLocalTerms.Bank→List Bool):Bank→List Bool
  | .inl j=>a j | .inr j=>b j
def initialTerms (b w i n : ℕ) (out raw : List Bool) : TwoLocalTerms.Bank→List Bool :=
  Function.update (TwoLocalTerms.input b w i n 0 out raw).stk weight []
def finalFactorial (w i rem : ℕ) : FactorialWeightTM2.Bank→List Bool :=
  Function.update (FactorialWeightTM2.output w i rem).stk weightReverse []
def input (b w i rem n : ℕ) (out raw : List Bool) : Cfg :=
  ⟨some (.factorial (.range .next)),none,
    owners (FactorialWeightTM2.input w i rem).stk (initialTerms b w i n out raw)⟩
def output (b w i rem n : ℕ) (out raw : List Bool) : Cfg :=
  ⟨none,none,owners (finalFactorial w i rem)
    (TwoLocalTerms.output b w i n (factorialWeight (i+rem) i) out raw).stk⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤4 := by
  cases p with
  | factorial p=>rw [machine,relocate_calls];exact FactorialWeightTM2.stack_calls p
  | reverse p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | terms p=>rw [machine,relocate_calls];exact (TwoLocalTerms.stack_calls p).trans (by decide)
  | done=>decide

theorem encoded_local (b w i rem n : ℕ) (k : TwoPlanList.Kind) (out raw : List Bool)
    (hw : 0<w) (hi : i+rem<2^w) (hn : n<2^w)
    (hW : factorialWeight (i+rem) i<2^w)
    (h1 : factorialWeight (i+rem) i*n<2^w)
    (h2 : factorialWeight (i+rem) i*n*n<2^w) :
    ∃ t≤rem*(6*w+11)+3+rem*(20*w^2+21*w+9)+2*w+7+
      (w+2)+(40*w^2+38*w+18+k.wire.length+TwoPlanList.prices b w k.plan)+1,
    Ticks (TM2.step machine) t (input b w i rem n out (k.wire++raw))
      (output b w i rem n
        ((TwoPlanList.wires b w i n (factorialWeight (i+rem) i) k.plan).reverse++out) raw) := by
  let W:=factorialWeight (i+rem) i
  let init:=initialTerms b w i n out (k.wire++raw)
  let F:=(FactorialWeightTM2.output w i rem).stk
  obtain ⟨t,ht,h⟩:=FactorialWeightTM2.encoded_weight w i rem hw hi hW
  have hr : Related factorialLayout Phase.factorial (fun _=>.reverse .move)
      (FactorialWeightTM2.input w i rem) (input b w i rem n out (k.wire++raw)) := by
    refine ⟨rfl,rfl,?_⟩;funext j;change (((FactorialWeightTM2.input w i rem).stk j).map id)=_;simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next factorialLayout Phase.factorial (fun _=>.reverse .move)
    FactorialWeightTM2.machine machine (fun _=>rfl) h hr
  have he : u=owners F init := by
    funext q
    cases q with
    | inl q=>have h:=congrFun huv q;change (u (.inl q)).map id=F q at h;simpa [owners] using h
    | inr q=>exact huf _ (by intro a;change Sum.inr q≠Sum.inl a;intro h;cases h)
  subst u
  have hm:=ReverseMove.encoded (bits w W).reverse [] none
  have hr' : Related reverseLayout Phase.reverse (fun _=>.terms (.powers (.copy false (.read true))))
      (ReverseMove.cfg (some .move) none (bits w W).reverse [])
      ⟨some (.reverse .move),none,owners F init⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext j;change ((owners F init (reverseSlot j)).map id)=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨v,hv,hvv,hvf⟩:=halt_to_next reverseLayout Phase.reverse (fun _=>.terms (.powers (.copy false (.read true))))
    ReverseMove.machine machine (fun _=>rfl) hm hr'
  let I:=(TwoLocalTerms.input b w i n W out (k.wire++raw)).stk
  have hI (q : TwoLocalTerms.Bank) (hq : q≠weight) : I q=init q := by
    rw [show init q=(TwoLocalTerms.input b w i n 0 out (k.wire++raw)).stk q by
      simp [init,initialTerms,Function.update_of_ne,hq]]
    cases q with
    | inr q=>
      cases q with
      | inr q=>rfl
      | inl q=>cases q <;> rfl
    | inl q=>cases q <;> first | rfl | exact False.elim (hq rfl) | (rename_i side bank;cases side <;> cases bank <;> rfl)
  have hv' : v=owners (finalFactorial w i rem) I := by
    funext q
    cases q with
    | inl q=>
      by_cases hq : q=weightReverse
      · subst q
        have h:=congrFun hvv ReverseMove.Bank.word
        change (v (.inl weightReverse)).map id=[] at h
        simpa [owners,finalFactorial] using h
      · have h:=hvf (.inl q) (by intro j;cases j <;> first | exact fun h=>hq (Sum.inl.inj h) | (intro h;cases h))
        simpa [owners,finalFactorial,Function.update_of_ne,hq,F] using h
    | inr q=>
      by_cases hq:q=weight
      · subst q
        have h:=congrFun hvv ReverseMove.Bank.out
        change (v (.inr weight)).map id=(bits w W).reverse.reverse++[] at h
        simpa [owners,I,weight,TwoLocalTerms.input,TwoLocalTerms.owners,TwoPowers.input,TwoPowers.owners] using h
      · have h:=hvf (.inr q) (by intro j;cases j <;> first | exact fun h=>hq (Sum.inr.inj h) | (intro h;cases h))
        change v (.inr q)=I q
        rw [hI q hq]
        exact h
  subst v
  obtain ⟨s,hs,hT⟩:=TwoLocalTerms.encoded_terms b w i n W k out raw hW hn h1 h2
  have hr'' : Related termsLayout Phase.terms (fun _=>.done)
      (TwoLocalTerms.input b w i n W out (k.wire++raw))
      ⟨some (.terms (.powers (.copy false (.read true)))),none,owners (finalFactorial w i rem) I⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j;change (I j).map id=_;simp [I]
  obtain ⟨z,hz,hzv,hzf⟩:=halt_to_next termsLayout Phase.terms (fun _=>.done)
    TwoLocalTerms.machine machine (fun _=>rfl) hT hr''
  let newout:=(TwoPlanList.wires b w i n W k.plan).reverse++out
  have hz' : z=(output b w i rem n newout raw).stk := by
    funext q
    cases q with
    | inl q=>exact hzf _ (by intro k;change Sum.inl q≠Sum.inr k;intro h;cases h)
    | inr q=>have h:=congrFun hzv q;change (z (.inr q)).map id=_ at h;simpa [output,owners,W,newout,TwoLocalTerms.output] using h
  rw [hz'] at hz
  have hlast : TM2.step machine ⟨some .done,none,(output b w i rem n newout raw).stk⟩=
      some (output b w i rem n newout raw):=rfl
  have hf:=ticks_join (ticks_join (ticks_join hu hv) hz) (ticks_one hlast)
  refine ⟨_,?_,hf⟩
  simp [bits_length]
  omega

def localMonomials (l f i : ℕ) (k : TwoPlanList.Kind) : Factor :=
  k.plan.map (TwoPlan.eval i (f+i) (factorialWeight l i))

theorem localMonomials_first (l f i : ℕ) (c : ColumnKind) :
    localMonomials l f i (.first c) =
      (multiplicityW c (f+i)).map (fun m=>(i::m.1,factorialWeight l i*m.2)) := firstPlan_exact l f i c
theorem localMonomials_pair (l f i : ℕ) (c d : ColumnKind) :
    localMonomials l f i (.pair c d) =
      (multiplicityW c (f+i)).flatMap (fun m=>(multiplicityW d (f+i)).map
        (fun n=>(i::(m.1++n.1),factorialWeight l i*m.2*n.2))) := pairPlan_exact l f i c d
theorem localWire_exact (b w l f i : ℕ) (k : TwoPlanList.Kind) :
    TwoPlanList.wires b w i (f+i) (factorialWeight l i) k.plan =
      (localMonomials l f i k).flatMap (CompactEntry.monomialWire b w) := by
  simp [TwoPlanList.wires,localMonomials,List.flatMap_map]
  rfl
theorem plan_price_bound (b w : ℕ) (k : TwoPlanList.Kind) :
    TwoPlanList.prices b w k.plan≤4*(27*b+3*w+56)+2 := by
  have h (p : TwoPlan) : TwoMonomial.price b w p+1≤27*b+3*w+56 := by
    cases h:p.second <;> simp [TwoMonomial.price,h] <;> omega
  unfold TwoPlanList.prices
  have hsum : (k.plan.map fun p=>TwoMonomial.price b w p+1).sum≤k.plan.length*(27*b+3*w+56) := by
    induction k.plan with
    | nil=>simp
    | cons a ps ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; exact (Nat.add_le_add (h a) ih).trans_eq (Nat.add_comm _ _)
  exact Nat.add_le_add_right (hsum.trans (Nat.mul_le_mul_right _ (TwoPlanList.plan_length k))) _
end SharpSparseBases.Algorithm.Binary.TwoFactorialTerms
