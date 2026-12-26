module
public import SharpSparseBases.AlgorithmMachineRawScore
public import SharpSparseBases.AlgorithmMachineScoreLoopTape

/-! Actual ordinary one-tape raw score contribution. The finite support
contains the literal raw cap/factor/query preparation, denominator
filter/product, and numeric coefficient updater. Input length is
measured before generated keys, addresses and products exist. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
set_option synthInstance.maxSize 1000
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

namespace PreparedMultiplier
instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→MultiplierProduct.Phase ⊕ (ReverseMove.Phase ⊕ Unit)
  | .product p=>.inl p | .move p=>.inr (.inl p) | .done=>.inr (.inr ())
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h;cases x <;> cases y <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end PreparedMultiplier

namespace SelectedMultiplier
instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→DenominatorSelect.Phase ⊕ (PreparedMultiplier.Phase ⊕ Unit)
  | .select p=>.inl p | .product p=>.inr (.inl p) | .done=>.inr (.inr ())
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h;cases x <;> cases y <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase

def inputLength (w i : ℕ) (ds : List ℕ) := w+i+(MultiplierProduct.wire w ds).length

theorem input_bound (w x i : ℕ) (ds : List ℕ) :
    Bounded (input w x i ds).stk (inputLength w i ds) := by
  intro k
  cases k with
  | inr k=>cases k <;> simp [input,owners,DenominatorSelect.owners,inputLength] ;omega
  | inl k=>
    cases k with
    | inr k=>simp [input,owners,PreparedMultiplier.owners,inputLength]
    | inl k=>
      cases k with
      | inr k=>cases k <;> simp [input,owners,PreparedMultiplier.owners,MultiplierProduct.owners,inputLength]
      | inl k=>
        cases k <;> simp [input,owners,PreparedMultiplier.owners,MultiplierProduct.owners,inputLength,bits_length] ;omega
end SelectedMultiplier

namespace RawScore
instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→RawCompactPrep.Phase ⊕ (SelectedMultiplier.Phase ⊕ (ScoreTerm.Phase ⊕ Bool))
  | .prep p=>.inl p | .multiplier p=>.inr (.inl p) | .score p=>.inr (.inr (.inl p))
  | .reset=>.inr (.inr (.inr false)) | .done=>.inr (.inr (.inr true))
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h;cases x <;> cases y <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem target_bound (w p a : ℕ) (k : ScoreTerm.Bank) :
    (targetInput w p a k).length≤w+p+1 := by
  cases k with
  | inr k=>
    cases k with
    | inr k=>cases k <;> simp [targetInput,ScoreTerm.owners] ;omega
    | inl k=>
      cases k with
      | mul k=>
        cases k with
        | inner k=>cases k <;> simp [targetInput,ScoreTerm.owners,MulAdd.owners,MultiplicationTM2.bank,
            MultiplicationMachine.start,MultiplicationMachine.cleanInner,AdditionTM2.bank]
        | _=>simp [targetInput,ScoreTerm.owners,MulAdd.owners,MultiplicationTM2.bank,
            MultiplicationMachine.start,MultiplicationMachine.cleanInner]
      | _=>simp [targetInput,ScoreTerm.owners,MulAdd.owners,bits_length]
  | inl k=>
    cases k with
    | inr k=>cases k <;> simp [targetInput,ScoreTerm.owners,CountCoefficient.owners,RowLookup.owners]
    | inl k=>
      cases k with
      | inr k=>cases k <;> simp [targetInput,ScoreTerm.owners,CountCoefficient.owners,BaseFactor.owners]
      | inl k=>
        cases k with
        | core k=>
          cases k with
          | stream=>simp [targetInput,ScoreTerm.owners,CountCoefficient.owners,BaseFactor.owners,
            RowBridge.owners,CoeffLoop.owners]
          | core k=>
            cases k with
            | mulAdd j=>
              cases j with
              | mul k=>cases k <;> simp [targetInput,ScoreTerm.owners,CountCoefficient.owners,
                BaseFactor.owners,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners]
              | _=>simp [targetInput,ScoreTerm.owners,CountCoefficient.owners,BaseFactor.owners,
                RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners]
            | _=>simp [targetInput,ScoreTerm.owners,CountCoefficient.owners,BaseFactor.owners,
              RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners]
        | zero=>simp [targetInput,ScoreTerm.owners,CountCoefficient.owners,BaseFactor.owners,
          RowBridge.owners,RowLoop.zeroWord];omega
        | _=>simp [targetInput,ScoreTerm.owners,CountCoefficient.owners,BaseFactor.owners,RowBridge.owners]

def inputLength (b w p i : ℕ) (caps q : Degree) (fs : List Factor) (ds : List ℕ) :=
  RawCompactPrep.inputLen b w caps fs q+SelectedMultiplier.inputLength (w+p) i ds+w+p+1

theorem input_bound (b w p a num index : ℕ) (caps q : Degree) (fs : List Factor) (ds : List ℕ) :
    Bounded (input b w p a num index caps q fs ds).stk (inputLength b w p index caps q fs ds) := by
  intro k
  cases k with
  | inl k=>
    have h:=target_bound w p a k
    change (targetInput w p a k).length≤_
    unfold inputLength
    omega
  | inr k=>
    cases k with
    | inl k=>
      change (if (prepAlias k).isSome then [] else (RawCompactPrep.input b w caps fs q).stk k).length≤_
      split
      · simp
      · have h:=RawCompactPrep.input_bound b w caps fs q k
        unfold inputLength
        omega
    | inr k=>
      change (if k=multiplierOut then [] else (SelectedMultiplier.input (w+p) num index ds).stk k).length≤_
      split
      · simp
      · have h:=SelectedMultiplier.input_bound (w+p) num index ds k
        unfold inputLength
        omega

def clock (b w p : ℕ) (caps q : Degree) (fs : List Factor) (pre post : List ℕ) (target M off : ℕ) :=
  let t:=RawPrice b w p caps q fs pre post target M off
  let L:=inputLength b w p pre.length caps q fs (pre++target::post)
  t*(1+4*(2*(L+t*4)+3))

theorem encoded_one_tape (b T W M : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hcap : ∀ x∈caps,x<2^b)
    (hmon : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hq : BoundedDegree caps q)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W) (hM : ∀ f∈fs,f.length≤M)
    (p a num : ℕ) (pre post : List ℕ) (target : ℕ) :
    let w:=FactorLoop.commonWidth fs T W
    let v:=w+p
    let c:=num*(pre++post).prod
    let x:=lookup (coefficientDP caps fs) q
    let ds:=pre++target::post
    num<2^v→(∀ y∈pre++post,0<y ∧ y<2^v)→c<2^v→c*x+a<2^v→
    ∃ i, CoeffLoop.degreeOffset q (degrees caps)=some i ∧
      ∃ z : TapeCfg Alphabet Phase Register,∃ t≤clock b w p caps q fs pre post target M (i*w),∃ r,
        TrCfg ⟨none,r,owners (ScoreTerm.owners
            (CountCoefficient.output w (encodeRow w (coefficientDP caps fs)) []).stk
            (MulAdd.afterAdd v c x a) [] [])
            (RawCompactPrep.output b w caps fs q).stk
            (SelectedMultiplier.output v c ds).stk⟩ z ∧
        Ticks (TM1.step (tr machine)) t (packedTape
          (inputLength b w p pre.length caps q fs ds) (input b w p a num pre.length caps q fs ds)) z := by
  intro w v c x ds hnum hden hc hfit
  obtain ⟨i,hi,n,hn,r,ht⟩:=encoded b T W M caps fs q hcap hmon hq hT hW hM
    p a num pre post target hnum hden hc hfit
  have hb:=input_bound b w p a num pre.length caps q fs ds
  obtain ⟨z,t,hprice,hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ hb) _ 4 hb stack_calls
  refine ⟨i,hi,z,t,hprice.trans ?_,r,hr,hs⟩
  change n≤RawPrice b w p caps q fs pre post target M (i*w) at hn
  change n*(1+4*(2*(inputLength b w p pre.length caps q fs ds+n*4)+3)) ≤
    RawPrice b w p caps q fs pre post target M (i*w)*(1+4*(2*(inputLength b w p pre.length caps q fs ds+
      RawPrice b w p caps q fs pre post target M (i*w)*4)+3))
  exact Nat.mul_le_mul hn (by omega)

end RawScore
end SharpSparseBases.Algorithm.Binary
