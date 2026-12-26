module
public import SharpSparseBases.AlgorithmMachineWeightedFactors
public import SharpSparseBases.AlgorithmMachineWeightedTagSource
public import SharpSparseBases.AlgorithmMachineCompactBounds

/-! Actual ordinary one-tape membership-word to source coefficient
factor preparation, with explicit polynomial overhead. The input is
literal membership flags, not precomputed coefficient weights or
monomial words. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedFactors
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
instance : Inhabited Phase:=⟨.head⟩
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
def inputLen (b w : ℕ) (ts : List (List Tag)) : ℕ := b+w+(wire ts).length+1
theorem input_bound (b w : ℕ) (ts : List (List Tag)) :
    Bounded (input b w ts).stk (inputLen b w ts) := by
  intro k;cases k with
  | mono k=>cases k <;> simp [input,cfg,inputLen,WeightedFactor.owners,TinyMono.owners,bits_length] <;> omega
  | source=>simp [input,cfg,inputLen,WeightedFactor.owners]; omega
  | work=>simp [input,cfg,inputLen,WeightedFactor.owners]
  | out=>simp [input,cfg,inputLen,WeightedFactor.owners]

theorem tag_degree_bound (t : Tag) : ∀ m∈WeightedTag.factor t,m.1.length≤4 := by
  decide +revert
theorem support_degree_bound (ts : List Tag) : ∀ m∈WeightedFactor.supportFactor ts,m.1.length≤4 := by
  intro m hm;rw [WeightedFactor.supportFactor,List.mem_flatMap] at hm
  obtain ⟨t,_,h⟩:=hm;exact tag_degree_bound t m h
theorem support_length_bound (ts : List Tag) : (WeightedFactor.supportFactor ts).length≤9*ts.length := by
  induction ts with
  | nil=>simp [WeightedFactor.supportFactor]
  | cons t ts ih=>
    have ht:=WeightedTag.factor_length t
    simp [WeightedFactor.supportFactor,List.flatMap_cons,List.length_append] at *
    omega
theorem supportWire_length (ts : List Tag) : (WeightedFactor.supportWire ts).length=6*ts.length+1 := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    have h : (WeightedFactor.tagWire t).length=6:=by cases t <;> rfl
    simp only [WeightedFactor.supportWire,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

def perToken (b w : ℕ) : ℕ := 7+WeightedTag.tagPrice b w+18*CompactBounds.monomialLen b w 4
theorem support_price_bound (b w : ℕ) (ts : List Tag) :
    WeightedFactor.price b w ts≤ts.length*perToken b w+6 := by
  have h:=CompactBounds.factorWire_bound b w 4 (9*ts.length)
    (WeightedFactor.supportFactor ts) (support_length_bound ts) (support_degree_bound ts)
  unfold WeightedFactor.price perToken CompactBounds.factorLen at *
  have h' : 2*((9*ts.length)*CompactBounds.monomialLen b w 4)=ts.length*(18*CompactBounds.monomialLen b w 4):=by ring
  have hm:=Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add,h'] at hm
  simp only [Nat.mul_add]
  omega

theorem loop_price_bound (b w : ℕ) (ts : List (List Tag)) :
   loopPrice b w ts≤(wire ts).length*(perToken b w+7) := by
  induction ts with
  | nil=>simp [loopPrice]
  | cons t ts ih=>
    have h:=support_price_bound b w t
    have hw : (wire (t::ts)).length=(WeightedFactor.supportWire t).length+1+(wire ts).length := by
      simp [wire,supportRecord,List.flatMap_cons];omega
    have hl:=supportWire_length t
    rw [hw,hl]
    change (1+WeightedFactor.price b w t)+loopPrice b w ts≤_
    have hm : t.length*(perToken b w)+7≤(6*t.length+1+1)*(perToken b w+7) := by nlinarith
    rw [Nat.add_mul]
    omega

def majorant (b w M : ℕ) : ℕ := M*(perToken b w+7)+1
def tapeClock (b w M : ℕ) : ℕ :=
  let T:=majorant b w M
  T*(1+4*(2*(b+w+M+1+4*T)+3))
theorem encoded_one_tape (b w : ℕ) (ts : List (List Tag)) (hb : 0<b) (hw : 0<w) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ n≤tapeClock b w (wire ts).length,
      TrCfg (output b w ts) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputLen b w ts) (input b w ts)) z := by
  obtain ⟨n,hn,h⟩:=encoded_factors b w ts hb hw
  have hB:=input_bound b w ts
  obtain ⟨z,m,hm,hr,hT⟩:=translate_run machine h (packedTape_related _ _ hB) _ 4 hB stack_calls
  refine ⟨z,m,hm.trans ?_,hr,hT⟩
  have hM:=loop_price_bound b w ts
  have hn' : n≤majorant b w (wire ts).length := by unfold majorant;omega
  unfold tapeClock inputLen
  exact Nat.mul_le_mul hn' (by omega)

theorem source_output (b w : ℕ) {B N : ℕ} (d : WeightedTagSource.Descr B N)
    (pre : List (ColumnToken B N)) (rest : List (List (ColumnToken B N))) :
    (output b w (WeightedTagSource.supports d pre rest)).stk .out =
      CompactFactor.factorsWire b w (aggregate (sampleOf (WeightedTagSource.term d).factors pre rest)).reverse := by
  simp only [output,WeightedFactor.owners]
  rw [show WeightedFactor.supportFactor=List.flatMap WeightedTag.factor from rfl,WeightedTagSource.supports_exact]
theorem source_one_tape (b w : ℕ) {B N : ℕ} (d : WeightedTagSource.Descr B N)
    (pre : List (ColumnToken B N)) (rest : List (List (ColumnToken B N))) (hb : 0<b) (hw : 0<w) :
    let ts:=WeightedTagSource.supports d pre rest
    ∃ z : TapeCfg Alphabet Phase Reg,∃ n≤tapeClock b w (wire ts).length,
      TrCfg (output b w ts) z ∧
      (output b w ts).stk .out=CompactFactor.factorsWire b w
        (aggregate (sampleOf (WeightedTagSource.term d).factors pre rest)).reverse ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputLen b w ts) (input b w ts)) z := by
  dsimp
  obtain ⟨z,n,hn,hr,ht⟩:=encoded_one_tape b w (WeightedTagSource.supports d pre rest) hb hw
  exact ⟨z,n,hn,hr,source_output b w d pre rest,ht⟩

end SharpSparseBases.Algorithm.Binary.WeightedFactors
