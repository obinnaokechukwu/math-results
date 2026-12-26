module
public import SharpSparseBases.AlgorithmMachineFactorWire

/-! # Ordinary standard TM1 execution of the actual complete coefficient DP
A single finite machine consumes the prepared raw-degree wire, performs
every coefficient and row update in source order, physically swaps row
owners, and outputs the entire final source coefficient table. Its
polynomial clock accounts for actual encoded input and physical steps.
Initial base table and raw degree-wire production are separate stages. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FactorLoop
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→FactorBridge.Phase ⊕ (RowLoop.Phase ⊕ Bool)
  | .bridge p=>.inl p | .compute p=>.inr (.inl p)
  | .reset=>.inr (.inr false) | .done=>.inr (.inr true)
theorem phaseCode_injective : Function.Injective phaseCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [phaseCode]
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

def factorInputLength (w : ℕ) (row : List Bool) (es : List Entries) :=
  row.length+w+(encodedFactorStream w es).length

theorem factorInput_bound (w : ℕ) (row : List Bool) (es : List Entries) :
    Bounded (input w row es).stk (factorInputLength w row es) := by
  intro k
  cases k with
  | core b=>
    cases b with
    | stream=>simp [input,RowBridge.owners,CoeffLoop.owners,factorInputLength]
    | core b=>
      cases b with
      | row=>simp [input,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,factorInputLength];omega
      | mulAdd j=>
        cases j with
        | mul k=>cases k <;> simp [input,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,factorInputLength]
        | _=>simp [input,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,factorInputLength]
      | _=>simp [input,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,factorInputLength]
  | zero=>simp [input,RowBridge.owners,RowLoop.zeroWord,factorInputLength];omega
  | _=>simp [input,RowBridge.owners,factorInputLength]

theorem makeSpecs_length_le (w : ℕ) (prev : CoeffTable) (q : Degree) (f : Factor) :
    (CoeffLoop.makeSpecs w prev q f).length≤f.length := by
  unfold CoeffLoop.makeSpecs
  exact List.length_filterMap_le _ _

theorem makeRowSpecs_price (w L M : ℕ) (caps : Degree) (f : Factor) (prev : CoeffTable)
    (hf : f.length≤M) :
    RowLoop.price w L (RowLoop.makeRowSpecs w caps f prev) ≤
      (degrees caps).length*(M*(3*L+20*w^2+35*w+27)+4*w+10)+3 := by
  unfold RowLoop.price RowLoop.makeRowSpecs
  simp only [List.map_map]
  apply Nat.add_le_add_right
  generalize (degrees caps)=keys
  induction keys with
  | nil=>simp
  | cons q qs ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul,Function.comp_apply]
    have hlen:= (makeSpecs_length_le w prev q f).trans hf
    have hmul:=Nat.mul_le_mul_right (3*L+20*w^2+35*w+27) hlen
    omega

theorem price_append (w : ℕ) (row : List Bool) (es qs : List Entries) :
    price w row (es++qs)+3=price w row es+price w (lastRow w row es) qs := by
  induction es generalizing row with
  | nil=>simp [price,lastRow,Nat.add_comm]
  | cons e es ih=>
    simp only [price,lastRow,List.cons_append]
    have he:=ih (RowLoop.resultRow w e)
    omega

def rowMajorant (w D M : ℕ) : ℕ :=
  D*(M*(3*(D*w)+20*w^2+35*w+27)+4*w+10)+3

def factorMajorant (w D M n : ℕ) : ℕ :=
  n*(rowMajorant w D M+3*(D*w)+8)+3

theorem preparedFactors_price (w M : ℕ) (caps : Degree) (fs : List Factor)
    (hM : ∀ f∈fs,f.length≤M) :
    price w (encodeRow w (baseTable caps)) (preparedFactors w caps fs)≤
      factorMajorant w (degrees caps).length M fs.length := by
  induction fs with
  | nil=>simp [preparedFactors,price,factorMajorant]
  | cons f fs ih=>
    have hi:=ih (fun f hf=>hM f (by simp [hf]))
    have hrow := makeRowSpecs_price w ((degrees caps).length*w) M caps f
      (coefficientDP caps fs) (hM f (by simp))
    rw [preparedFactors]
    have ha:=price_append w (encodeRow w (baseTable caps)) (preparedFactors w caps fs)
      [RowLoop.makeRowSpecs w caps f (coefficientDP caps fs)]
    rw [preparedFactors_result] at ha
    have hprev : (encodeRow w (coefficientDP caps fs)).length=(degrees caps).length*w := by
      rw [encodeRow_length,coefficientDP_length]
    have hnew : (RowLoop.resultRow w (RowLoop.makeRowSpecs w caps f (coefficientDP caps fs))).length=
        (degrees caps).length*w := by
      rw [RowLoop.makeRowSpecs_result,encodeRow_length]
      simp [coeffStep]
    simp only [price,hprev,hnew] at ha
    unfold factorMajorant at hi ⊢
    unfold rowMajorant at hi ⊢
    simp only [List.length_cons,Nat.add_mul,one_mul] at *
    omega

def fullDPClock (w D M n L : ℕ) :=
  let t:=factorMajorant w D M n
  t*(1+4*(2*(L+t*4)+3))

theorem actual_DP_one_tape (caps : Degree) (fs : List Factor) (T W M : ℕ)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W)
    (hM : ∀ f∈fs,f.length≤M) :
    let w:=commonWidth fs T W
    let row:=encodeRow w (baseTable caps)
    let es:=preparedFactors w caps fs
    let L:=factorInputLength w row es
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤fullDPClock w (degrees caps).length M fs.length L,
      TrCfg (output w (encodeRow w (coefficientDP caps fs))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L (input w row es)) z := by
  intro w row es L
  obtain ⟨n,hn,ht⟩:=actual_DP_loop caps fs T W hT hW
  obtain ⟨z,t,hb,hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (factorInput_bound w row es)) _ 4
    (factorInput_bound w row es) stack_calls
  refine ⟨z,t,hb.trans ?_,hr,hs⟩
  have hn' := hn.trans (preparedFactors_price w M caps fs hM)
  unfold fullDPClock
  exact Nat.mul_le_mul hn' (by omega)

end SharpSparseBases.Algorithm.Binary.FactorLoop
