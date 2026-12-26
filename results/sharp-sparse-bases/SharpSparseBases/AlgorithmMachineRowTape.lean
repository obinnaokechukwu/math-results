module
public import SharpSparseBases.AlgorithmMachineRowLoop
public import SharpSparseBases.AlgorithmMachineCoeffLoopTape

/-! # Exact prepared whole coefficient row and ordinary bit-machine.
The finite controller executes every literal source coefficientStep
entry using the same previous-row owner and creates the complete
new row, not just a witness or isolated coefficient. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowLoop
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

instance : Inhabited Phase:=⟨.done⟩
def phaseCode : Phase→RowBridge.Phase ⊕ (CoeffLoop.Phase ⊕ Bool)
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

def rowInputLength (w : ℕ) (row : List Bool) (entries : List (List CoeffLoop.TermSpec)) :=
  row.length+w+(encodedRowStream w entries).length

theorem rowInput_bound (w : ℕ) (row : List Bool) (entries : List (List CoeffLoop.TermSpec)) :
    Bounded (input w row [] entries).stk (rowInputLength w row entries) := by
  intro k
  cases k with
  | core b=>
    cases b with
    | stream=>simp [input,RowBridge.owners,CoeffLoop.owners,rowInputLength]
    | core b=>
      cases b with
      | row=>simp [input,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,rowInputLength];omega
      | mulAdd j=>
        cases j with
        | mul k=>cases k <;> simp [input,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,rowInputLength]
        | _=>simp [input,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,rowInputLength]
      | _=>simp [input,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,rowInputLength]
  | zero=>simp [input,RowBridge.owners,zeroWord,rowInputLength]; omega
  | _=>simp [input,RowBridge.owners,rowInputLength]

def rowClock (w L : ℕ) (entries : List (List CoeffLoop.TermSpec)) :=
  let t:=price w L entries+1
  t*(1+4*(2*(L+t*4)+3))

theorem price_mono (w : ℕ) {L M : ℕ} (h : L≤M) (entries : List (List CoeffLoop.TermSpec)) :
    price w L entries≤price w M entries := by
  unfold price
  apply Nat.add_le_add_right
  induction entries with
  | nil=>rfl
  | cons qs rest ih=>
    simp only [List.map_cons,List.sum_cons]
    have h' : qs.length*(3*L+20*w^2+35*w+27)≤qs.length*(3*M+20*w^2+35*w+27) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

theorem row_one_tape (w : ℕ) (row : List Bool) (entries : List (List CoeffLoop.TermSpec))
    (hq : ∀ qs∈entries,∀ q∈qs,q.Valid w row)
    (hf : ∀ qs∈entries,CoeffLoop.termSum qs<2^w) :
    let L:=rowInputLength w row entries
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤rowClock w L entries,
      TrCfg (output w row (resultRow w entries)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L (input w row [] entries)) z := by
  intro L
  obtain ⟨n,hn,ht⟩:=full_row w row [] entries hq hf
  have ht' : Ticks (TM2.step machine) n (input w row [] entries)
      (output w row (resultRow w entries)) := by simpa using ht
  obtain ⟨z,t,hb,hr,hs⟩:=translate_run machine ht'
    (packedTape_related _ _ (rowInput_bound w row entries)) _ 4
    (rowInput_bound w row entries) stack_calls
  refine ⟨z,t,hb.trans ?_,hr,hs⟩
  have hl : row.length≤L := by unfold L rowInputLength;omega
  have hprice:=price_mono w hl entries
  have hn' : n≤price w L entries+1 := by simp at hn;omega
  unfold rowClock
  exact Nat.mul_le_mul hn' (by omega)

def makeRowSpecs (w : ℕ) (caps : Degree) (f : Factor) (prev : CoeffTable) :
    List (List CoeffLoop.TermSpec) :=
  (degrees caps).map fun q=>CoeffLoop.makeSpecs w prev q f

theorem makeRowSpecs_result (w : ℕ) (caps : Degree) (f : Factor) (prev : CoeffTable) :
    resultRow w (makeRowSpecs w caps f prev)=encodeRow w (coeffStep caps f prev) := by
  unfold resultRow makeRowSpecs encodeRow coeffStep
  simp only [List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q _
  rw [CoeffLoop.makeSpecs_sum]
  rfl

theorem actual_coeffStep_row (w : ℕ) (caps : Degree) (f : Factor) (prev : CoeffTable)
    (hc : ∀ m∈f,m.2<2^w) (hp : ∀ p∈prev,p.2<2^w)
    (hfit : ∀ p∈coeffStep caps f prev,p.2<2^w) :
    let entries:=makeRowSpecs w caps f prev
    let row:=encodeRow w prev
    let L:=rowInputLength w row entries
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤rowClock w L entries,
      TrCfg (output w row (encodeRow w (coeffStep caps f prev))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L (input w row [] entries)) z := by
  intro entries row L
  have hq : ∀ qs∈entries,∀ q∈qs,q.Valid w row := by
    intro qs hqs
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hqs
    exact CoeffLoop.makeSpecs_valid w prev q f hc hp
  have hf : ∀ qs∈entries,CoeffLoop.termSum qs<2^w := by
    intro qs hqs
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hqs
    rw [CoeffLoop.makeSpecs_sum]
    exact hfit _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  obtain ⟨z,t,ht,hr,hs⟩:=row_one_tape w row entries hq hf
  rw [makeRowSpecs_result] at hr
  exact ⟨z,t,ht,hr,hs⟩

end SharpSparseBases.Algorithm.Binary.RowLoop
