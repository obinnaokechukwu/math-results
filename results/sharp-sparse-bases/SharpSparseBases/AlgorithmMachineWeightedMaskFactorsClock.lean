module
public import SharpSparseBases.AlgorithmMachineWeightedMaskFactors

/-! Standard ordinary compiler and polynomial clock for the actual
incidence lookup + compact factor generation. The request addresses
remain explicit input, all membership bits and factor records are
computed by the machine. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
deriving instance DecidableEq, Fintype for Recount.Phase
namespace WeightedMaskFactors
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
deriving instance Fintype, DecidableEq for Phase
instance : Inhabited Phase:=⟨.read .request⟩
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
def inputLen (b w : ℕ) (mask : List Bool) (req : List Recount.Request) : ℕ:=
  b+w+mask.length+(Recount.recountWire req).length+1
theorem input_bound (b w : ℕ) (mask : List Bool) (req : List Recount.Request) :
    Bounded (input b w mask req).stk (inputLen b w mask req) := by
  intro k
  cases k with
  | factor k=>cases k with
    | mono k=>cases k <;> simp [input,cfg,owners,WeightedFactor.owners,TinyMono.owners,inputLen,bits_length] <;> omega
    | source | work | out=>simp [input,cfg,owners,WeightedFactor.owners,inputLen]
  | read k=>cases k with
    | read k=>cases k with
      | data=>simp [input,cfg,owners,Recount.owners,RowLookup.owners,inputLen]; omega
      | skip | width | work | reversed | out=>simp [input,cfg,owners,Recount.owners,RowLookup.owners,inputLen]
    | stream=>simp [input,cfg,owners,Recount.owners,inputLen]; omega
    | marksRev | marks=>simp [input,cfg,owners,Recount.owners,inputLen]
def timeBound (b w L : ℕ) : ℕ:=7*L+3+L*(WeightedFactors.perToken b w+7)+2
def tapeClock (b w L : ℕ) : ℕ:=
  let T:=timeBound b w L
  T*(1+4*(2*(L+4*T)+3))
theorem encoded_one_tape (b w : ℕ) (mask : List Bool) (req : List Recount.Request)
    (ts : List (List WeightedTag.Tag)) (hb : 0<b) (hw : 0<w)
    (hv : WeightedMask.valid mask req) (he : req.map (Recount.requestHit mask)=WeightedFactors.wire ts) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ n≤tapeClock b w (inputLen b w mask req),
      TrCfg (output b w mask ts) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputLen b w mask req) (input b w mask req)) z := by
  obtain ⟨n,hn,h⟩:=encoded_raw_factors b w mask req ts hb hw hv he
  have hB:=input_bound b w mask req
  obtain ⟨z,m,hm,hr,hT⟩:=translate_run machine h (packedTape_related _ _ hB) _ 4 hB stack_calls
  have hL : (WeightedFactors.wire ts).length≤(Recount.recountWire req).length:=by
    rw [←he,List.length_map];exact Recount.count_le_wire req
  have hC:=Recount.clock_le req
  have hF:=WeightedFactors.loop_price_bound b w ts
  have hbound : n≤timeBound b w (inputLen b w mask req) := by
    have h₁ : (Recount.recountWire req).length≤ inputLen b w mask req:=by unfold inputLen;omega
    have h₂:=Nat.mul_le_mul_right (WeightedFactors.perToken b w+7) (hL.trans h₁)
    unfold timeBound;omega
  refine ⟨z,m,hm.trans ?_,hr,hT⟩
  unfold tapeClock
  exact Nat.mul_le_mul hbound (by omega)

theorem source_one_tape (b w : ℕ) {B N : ℕ} (d : WeightedTagSource.Descr B N)
    (pre : List (ColumnToken B N)) (rest : List (List (ColumnToken B N))) (hb : 0<b) (hw : 0<w) :
    let req:=WeightedMask.factorsRequests d.kind ((pre.map fun t=>[t])++rest)
    let ts:=WeightedTagSource.supports d pre rest
    let mask:=WeightedMask.mask d.kind
    ∃ z : TapeCfg Alphabet Phase Reg,∃ n≤tapeClock b w (inputLen b w mask req),
      TrCfg (output b w mask ts) z ∧
      (output b w mask ts).stk (.factor .out)=CompactFactor.factorsWire b w
        (aggregate (sampleOf (WeightedTagSource.term d).factors pre rest)).reverse ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputLen b w mask req) (input b w mask req)) z := by
  dsimp
  obtain ⟨z,n,hn,hr,ht⟩:=encoded_one_tape b w _ _ _ hb hw
    (WeightedMask.factors_valid _ _) (WeightedMask.source_request_exact d pre rest)
  exact ⟨z,n,hn,hr,source_payload b w d pre rest,ht⟩

end WeightedMaskFactors
end SharpSparseBases.Algorithm.Binary
