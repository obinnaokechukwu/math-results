module
public import SharpSparseBases.AlgorithmMachineWeightedJobPack

/-! Finite ordinary controller and polynomial raw packet preparation
clock, in actual initial mask/request and ready-owner bit lengths.
The computed factor payload length is itself bounded by the charged
factor generation clock, not counted as supplied input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedJobPack
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
instance : Inhabited Phase:=⟨.core (.read .request)⟩
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (a : Bool) : ∃ S,TM1.Supports (tr (machine a)) S := by
  have h : TM2.Supports (machine a) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports (machine a) h⟩
private theorem le_sum {x : ℕ} {xs : List ℕ} (h : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil=>simp at h
  | cons y ys ih=>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · have hh:=ih h;simp;omega
theorem field_size_le (fields : Fin 12→List Bool) (i : Fin 12) :
    (fields i).length≤FieldPacketWriter.size fields 12 := by
  have h : (fields i).length+2 ∈ (List.range 12).map
      (fun j=>(fields (FieldPacketWriter.atIdx j)).length+2) := by
    apply List.mem_map.mpr
    refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
    have he : FieldPacketWriter.atIdx i.val=i:=Fin.ext (FieldPacketWriter.atIdx_val _ i.isLt)
    rw [he]
  exact (Nat.le_add_right _ _).trans (le_sum h)

def readySize (fields : Fin 12→List Bool) : ℕ:=FieldPacketWriter.size (Function.update fields 4 []) 12
def inputLen (b w : ℕ) (mask : List Bool) (req : List Recount.Request) (fields : Fin 12→List Bool) (out : List Bool) : ℕ:=
  WeightedMaskFactors.inputLen b w mask req+readySize fields+out.length
theorem input_bound (b w : ℕ) (mask : List Bool) (req : List Recount.Request) (fields : Fin 12→List Bool) (out : List Bool) :
    Bounded (input b w mask req fields out).stk (inputLen b w mask req fields out) := by
  intro k
  cases k with
  | core k=>have h:=WeightedMaskFactors.input_bound b w mask req k; unfold inputLen;exact h.trans (by omega)
  | writer k=>
    cases k with
    | none=>simp [input,owners,ready,FieldPacket.owners,inputLen]
    | some i=>
      have h:=field_size_le (Function.update fields 4 []) i
      unfold inputLen readySize
      exact h.trans (by omega)
theorem payload_length_bound (b w : ℕ) (ts : List (List WeightedTag.Tag)) :
    (payload b w ts).length≤WeightedFactors.loopPrice b w ts+1 := by
  induction ts with
  | nil=>simp [payload,CompactFactor.factorsWire,WeightedFactors.loopPrice]
  | cons t ts ih=>
    have h : (payload b w (t::ts)).length=(payload b w ts).length+
        (CompactFactor.factorRecord b w (WeightedFactor.supportFactor t)).length := by
      simp [payload,CompactFactor.factorsWire,List.reverse_cons,List.flatMap_append];omega
    rw [h]
    change _ ≤ (1+WeightedFactor.price b w t)+WeightedFactors.loopPrice b w ts+1
    have hb : (CompactFactor.factorRecord b w (WeightedFactor.supportFactor t)).length≤WeightedFactor.price b w t:=by
      unfold CompactFactor.factorRecord WeightedFactor.price
      rw [CompactBounds.record_length]
      simp;omega
    omega
theorem size_le (fields : Fin 12→List Bool) (n L : ℕ) (h : ∀ i,(fields i).length≤L) :
    FieldPacketWriter.size fields n≤n*(L+2) := by
  induction n with
  | zero=>simp [FieldPacketWriter.size]
  | succ n ih=>rw [FieldPacketWriter.size_succ,Nat.succ_mul];have hh:=h (FieldPacketWriter.atIdx n);omega
def timeBound (b w L : ℕ) : ℕ:=
  let T:=WeightedMaskFactors.timeBound b w L
  T+12*(L+T+3)+3
def tapeClock (b w L : ℕ) : ℕ:=
  let T:=timeBound b w L
  T*(1+4*(2*(L+4*T)+3))
theorem time_bound (b w : ℕ) (mask : List Bool) (req : List Recount.Request)
    (ts : List (List WeightedTag.Tag)) (fields : Fin 12→List Bool) (out : List Bool)
    (he : req.map (Recount.requestHit mask)=WeightedFactors.wire ts) :
    Recount.clock req+WeightedFactors.loopPrice b w ts+2+
      FieldPacketWriter.size (actualFields b w ts fields) 12+3≤
      timeBound b w (inputLen b w mask req fields out) := by
  let L:=inputLen b w mask req fields out
  let T:=WeightedMaskFactors.timeBound b w L
  have hL : (Recount.recountWire req).length≤L := by unfold L inputLen WeightedMaskFactors.inputLen;omega
  have hh : (WeightedFactors.wire ts).length≤(Recount.recountWire req).length:=by rw [←he,List.length_map];exact Recount.count_le_wire _
  have hR:=Recount.clock_le req
  have hF:=WeightedFactors.loop_price_bound b w ts
  have hM:=Nat.mul_le_mul_right (WeightedFactors.perToken b w+7) (hh.trans hL)
  have hT : Recount.clock req+WeightedFactors.loopPrice b w ts+2≤T := by unfold T WeightedMaskFactors.timeBound;omega
  have hp:=payload_length_bound b w ts
  have hall : ∀ i,(actualFields b w ts fields i).length≤L+T+1 := by
    intro i
    by_cases hi:i=4
    · subst i;rw [actualFields,Function.update_self];omega
    · rw [actualFields,Function.update_of_ne hi]
      have h:=field_size_le (Function.update fields 4 []) i
      rw [Function.update_of_ne hi] at h
      unfold L inputLen readySize;omega
  have hs:=size_le (actualFields b w ts fields) 12 (L+T+1) hall
  unfold timeBound
  change _≤T+12*(L+T+3)+3
  omega

theorem encoded_one_tape (a : Bool) (b w : ℕ) (mask : List Bool) (req : List Recount.Request)
    (ts : List (List WeightedTag.Tag)) (fields : Fin 12→List Bool) (out : List Bool)
    (hb : 0<b) (hw : 0<w) (hv : WeightedMask.valid mask req)
    (he : req.map (Recount.requestHit mask)=WeightedFactors.wire ts) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ n≤tapeClock b w (inputLen b w mask req fields out),
      TrCfg (output a b w mask ts fields out) z ∧
      Ticks (TM1.step (tr (machine a))) n (packedTape (inputLen b w mask req fields out) (input b w mask req fields out)) z := by
  obtain ⟨n,hn,h⟩:=encoded_job a b w mask req ts fields out hb hw hv he
  have hB:=input_bound b w mask req fields out
  obtain ⟨z,m,hm,hr,hT⟩:=translate_run (machine a) h (packedTape_related _ _ hB) _ 4 hB (stack_calls a)
  have hbound:=hn.trans (time_bound b w mask req ts fields out he)
  refine ⟨z,m,hm.trans ?_,hr,hT⟩
  unfold tapeClock
  exact Nat.mul_le_mul hbound (by omega)

end SharpSparseBases.Algorithm.Binary.WeightedJobPack
