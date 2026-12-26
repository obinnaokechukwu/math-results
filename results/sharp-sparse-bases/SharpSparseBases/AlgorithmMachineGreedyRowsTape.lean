module
public import SharpSparseBases.AlgorithmMachineGreedyRowsClock

/-! Ordinary one-tape finite-alphabet execution of the actual dense
source greedy row controller, uniform polynomial stage bound. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace RowCoverSite
def phaseCode:Phase→(Bool×DenseRowRead.Phase) ⊕ RowCoverIntersect.Phase ⊕ Unit
  | .read s p=>.inl (s,p) | .intersect p=>.inr (.inl p) | .done=>.inr (.inr ())
theorem phaseCode_inj:Function.Injective phaseCode:=by
  intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end RowCoverSite
namespace RowCoverRow
def phaseCode:Phase→RowCoverSite.Phase ⊕ ReverseMove.Phase ⊕ Fin 4
  | .site p=>.inl p | .reverse p=>.inr (.inl p)
  | .next=>.inr (.inr 0) | .reset=>.inr (.inr 1) | .emit=>.inr (.inr 2) | .done=>.inr (.inr 3)
theorem phaseCode_inj:Function.Injective phaseCode:=by
  intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end RowCoverRow
namespace GreedyRows
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
set_option synthInstance.maxSize 1000
def phaseCode:Phase→CopyWord.Phase ⊕ RowCoverRow.Phase ⊕ GreedyMaskStep.Phase ⊕ ReverseMove.Phase ⊕ Fin 3
  | .copy p=>.inl p | .row p=>.inr (.inl p) | .greedy p=>.inr (.inr (.inl p))
  | .reverse p=>.inr (.inr (.inr (.inl p)))
  | .next=>.inr (.inr (.inr (.inr 0)))
  | .emit=>.inr (.inr (.inr (.inr 1)))
  | .done=>.inr (.inr (.inr (.inr 2)))
theorem phaseCode_inj:Function.Injective phaseCode:=by
  intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
instance : Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
def inputLength (R C N t:ℕ) (I marks selected:List Bool):ℕ:=
  R+C+N+t+I.length+marks.length+selected.length
set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem input_bound (R C N t:ℕ) (I marks selected:List Bool):
    Bounded (input R C N t I marks selected).stk (inputLength R C N t I marks selected):=by
  intro k
  cases k with
  | row k=>
    cases k with
    | site k=>
      cases k with
      | read side b=>
        cases side <;> cases b with
        | horner k=>cases k <;> simp [input,ready,cfg,owners,rawRow,RowCoverRow.owners,RowCoverSite.input,
            RowCoverSite.cfg,RowCoverSite.owners,DenseRowRead.input,DenseRowRead.cfg,DenseRowRead.owners,LocalUnaryAddress.owners,
            DenseRowRead.tokens,RowLookup.tokens,inputLength] <;> omega
        | _=>simp [input,ready,cfg,owners,rawRow,RowCoverRow.owners,RowCoverSite.input,
            RowCoverSite.cfg,RowCoverSite.owners,DenseRowRead.input,DenseRowRead.cfg,DenseRowRead.owners,LocalUnaryAddress.owners,
            DenseRowRead.tokens,RowLookup.tokens,inputLength] <;> omega
      | _=>simp [input,ready,cfg,owners,rawRow,RowCoverRow.owners,RowCoverSite.input,RowCoverSite.cfg,
            RowCoverSite.owners,inputLength]
    | _=>simp [input,ready,cfg,owners,rawRow,RowCoverRow.owners]
  | greedy b=>cases b with
    | scan k=>cases k <;> simp [input,ready,cfg,owners,rawGreedy,GreedyMaskStep.owners,GreedyMaskScan.owners,inputLength] <;> omega
    | _=>simp [input,ready,cfg,owners,rawGreedy,GreedyMaskStep.owners,UnaryThreshold.z,inputLength] <;> omega
  | _=>simp [input,ready,cfg,owners,inputLength] <;> omega
def clock (R C N t:ℕ) (I marks selected:List Bool):ℕ:=
  let p:=polynomial R C N t
  p*(1+4*(2*(inputLength R C N t I marks selected+4*p)+3))
theorem encoded_one_tape (N C t:ℕ) (bs:List Block) (selected:List Bool) (hs:selected.length=N)
    (hb:∀ b∈bs,b.1.length=N ∧ b.2.length=C ∧ ∀ m∈b.2,m.length=N):
    let R:=bs.length
    let I:=flatI bs
    let M:=flatM bs
    let p:=scan selected t (List.replicate C false) bs
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤clock R C N t I M selected,
      TrCfg (output R (R*C) N C t I M selected p.1 p.2) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputLength R C N t I M selected) (input R C N t I M selected)) z := by
  intro R I M p
  obtain ⟨n,hn,ht⟩:=encoded N C t bs selected hs hb
  obtain ⟨z,m,hm,hr,hS⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound R C N t I M selected)) _ 4 (input_bound R C N t I M selected) stack_calls
  have hn':n≤polynomial R C N t:=hn.trans (initial_price R C N t)
  refine ⟨z,m,hm.trans ?_,hr,hS⟩
  unfold clock
  exact Nat.mul_le_mul hn' (by omega)
end GreedyRows
end SharpSparseBases.Algorithm.Binary
