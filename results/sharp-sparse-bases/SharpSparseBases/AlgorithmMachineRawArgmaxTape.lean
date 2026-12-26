module
public import SharpSparseBases.AlgorithmMachineRawArgmaxWeighted

/-! Ordinary finite-alphabet one-tape execution of the complete raw
candidate scan. All phase constructors use fixed finite controls. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
set_option synthInstance.maxSize 1000

namespace AddPair
def phaseCode : Phase→Packet.Phase ⊕ AdditionTM2.Phase ⊕ Unit
  | .pack p=>.inl p | .add p=>.inr (.inl p) | .done=>.inr (.inr ())
theorem phaseCode_inj:Function.Injective phaseCode:=by intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end AddPair
namespace CrossSumCompare
def phaseCode : Phase→(Bool×AddPair.Phase) ⊕ Packet.Phase ⊕ Compare.Phase ⊕ Unit
  | .add s p=>.inl (s,p) | .pack p=>.inr (.inl p) | .cmp p=>.inr (.inr (.inl p)) | .done=>.inr (.inr (.inr ()))
theorem phaseCode_inj:Function.Injective phaseCode:=by intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end CrossSumCompare
namespace CrossSumPreserve
def phaseCode : Phase→(Operand×CopyWord.Phase) ⊕ CrossSumCompare.Phase ⊕ Unit
  | .copy o p=>.inl (o,p) | .ratio p=>.inr (.inl p) | .done=>.inr (.inr ())
theorem phaseCode_inj:Function.Injective phaseCode:=by intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end CrossSumPreserve
namespace CrossSumChoose
def phaseCode : Phase→CrossSumPreserve.Phase ⊕ (Bool×Bool) ⊕ Bool ⊕ Bool
  | .compare p=>.inl p | .drain a b=>.inr (.inl (a,b))
  | .done b=>.inr (.inr (.inl b)) | .choose=>.inr (.inr (.inr false))
  | .halted=>.inr (.inr (.inr true))
theorem phaseCode_inj:Function.Injective phaseCode:=by intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
end CrossSumChoose

namespace RawArgmax
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

def phaseCode : Phase→(Bool×Bool×ScoreToken.Phase) ⊕
    (Bool×Bool×Bool×CopyWord.Phase) ⊕ (Bool×Bool×RawScoreLoop.Phase) ⊕
    (Bool×CrossSumChoose.Phase) ⊕ (Fin 5×Bool×Bool) ⊕ Fin 4
  | .token s h p=>.inl (s,h,p)
  | .copy s h a p=>.inr (.inl (s,h,a,p))
  | .score s h p=>.inr (.inr (.inl (s,h,p)))
  | .compare s p=>.inr (.inr (.inr (.inl (s,p))))
  | .next s h=>.inr (.inr (.inr (.inr (.inl (0,s,h)))))
  | .scoreReset s h=>.inr (.inr (.inr (.inr (.inl (1,s,h)))))
  | .retire s b=>.inr (.inr (.inr (.inr (.inl (2,s,b)))))
  | .done s h=>.inr (.inr (.inr (.inr (.inl (3,s,h)))))
  | .compareReset s=>.inr (.inr (.inr (.inr (.inl (4,s,false)))))
  | .halted=>.inr (.inr (.inr (.inr (.inr 2))))
  | .error=>.inr (.inr (.inr (.inr (.inr 3))))
theorem phaseCode_inj:Function.Injective phaseCode:=by
  intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
instance : Inhabited Phase:=⟨.halted⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | token s h p=>rw [machine,relocate_calls];exact (ScoreToken.stack_calls p).trans (by decide)
  | copy s h a p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | score s h p=>rw [machine,relocate_calls];exact RawScoreLoop.stack_calls p
  | compare s p=>rw [machine,relocate_calls];exact (CrossSumChoose.stack_calls p).trans (by decide)
  | _=>decide +revert
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
def inputLength (w:ℕ) (ds:List ℕ) (cs:List Candidate):ℕ:=w+(MultiplierProduct.wire w ds).length+(wire cs).length
theorem input_bound (w:ℕ) (ds:List ℕ) (cs:List Candidate):
    Bounded (input w ds cs).stk (inputLength w ds cs) := by
  intro k
  cases k with
  | raw k=>cases k with
    | inl k=>
      change (if k=RawScoreLoop.denominatorBank then MultiplierProduct.wire w ds else []).length≤_
      split
      · simp [inputLength]; omega
      · simp
    | inr k=>cases k <;> rename_i b <;> cases b <;> simp [input,active,owners,RawScoreLoop.owners,inputLength]
  | cmp k=>cases k with
    | arg o=>cases o <;> simp [input,active,owners,scoreOwners,CrossSumPreserve.owners]
    | _=>simp [input,active,owners,scoreOwners,CrossSumPreserve.owners]
  | token b=>cases b <;> simp [input,active,owners]
  | zero=>simp [input,active,owners,inputLength,bits_length];omega
  | _=>simp [input,active,owners]
def clock (w:ℕ) (ds:List ℕ) (L:ℕ) (cs:List Candidate):ℕ:=
  let n:=price w ds L cs
  n*(1+4*(2*(inputLength w ds cs+n*4)+3))
theorem encoded_one_tape (w:ℕ) (ds:List ℕ) (L:ℕ) (cs:List Candidate)
    (hc:∀ c∈cs,c.valid w ds ∧ c.guard w ds ∧ c.token.length≤L):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤clock w ds L cs,
      TrCfg (output (scan ds false none cs).1 w ds (scan ds false none cs).2) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength w ds cs) (input w ds cs)) z := by
  obtain ⟨n,hn,ht⟩:=encoded w ds L cs hc
  obtain ⟨z,t,ht',hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound w ds cs)) _ 4 (input_bound w ds cs) stack_calls
  refine ⟨z,t,ht'.trans ?_,hr,hs⟩
  unfold clock
  exact Nat.mul_le_mul hn (by omega)
theorem weighted_argmax_one_tape {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N)))
    (token:ColumnToken b N→List Bool) (xs:List (ColumnToken b N)) (L:ℕ)
    (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b) (hne:AllNonempty ss)
    (hL:∀ x∈xs,(token x).length≤L):
    let ts:=signedTerms b g k I marks
    let A:=signedTermWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let ds:=SelectedMultiplier.denominators ts
    let c:=sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts token
    let cs:=xs.map c
    let best:=argmax (fun x=>evalScore ts (pre++[x]) ss) xs
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤clock V ds L cs,
      TrCfg (output (scan ds false none cs).1 V ds (best.map c)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength V ds cs) (input V ds cs)) z := by
  intro ts A U V ds c cs best
  have hc:∀ a∈cs,a.valid V ds ∧ a.guard V ds ∧ a.token.length≤L:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    exact ⟨(weighted_candidate_valid hN g k I marks pre ss token x hs hl).1,
      (weighted_candidate_valid hN g k I marks pre ss token x hs hl).2,hL x hx⟩
  obtain ⟨z,t,ht,hr,hs'⟩:=encoded_one_tape V ds L cs hc
  have he:(scan ds false none cs).2=best.map c:=sourceCandidate_argmax _ _ _ _ _ _ _ _ _ _ hne
  rw [he] at hr
  exact ⟨z,t,ht,hr,hs'⟩

end RawArgmax
end SharpSparseBases.Algorithm.Binary
