module
public import SharpSparseBases.AlgorithmMachinePrefixSelect

/-! Actual source weighted first-max prefix update, with exact unary
rank token and forward prefix encoding. This is one complete source
step once its literal compact candidate job stream has been emitted. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixSelect
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
set_option synthInstance.maxSize 1000
def rankToken {b N:ℕ} (x:ColumnToken b N):List Bool:=List.replicate x.2.val false
def ranks {b N:ℕ} (xs:List (ColumnToken b N)):List ℕ:=xs.map fun x=>x.2.val
def phaseCode : Phase→RawArgmax.Phase ⊕ PrefixCommit.Phase ⊕ Bool
  | .argmax p=>.inl p | .commit p=>.inr (.inl p) | .done=>.inr (.inr true) | .error=>.inr (.inr false)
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
def inputLength (w:ℕ) (ds:List ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ):ℕ:=
  RawArgmax.inputLength w ds cs+(PrefixRankAppend.wire pre).length
theorem input_bound (w:ℕ) (ds:List ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ):
    Bounded (input w ds cs pre).stk (inputLength w ds cs pre):=by
  intro k
  cases k with
  | argmax k=>exact (RawArgmax.input_bound w ds cs k).trans (by unfold inputLength;omega)
  | pre=>change (PrefixRankAppend.wire pre).length≤_;unfold inputLength;omega
  | temp=>exact Nat.zero_le _
def clock (w:ℕ) (ds:List ℕ) (L:ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ) (j:ℕ):ℕ:=
  let n:=price w ds L cs pre j
  n*(1+4*(2*(inputLength w ds cs pre+n*4)+3))
theorem encoded_one_tape (w:ℕ) (ds:List ℕ) (L:ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ)
    (c:RawArgmax.Candidate) (j:ℕ)
    (hc:∀ a∈cs,a.valid w ds ∧ a.guard w ds ∧ a.token.length≤L)
    (hb:(RawArgmax.scan ds false none cs).2=some c) (ht:c.token=List.replicate j false):
    let free:=(RawArgmax.scan ds false none cs).1
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤clock w ds L cs pre j,
      TrCfg (output free w ds (pre++[j])) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength w ds cs pre) (input w ds cs pre)) z := by
  intro free
  obtain ⟨n,hn,hrun⟩:=encoded w ds L cs pre c j hc hb ht
  obtain ⟨z,t,ht',hr,hs⟩:=translate_run machine hrun
    (packedTape_related _ _ (input_bound w ds cs pre)) _ 4 (input_bound w ds cs pre) stack_calls
  refine ⟨z,t,ht'.trans ?_,hr,hs⟩
  unfold clock
  exact Nat.mul_le_mul hn (by omega)

theorem weighted_step_one_tape {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (xs:List (ColumnToken b N))
    (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b)
    (hne:AllNonempty ss) (hx:xs≠[]):
    let ts:=signedTerms b g k I marks
    let A:=signedTermWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let ds:=SelectedMultiplier.denominators ts
    let c:=RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts rankToken
    let cs:=xs.map c
    ∃ x,argmax (fun x=>evalScore ts (pre++[x]) ss) xs=some x ∧
      ∃ z:TapeCfg Alphabet Phase Register,∃ t≤clock V ds N cs (ranks pre) x.2.val,
        TrCfg (output (RawArgmax.scan ds false none cs).1 V ds (ranks (pre++[x]))) z ∧
        Ticks (TM1.step (tr machine)) t (packedTape (inputLength V ds cs (ranks pre)) (input V ds cs (ranks pre))) z := by
  intro ts A U V ds c cs
  have hc:∀ a∈cs,a.valid V ds ∧ a.guard V ds ∧ a.token.length≤N:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    have h:=RawArgmax.weighted_candidate_valid hN g k I marks pre ss rankToken x hs hl
    exact ⟨h.1,h.2,by change (List.replicate x.2.val false).length≤N; simp⟩
  obtain ⟨x,hx⟩:=argmax_some (fun x=>evalScore ts (pre++[x]) ss) hx
  have hb:(RawArgmax.scan ds false none cs).2=some (c x):=by
    have h:=RawArgmax.sourceCandidate_argmax (k+2) (N+4) 0 (9*(N+1)) V pre ss ts rankToken xs hne
    change (RawArgmax.scan ds false none cs).2=(argmax (fun x=>evalScore ts (pre++[x]) ss) xs).map c at h
    rw [hx] at h
    exact h
  obtain ⟨z,t,ht,hR,hS⟩:=encoded_one_tape V ds N cs (ranks pre) (c x) x.2.val hc hb rfl
  refine ⟨x,hx,z,t,ht,?_,hS⟩
  simpa [ranks] using hR

end SharpSparseBases.Algorithm.Binary.PrefixSelect
