module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixRepeatSource
import Mathlib.Tactic

/-! Finite ordinary compilation of the actual repeated weighted source
prefix selection. Each iteration uses the physical candidate generator,
argmax, prefix commit, and paid rank-counter rearm. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open ConditionalTM2 (Ticks)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000
namespace DescriptorCandidateRearm
deriving instance Fintype for Bank
deriving instance Fintype for Phase
theorem stack_calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | drain p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by decide)
  | copy b p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]
end DescriptorCandidateRearm
namespace DescriptorCandidateCycle
deriving instance Fintype for Bank
deriving instance Fintype for Phase
theorem stack_calls (nz jp jnz ps hs:Bool) (p:Phase):stackCalls (machine nz jp jnz ps hs p)≤6:=by
  cases p with
  | rearm p=>rw [machine,relocate_calls];exact DescriptorCandidateRearm.stack_calls p
  | copy b p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | append p=>rw [machine,relocate_calls];exact (PrefixRankAppend.stack_calls p).trans (by decide)
  | generate p=>rw [machine,relocate_calls];exact DescriptorFamilies.stack_calls _ _ _ _ _ p
  | packet p=>rw [machine,relocate_calls];exact (TwoCandidatePacket.stack_calls p).trans (by decide)
  | done=>simp [machine,stackCalls]
end DescriptorCandidateCycle
namespace DescriptorAllCandidates
deriving instance Fintype for Phase
theorem stack_calls (nz jp jnz ps hs:Bool) (p:Phase):stackCalls (machine nz jp jnz ps hs p)≤6:=by
  cases p with
  | cycle p=>rw [machine,relocate_calls];exact DescriptorCandidateCycle.stack_calls _ _ _ _ _ p
  | _=>simp [machine,stackCalls]
end DescriptorAllCandidates
namespace PrefixSelect
deriving instance Fintype for Phase
end PrefixSelect
namespace DescriptorPrefixStep
deriving instance Fintype for Phase
theorem stack_calls (nz jp jnz ps hs:Bool) (p:Phase):stackCalls (machine nz jp jnz ps hs p)≤6:=by
  cases p with
  | generate p=>rw [machine,relocate_calls];exact DescriptorAllCandidates.stack_calls _ _ _ _ _ p
  | select p=>rw [machine,relocate_calls];exact (PrefixSelect.stack_calls p).trans (by decide)
  | done=>simp [machine,stackCalls]
end DescriptorPrefixStep
namespace DescriptorPrefixRepeat
deriving instance Fintype for Phase
instance :Inhabited Phase:=⟨.done⟩
theorem stack_calls (nz jp jnz ps hs:Bool) (p:Phase):stackCalls (machine nz jp jnz ps hs p)≤6:=by
  cases p with
  | step p=>rw [machine,relocate_calls];exact DescriptorPrefixStep.stack_calls _ _ _ _ _ p
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (nz jp jnz ps hs:Bool):∃ S,TM1.Supports (tr (machine nz jp jnz ps hs)) S:=by
  have h:TM2.Supports (machine nz jp jnz ps hs) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+6*(2*(L+6*T)+3))
theorem ordinary_run (nz jp jnz ps hs:Bool) (a b:Cfg) (n L T:ℕ)
    (h:Ticks (TM2.step (machine nz jp jnz ps hs)) n a b) (hn:n≤T) (hB:Bounded a.stk L):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤tapeClock L T, TrCfg b z ∧ Ticks (TM1.step (tr (machine nz jp jnz ps hs))) t (packedTape L a) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hB) _ 6 hB (stack_calls nz jp jnz ps hs)
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold tapeClock
  rw [Nat.mul_comm n 6]
  gcongr

open DescriptorPrefixStep DescriptorAllCandidates DescriptorCandidateCycle DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound
open SharpSparseBases.Algorithm
def inputP (X U:ℕ):ℕ:=U+contextP X+X+X*(2*X+2)+3
private theorem field_length (xs:List Bool):(CoeffLoad.bitField xs).length=2*xs.length+1:=by
  induction xs <;> simp_all [CoeffLoad.bitField]; omega
theorem multiplier_length (w:ℕ) (ds:List ℕ):(MultiplierProduct.wire w ds).length=ds.length*(2*w+2)+1:=by
  unfold MultiplierProduct.wire
  induction ds with
  | nil=>simp
  | cons d ds ih=>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_reverse,field_length,bits_length,List.length_nil,Nat.zero_add]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at ih
    rw [Nat.add_mul]
    omega
theorem entry_bound (old:GBank→List Bool) (r cnt:List Bool) (V N:ℕ) (ds:List ℕ) (X U:ℕ)
    (hU:Bounded old U) (hr:r.length≤contextP X) (hc:cnt.length≤X) (hw:V≤X) (hn:N≤X) (hd:ds.length≤X):
    Bounded (entry old r cnt V N ds) (inputP X U):=by
  have ha:=RawArgmax.input_bound V ds []
  have hb:RawArgmax.inputLength V ds []≤ inputP X U:=by
    unfold RawArgmax.inputLength inputP
    rw [multiplier_length]
    have hm:=Nat.mul_le_mul hd (show 2*V+2≤2*X+2 by omega)
    have hs : (RawArgmax.wire []).length=1 := rfl
    rw [hs]
    omega
  intro j
  cases j with
  | inl j=>
    cases j with
    | core j=>cases j with
      | gen j=>exact (hU j).trans (by unfold inputP;omega)
      | «prefix»=>exact hr.trans (by unfold inputP;omega)
      | index=>exact hc.trans (by unfold inputP;omega)
      | work=>simp [entry,DescriptorPrefixStep.owners,DescriptorAllCandidates.state,DescriptorCandidateCycle.owners,DescriptorCandidateRearm.owners]
    | rank=>change (List.replicate N false).length≤_;simpa [inputP] using (show N≤ inputP X U by unfold inputP;omega)
    | _=>simp [entry,DescriptorPrefixStep.owners,DescriptorAllCandidates.state,DescriptorCandidateCycle.owners,inputP]
  | inr j=>
    change (DescriptorPrefixStep.ready V ds j).length≤_
    unfold DescriptorPrefixStep.ready DescriptorPrefixStep.parked
    split
    · simp
    · cases j with
      | argmax j=>exact (ha j).trans hb
      | pre=>simp [PrefixSelect.input,PrefixCommit.owners,PrefixRankAppend.wire,inputP]
      | temp=>simp [PrefixSelect.input,PrefixCommit.owners]
theorem encoded_repeat_one_tape {R C N B:ℕ} (X U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length<B)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (hOutput:outputP X≤U) (old:GBank→List Bool) (hU:Bounded old U) (hf:frame I marks y c g k pre hlen old):
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let ds:=List.replicate (RawArgmax.termCount R C N B) 1
    let common:=DescriptorActualTerms.common B g k I marks
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let ix:=(hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length-1
    let cnt:=List.replicate ix false
    let r:=PrefixRankAppend.wire (PrefixSelect.ranks pre)
    ∃ word,word.length=B ∧ chooseScore (signedTerms B g k I marks) pre ((columnSupports B N).drop pre.length)=some word ∧
      ∃ z, Bounded z U ∧ ∃ out : TapeCfg Alphabet Phase Register,
        ∃ t ≤ tapeClock (inputP X U) (X*roundP X U),
        TrCfg (cfg none (committed z (PrefixRankAppend.wire (PrefixSelect.ranks word)) cnt V ds)) out ∧
        Ticks (TM1.step (tr (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
        (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num))))) t
          (packedTape (inputP X U) (cfg (some (.step (.generate .next))) (entry old r cnt V N ds))) out:=by
  intro V ds common J ix cnt r
  obtain ⟨word,hw,hscore,t,ht,z,h,hz⟩:=encoded_repeat X U I marks y c i j a d g k pre hp hlen hy hc hi hj ha hd hR hP hK hRX hCX hNX hX hOutput old hU hf
  have hRbound: r.length≤contextP X:=prefix_bound X g k pre hlen hNX hX
  have hI:ix≤X:=candidate_index_bound X g k I marks hR hP hK pre (xAt pre hlen a) hlen (Nat.zero_lt_of_lt a.isLt) hX
  have hV:V≤X:=by unfold V RawArgmax.integerScalar at *;omega
  have hdS:ds.length≤X:=by simp [ds];unfold RawArgmax.integerScalar at hX;omega
  have hB:B≤X:=by unfold RawArgmax.integerScalar at hX;omega
  have hin:=entry_bound old r cnt V N ds X U hU hRbound (by simpa [cnt] using hI) hV hNX hdS
  have ht':t≤X*roundP X U:=ht.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨out,n,hn,htr,hstep⟩:=ordinary_run _ _ _ _ _ _ _ t (inputP X U) _ h ht' hin
  exact ⟨word,hw,hscore,z,hz,out,n,hn,htr,hstep⟩
end DescriptorPrefixRepeat
end
end SharpSparseBases.Algorithm.Binary
