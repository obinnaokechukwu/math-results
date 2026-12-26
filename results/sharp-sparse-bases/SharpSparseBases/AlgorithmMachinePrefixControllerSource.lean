module
public import SharpSparseBases.AlgorithmMachinePrefixController

/-! Source-facing prefix controller handoff. Exact source weighted
candidate selection, actual paid outer remaining-counter copy, actual
source producer execution, and actual prefix commit. The producer
execution is a hypothesis until the raw descriptor producer is linked;
this module is a composition theorem, not an unconditional original
input algorithm claim. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixController
open Turing StackLinker
open ConditionalTM2 (Ticks)
set_option synthInstance.maxSize 1000
variable {B P:Type} [DecidableEq B]
  (lay:ProducerLayout B) (dest:Bank B)
  (hd:dest≠.remaining ∧ dest≠.copySaved ∧ dest≠.copyReverse)
  (producer:P→TM2.Stmt (fun _:B=>Bool) P Register) (start:P)
def sourceCandidates {b N C R:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (pre:List (ColumnToken b N))
    (ss:List (List (ColumnToken b N))) (xs:List (ColumnToken b N)) : List RawArgmax.Candidate :=
  let ts:=signedTerms b g k I marks
  let A:=signedTermWidth R C N b g k
  let U:=b*(N+4)+1
  let V:=clearedWidth ts.length A U+1
  xs.map (RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken)
theorem weighted_round {b N C R:ℕ} (hN:0<N) (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (pre:List (ColumnToken b N))
    (ss:List (List (ColumnToken b N))) (xs:List (ColumnToken b N)) (s:Bank B→List Bool) (r:Register)
    (hs:∀ u∈ss,u.length≤N) (hl:pre.length+1+ss.length≤b) (hne:AllNonempty ss) (hx:xs≠[])
    (hRem:s .remaining=false::List.replicate ss.length false) (hSaved:s .copySaved=[])
    (hRev:s .copyReverse=[]) (hDest:s dest=[]) (hKeep:∀ q,(lay.slot q)≠.remaining)
    (a z:TM2.Cfg (fun _:B=>Bool) P Register) (p:ℕ)
    (ha:Related lay Phase.producer (fun _=>.reset) a
      (active (.producer start) none (afterCopy dest s (List.replicate ss.length false))))
    (hp:Ticks (TM2.step producer) p a z) (hz:z.l=none):
    let ts:=signedTerms b g k I marks
    let A:=signedTermWidth R C N b g k
    let U:=b*(N+4)+1
    let V:=clearedWidth ts.length A U+1
    let ds:=SelectedMultiplier.denominators ts
    let _c:=RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken
    let cs:=sourceCandidates g k I marks pre ss xs
    (∀ v,project lay v=z.stk→
      (∀ i,(∀ q,i≠lay.slot q)→v i=afterCopy dest s (List.replicate ss.length false) i)→
      project (selectLayout B) v=(PrefixSelect.input V ds cs (PrefixSelect.ranks pre)).stk)→
    ∃ x,argmax (fun x=>evalScore ts (pre++[x]) ss) xs=some x ∧
      ∃ n≤3*ss.length+6+p+PrefixSelect.price V ds N cs (PrefixSelect.ranks pre) x.2.val,∃ u,
        Ticks (TM2.step (machine lay dest hd producer start)) n (active .next r s) (active .next none u) ∧
        project (selectLayout B) u=(PrefixSelect.output (RawArgmax.scan ds false none cs).1
          V ds (PrefixSelect.ranks (pre++[x]))).stk ∧
        u .remaining=List.replicate ss.length false := by
  intro ts A U V ds c cs hLink
  have hc:∀ a∈cs,a.valid V ds ∧ a.guard V ds ∧ a.token.length≤N:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    have h:=RawArgmax.weighted_candidate_valid hN g k I marks pre ss PrefixSelect.rankToken x hs hl
    exact ⟨h.1,h.2,by change (List.replicate x.2.val false).length≤N;simp⟩
  obtain ⟨x,hx⟩:=argmax_some (fun x=>evalScore ts (pre++[x]) ss) hx
  have hb:(RawArgmax.scan ds false none cs).2=some (c x):=by
    have h:=RawArgmax.sourceCandidate_argmax (k+2) (N+4) 0 (9*(N+1)) V pre ss ts PrefixSelect.rankToken xs hne
    change (RawArgmax.scan ds false none cs).2=(argmax (fun x=>evalScore ts (pre++[x]) ss) xs).map c at h
    rw [hx] at h
    exact h
  obtain ⟨n,hn,u,ht,hout,hr⟩:=round lay dest hd producer start s (List.replicate ss.length false)
    r hRem hSaved hRev hDest hKeep a z p ha hp hz V ds N cs (PrefixSelect.ranks pre) (c x) x.2.val hLink hc hb rfl
  have hlen:(List.replicate ss.length false).length=ss.length:=by simp
  rw [hlen] at hn
  refine ⟨x,hx,n,hn,u,ht,?_,hr⟩
  simpa [PrefixSelect.ranks] using hout
end SharpSparseBases.Algorithm.Binary.PrefixController
