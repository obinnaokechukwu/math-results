module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixRepeat
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixRepeat
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorPrefixStep DescriptorAllCandidates DescriptorCandidateCycle DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound
open SharpSparseBases.Algorithm
def roundP (X U:ℕ):ℕ:=X*(cycleP X U+1)+2+selectorP X+1+(2*X+5)+2
theorem supports_head {B N:ℕ} (pre:List (ColumnToken B N)) (hlen:pre.length<B):
    (columnSupports B N).drop pre.length=tokens pre hlen::(columnSupports B N).drop (pre.length+1):=by
  have h:pre.length<(columnSupports B N).length:=by simpa [columnSupports] using hlen
  rw [List.drop_eq_getElem_cons (i:=pre.length) h]
  congr 1
  simp only [columnSupports, List.getElem_ofFn, tokens]
  rfl
theorem chosen_recurrence {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (g k:ℕ) (pre:List (ColumnToken B N)) (hlen:pre.length<B) (col:Fin N)
    (h:argmax (fun x=>evalScore (signedTerms B g k I marks) (pre++[x]) ((columnSupports B N).drop (pre.length+1))) (tokens pre hlen)=some (xAt pre hlen col)):
    chooseScore (signedTerms B g k I marks) pre ((columnSupports B N).drop pre.length)=
      chooseScore (signedTerms B g k I marks) (pre++[xAt pre hlen col]) ((columnSupports B N).drop (pre++[xAt pre hlen col]).length):=by
  rw [supports_head pre hlen]
  unfold chooseScore
  rw [select,h]
  simp
theorem encoded_repeat {R C N B:ℕ} (X U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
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
      ∃ t≤(B-pre.length)*roundP X U,∃ z,
        Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
        (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) t
          (cfg (some (.step (.generate .next))) (entry old r cnt V N ds))
          (cfg none (committed z (PrefixRankAppend.wire (PrefixSelect.ranks word)) cnt V ds)) ∧ Bounded z U:=by
  intro V ds common J ix cnt r
  let nz:=decide (0<common)
  let jp:=decide (0≤J)
  let jnz:=decide (0<J.natAbs)
  let ps:=decide (0≤(-(J:ℚ)).num)
  let hs:=decide (0≤(common:ℚ).num)
  obtain ⟨col,hcol,t,ht,z,hstep,hZ,hframe⟩:=actual_step X U I marks y c i j a d g k pre hp hlen hy hc hi hj ha hd hR hP hK hRX hCX hNX hX hOutput old hU hf
  let newPre:=pre++[xAt pre hlen col]
  let newR:=PrefixRankAppend.wire (PrefixSelect.ranks newPre)
  let cs:=candidates g k I marks hR hP hK pre hlen N le_rfl
  let free:=(RawArgmax.scan ds false none cs).1
  let sO:=(PrefixSelect.output free V ds (PrefixSelect.ranks pre++[col.val])).stk
  have hr:newR=PrefixRankAppend.wire (PrefixSelect.ranks pre++[col.val]):=by simp [newR,newPre,PrefixSelect.ranks,xAt]
  have he:transfer (DescriptorAllCandidates.state none z r cnt 0 (RawArgmax.wire cs)).stk sO=
      (DescriptorAllCandidates.state none z newR cnt 0 []).stk:=transfer_state free V ds z r newR cnt (RawArgmax.wire cs) _ hr
  have he':parked sO=ready V ds:=parked_ready free V ds _
  change Ticks (TM2.step (DescriptorPrefixStep.machine nz jp jnz ps hs)) t
    (DescriptorPrefixStep.cfg (some (.generate .next)) (DescriptorAllCandidates.state (some .next) old r cnt N [false]).stk (ready V ds))
    (DescriptorPrefixStep.cfg none (transfer (DescriptorAllCandidates.state none z r cnt 0 (RawArgmax.wire cs)).stk sO) (parked sO)) at hstep
  rw [he,he'] at hstep
  have h1:=step_run nz jp jnz ps hs (entry old r cnt V N ds) (committed z newR cnt V ds) t hstep
  have hRemaining:=frame_remaining I marks y c g k pre hlen col z hframe
  have hD:z (.dim 2)=List.replicate N false:=hframe col (.dim 2) rfl
  have hnewLen:newPre.length=pre.length+1:=by simp [newPre]
  by_cases hnext:newPre.length<B
  · have hL:0<B-(pre.length+1):=by omega
    let l:=B-(pre.length+2)
    have hRemain:z remainingBank=List.replicate (l+1) false:=by rw [hRemaining,show B-(pre.length+1)=l+1 by dsimp [l];omega]
    have h2:=restart_state nz jp jnz ps hs z newR cnt V N l ds hRemain hD
    let z':=Function.update z remainingBank (List.replicate l false)
    have hF:frame I marks y c g k newPre hnext z':=by
      have h:=next_frame I marks y c g k pre hlen col hnext z hframe
      have hl:B-(newPre.length+1)=l:=by rw [hnewLen]
      rwa [hl] at h
    have hBX:B≤X:=by unfold RawArgmax.integerScalar at hX;omega
    have hXU:X≤U:=(X_le_context X).trans (by unfold outputP at hOutput;omega)
    have hU':Bounded z' U:=next_bound B (pre.length+2) U (hBX.trans hXU) z hZ
    obtain ⟨word,hwLen,hw,u,hu,w,h3,hwU⟩:=encoded_repeat X U I marks y c i j a d g k newPre (full_order pre hlen col hp) hnext
      hy hc hi hj ha hd hR hP hK hRX hCX hNX hX hOutput z' hU' hF
    refine ⟨word,hwLen,(chosen_recurrence I marks g k pre hlen col hcol).trans hw,t+(1+1+(2*N+3))+u,?_,w,ticks_join (ticks_join h1 h2) h3,hwU⟩
    · change t≤N*(cycleP X U+1)+2+selectorP X+1 at ht
      have hstep:t+(1+1+(2*N+3))≤roundP X U:=by
        have hmul:=Nat.mul_le_mul_right (cycleP X U+1) hNX
        unfold roundP;omega
      have hm:B-pre.length=(B-newPre.length)+1:=by omega
      rw [hm,Nat.add_mul,Nat.one_mul]
      omega
  · have hfull:newPre.length=B:=by omega
    have hRemain:(committed z newR cnt V ds) remain=[]:=by
      change z remainingBank=[]
      rw [hRemaining,show B-(pre.length+1)=0 by omega];rfl
    have h2:=stop nz jp jnz ps hs (committed z newR cnt V ds) hRemain
    refine ⟨newPre,hfull,?_,t+2,?_,z,ticks_join h1 h2,hZ⟩
    · rw [chosen_recurrence I marks g k pre hlen col hcol]
      have he:(columnSupports B N).drop newPre.length=[]:=by apply List.drop_eq_nil_of_le;simp [columnSupports,hfull]
      change chooseScore (signedTerms B g k I marks) newPre ((columnSupports B N).drop newPre.length)=_
      rw [he];rfl
    · change t≤N*(cycleP X U+1)+2+selectorP X+1 at ht
      have hm:=Nat.mul_le_mul_right (cycleP X U+1) hNX
      have he:B-pre.length=1:=by omega
      rw [he,Nat.one_mul];unfold roundP;omega
termination_by B-pre.length
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixRepeat
