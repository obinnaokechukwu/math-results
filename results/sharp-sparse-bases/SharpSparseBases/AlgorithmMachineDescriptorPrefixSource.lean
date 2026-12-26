module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixBound
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorAllCandidates DescriptorCandidateCycle DescriptorCanonicalRanks DescriptorRanks DescriptorDataBound
open SharpSparseBases.Algorithm
theorem actual_step {R C N B:ℕ} (X U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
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
    let cs:=candidates g k I marks hR hP hK pre hlen N le_rfl
    let r:=PrefixRankAppend.wire (PrefixSelect.ranks pre)
    let cnt:=List.replicate ix false
    let ss:=(columnSupports B N).drop (pre.length+1)
    let score:=fun x=>evalScore (signedTerms B g k I marks) (pre++[x]) ss
    ∃ col:Fin N,argmax score (tokens pre hlen)=some (xAt pre hlen col)∧
      ∃ n≤N*(cycleP X U+1)+2+selectorP X+1,∃ z,
      let sO:=(PrefixSelect.output (RawArgmax.scan ds false none cs).1 V ds (PrefixSelect.ranks pre++[col.val])).stk
      Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
        (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) n
        (cfg (some (.generate .next)) (DescriptorAllCandidates.state (some .next) old r cnt N [false]).stk (ready V ds))
        (cfg none (transfer (DescriptorAllCandidates.state none z r cnt 0 (RawArgmax.wire cs)).stk sO) (parked sO)) ∧
      Bounded z U ∧ frame I marks y c g k pre hlen z:=by
  intro V ds common J ix cs r cnt ss score
  let nz:=decide (0<common)
  let jp:=decide (0≤J)
  let jnz:=decide (0<J.natAbs)
  let ps:=decide (0≤(-(J:ℚ)).num)
  let hs:=decide (0≤(common:ℚ).num)
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  obtain ⟨t,ht,z,h,hZ,hFrame⟩:=actual_all X U I marks y c i j a d g k pre hp hlen hy hc hi hj ha hd
    hR hP hK hRX hCX hNX hX hOutput old hU hf
  let ini:=(DescriptorAllCandidates.state (some .next) old r cnt N [false]).stk
  let mid:=(DescriptorAllCandidates.state none z r cnt 0 (RawArgmax.wire cs)).stk
  have h1:=gen_run nz jp jnz ps hs ini mid V t ds h
  obtain ⟨col,hcol,n,hn,h2⟩:=actual_prefix_select X I marks g k pre hlen hN hR hP hK hNX hX
  have h2':=select_run nz jp jnz ps hs V ds cs (PrefixSelect.ranks pre) mid col.val n rfl rfl h2
  refine ⟨col,hcol,t+(n+1),?_,z,ticks_join h1 h2',hZ,hFrame⟩
  have hb:=selector_bound X g k I marks pre hlen hN hR hP hK hNX hX col
  have hn':n≤selectorP X:=hn.trans hb
  omega
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep
