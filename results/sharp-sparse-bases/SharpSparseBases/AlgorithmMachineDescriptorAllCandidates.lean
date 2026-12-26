module
public import SharpSparseBases.AlgorithmMachineDescriptorCandidateCycleClock
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorAllCandidates
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorCandidateCycle
open DescriptorCanonicalRanks DescriptorRanks
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
abbrev Bank:=DescriptorCandidateCycle.Bank
abbrev Alphabet:=DescriptorCandidateCycle.Alphabet
abbrev Register:=Option Bool
inductive Phase | next | cycle (p:DescriptorCandidateCycle.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def layout:Layout Alphabet Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (nz jp jnz ps hs:Bool):Phase→Stmt
 | .next=>.pop .rank (fun _ x=>x) (.branch Option.isSome
      (.load (fun _=>none) (.goto fun _=>.cycle start)) (.goto fun _=>.done))
 | .cycle p=>relocate layout Phase.cycle (fun _=>.next) (DescriptorCandidateCycle.machine nz jp jnz ps hs p)
 | .done=>.halt
def state (p:Option Phase) (g:GBank→List Bool) (pre idx:List Bool) (n:ℕ) (out:List Bool):Cfg:=
  ⟨p,none,DescriptorCandidateCycle.owners g pre idx (List.replicate n false) [] [] [] out⟩
theorem pop_succ (nz jp jnz ps hs:Bool) (g:GBank→List Bool) (pre idx:List Bool) (n:ℕ) (out:List Bool):
    TM2.step (machine nz jp jnz ps hs) (state (some .next) g pre idx (n+1) out)=some (state (some (.cycle start)) g pre idx n out):=by
  simp [machine,TM2.step,TM2.stepAux,state,DescriptorCandidateCycle.owners,List.replicate_succ]
  funext j;cases j <;> rfl
theorem pop_zero (nz jp jnz ps hs:Bool) (g:GBank→List Bool) (pre idx out:List Bool):
    TM2.step (machine nz jp jnz ps hs) (state (some .next) g pre idx 0 out)=some (state (some .done) g pre idx 0 out):=by
  simp [machine,TM2.step,TM2.stepAux,state,DescriptorCandidateCycle.owners]
theorem cycle_run (nz jp jnz ps hs:Bool) (g z:GBank→List Bool) (pre idx:List Bool) (i n:ℕ) (out out':List Bool)
    (h:Ticks (TM2.step (DescriptorCandidateCycle.machine nz jp jnz ps hs)) n
      (cfg (some start) g pre idx (List.replicate i false) [] [] [] out)
      (cfg none z pre idx (List.replicate i false) [] [] [] out')):
    Ticks (TM2.step (machine nz jp jnz ps hs)) n (state (some (.cycle start)) g pre idx i out)
      (state (some .next) z pre idx i out'):=by
  have hr:Related layout Phase.cycle (fun _=>.next) (cfg (some start) g pre idx (List.replicate i false) [] [] [] out)
      (state (some (.cycle start)) g pre idx i out):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (_:List Bool).map id=_;rw [List.map_id];rfl
  obtain ⟨s,hs,hp,_⟩:=halt_to_next layout Phase.cycle (fun _=>.next) (DescriptorCandidateCycle.machine nz jp jnz ps hs)
    (machine nz jp jnz ps hs) (fun _=>rfl) h hr
  have he:s=DescriptorCandidateCycle.owners z pre idx (List.replicate i false) [] [] [] out':=by
    funext j;have h:=congrFun hp j;change (s j).map id=_ at h;rw [List.map_id] at h;exact h
  rw [he] at hs;exact hs
def xAt {B N:ℕ} (pre:List (ColumnToken B N)) (hlen:pre.length<B) (i:Fin N):ColumnToken B N:=⟨⟨pre.length,hlen⟩,i⟩
theorem full_order {B N:ℕ} (pre:List (ColumnToken B N)) (hlen:pre.length<B) (i:Fin N)
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j):
    ∀ j (hj:j<(pre++[xAt pre hlen i]).length),(pre++[xAt pre hlen i])[j].1.val=j:=by
  intro j hj
  by_cases h:j<pre.length
  · rw [List.getElem_append_left h];exact hp j h
  · rw [List.getElem_append_right (by omega)]
    have he:j-pre.length=0:=by simp at hj;omega
    simp [he,xAt];omega
def candidates {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (pre:List (ColumnToken B N)) (hlen:pre.length<B) (n:ℕ) (hn:n≤N):List RawArgmax.Candidate:=
  List.ofFn fun i:Fin n=>candidate g k I marks hR hP hK pre (xAt pre hlen ⟨i.val,i.isLt.trans_le hn⟩)
theorem candidates_succ {R C N B:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (pre:List (ColumnToken B N)) (hlen:pre.length<B) (n:ℕ) (hn:n+1≤N):
    candidates g k I marks hR hP hK pre hlen (n+1) hn=
      candidates g k I marks hR hP hK pre hlen n (by omega)++[candidate g k I marks hR hP hK pre (xAt pre hlen ⟨n,by omega⟩)]:=by
  unfold candidates
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

def frame {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ) (pre:List (ColumnToken B N)) (hlen:pre.length<B) (s:GBank→List Bool):Prop:=
  ∀ i:Fin N,∀ b,DescriptorCandidateRearm.keep b=true→ s b=
    DescriptorFamilies.state I marks y c k (DescriptorActualTerms.common B g k I marks) (WeightedIntegerScore.Jnum B g k I marks)
      (pre++[xAt pre hlen i]) (PrefixSelect.integerCandidateWidth R C N B g k) 0 [false]
      (DescriptorRankConsumer.initialRank (K:=1) (DescriptorRadixInit.dim R C N B)).stk
      (DescriptorRankConsumer.initialRank (K:=3) (DescriptorRadixInit.dim R C N B)).stk
      (DescriptorRankConsumer.initialRank (K:=5) (DescriptorRadixInit.dim R C N B)).stk b
theorem actual_loop {R C N B:ℕ} (X U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length<B)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (hOutput:outputP X≤U)
    (n:ℕ) (hn:n≤N) (old:GBank→List Bool) (out:List Bool)
    (hU:Bounded old U) (hf:frame I marks y c g k pre hlen old):
    let common:=DescriptorActualTerms.common B g k I marks
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let ix:=(hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length-1
    let r:=PrefixRankAppend.wire (PrefixSelect.ranks pre)
    let cnt:=List.replicate ix false
    ∃ t≤n*(cycleP X U+1)+2,∃ z,
      Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
        (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) t
        (state (some .next) old r cnt n out)
        (state none z r cnt 0 ((candidates g k I marks hR hP hK pre hlen n hn).flatMap RawArgmax.Candidate.wire++out)) ∧
      Bounded z U ∧ frame I marks y c g k pre hlen z:=by
  intro common J ix r cnt
  let nz:=decide (0<common)
  let jp:=decide (0≤J)
  let jnz:=decide (0<J.natAbs)
  let ps:=decide (0≤(-(J:ℚ)).num)
  let hs:=decide (0≤(common:ℚ).num)
  induction n generalizing old out with
  | zero=>
    refine ⟨2,by simp,old,?_,hU,hf⟩
    have h0:=ticks_one (pop_zero nz jp jnz ps hs old r cnt out)
    have h1:TM2.step (machine nz jp jnz ps hs) (state (some .done) old r cnt 0 out)=some (state none old r cnt 0 out):=rfl
    simpa only [candidates,List.ofFn_zero,List.flatMap_nil,List.nil_append] using ticks_join h0 (ticks_one h1)
  | succ n ih=>
    let col:Fin N:=⟨n,by omega⟩
    let x:=xAt pre hlen col
    let cnd:=candidate g k I marks hR hP hK pre x
    let jobs:=cnd.jobs.flatMap RawScoreLoop.Job.wire++[false]
    let D:=DescriptorRadixInit.dim R C N B
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let z:=DescriptorFamilies.state I marks y c k common J (pre++[x]) V 0 jobs (DescriptorFamilies.rankDone hitRoute D) (DescriptorFamilies.rankDone pairRoute D) (DescriptorFamilies.rankDone penaltyRoute D)
    have h0:=ticks_one (pop_succ nz jp jnz ps hs old r cnt n out)
    obtain ⟨t,ht,hstep⟩:=bounded_cycle_from_frame X U I marks y c i j a d g k pre x (full_order pre hlen col hp) hlen hy hc hi hj ha hd
        hR hP hK hRX hCX hNX hX old out hU (hf col)
    have h1:=cycle_run nz jp jnz ps hs old z r cnt n t out (cnd.wire++out) hstep
    have hZ:Bounded z U:=fun b=>(stack_bound X I marks y c i j a d g k pre x (full_order pre hlen col hp) hlen hy hc hi hj ha hd
      hR hP hK hRX hCX hNX hX b).trans hOutput
    have hFrame:frame I marks y c g k pre hlen z:=by
      intro col' b hb
      exact DescriptorCandidateRearm.frame_congr I marks y c k common J (pre++[x]) (pre++[xAt pre hlen col']) V 0 0 jobs
        (by simp) _ _ _ _ _ _ b hb
    obtain ⟨u,hu,w,h2,hw,hfr⟩:=ih (by omega) z (cnd.wire++out) hZ hFrame
    refine ⟨1+t+u,?_,w,?_,hw,hfr⟩
    · simp only [Nat.add_mul,Nat.one_mul];omega
    · rw [candidates_succ g k I marks hR hP hK pre hlen n hn,List.flatMap_append]
      simpa only [cnd,x,col,List.flatMap_singleton,List.append_assoc] using ticks_join (ticks_join h0 h1) h2
theorem actual_all {R C N B:ℕ} (X U:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ) (pre:List (ColumnToken B N))
    (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (hlen:pre.length<B)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X)
    (hOutput:outputP X≤U) (old:GBank→List Bool) (hU:Bounded old U) (hf:frame I marks y c g k pre hlen old):
    let common:=DescriptorActualTerms.common B g k I marks
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let ix:=(hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length-1
    let r:=PrefixRankAppend.wire (PrefixSelect.ranks pre)
    let cnt:=List.replicate ix false
    ∃ t≤N*(cycleP X U+1)+2,∃ z,
      Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
        (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) t
        (state (some .next) old r cnt N [false])
        (state none z r cnt 0 (RawArgmax.wire (candidates g k I marks hR hP hK pre hlen N le_rfl))) ∧
      Bounded z U ∧ frame I marks y c g k pre hlen z:=
  actual_loop X U I marks y c i j a d g k pre hp hlen hy hc hi hj ha hd hR hP hK hRX hCX hNX hX hOutput N le_rfl old [false] hU hf
end SharpSparseBases.Algorithm.Binary.DescriptorAllCandidates
