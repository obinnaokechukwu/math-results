module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixInputFanout
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixPreparedRun
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorPrefixInput DescriptorAllCandidates DescriptorCandidateCycle DescriptorCanonicalRanks DescriptorDataBound
open SharpSparseBases.Algorithm
abbrev Bank:=FanBank
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | fan (p:FanPhase) | prefix (p:DescriptorPrefixRepeat.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def fanLayout:Layout (@FiniteFanout.Alphabet PBank (Fintype.card Source)) Alphabet:=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def prefixLayout:Layout DescriptorPrefixRepeat.Alphabet Alphabet:=
  ⟨⟨FiniteFanout.Bank.child,fun _ _ h=>FiniteFanout.Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def startPrefix:DescriptorPrefixRepeat.Phase:=.step (.generate .next)
noncomputable def machine (nz jp jnz ps hs:Bool):Phase→Stmt
 | .fan p=>relocate fanLayout Phase.fan (fun _=>.prefix startPrefix) (fanMachine p)
 | .prefix p=>relocate prefixLayout Phase.prefix (fun _=>.done) (DescriptorPrefixRepeat.machine nz jp jnz ps hs p)
 | .done=>.halt
noncomputable def input (w:Source→List Bool):Cfg:=
  ⟨some (.fan fanStart),none,FiniteFanout.owners (fun _=>[]) (inputs w)⟩
noncomputable def ready (w:Source→List Bool):Cfg:=
  ⟨some (.prefix startPrefix),none,FiniteFanout.owners (w ∘ readyRoute) (inputs w)⟩
noncomputable def output (w:Source→List Bool) (s:PBank→List Bool):Cfg:=
  ⟨none,none,FiniteFanout.owners s (inputs w)⟩
def prefixOwner:PBank:=.inl (.core .prefix)
theorem fan_run (nz jp jnz ps hs:Bool) (w:Source→List Bool):
    Ticks (TM2.step (machine nz jp jnz ps hs)) (fanPrice w) (input w) (ready w):=by
  have hr:Related fanLayout Phase.fan (fun _=>.prefix startPrefix)
      (FiniteFanout.cfg (some fanStart) none (fun _=>[]) (inputs w)) (input w):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    change ((input w).stk b).map id=(input w).stk b
    exact List.map_id _
  obtain ⟨s,h,hp,_⟩:=halt_to_next fanLayout Phase.fan (fun _=>.prefix startPrefix)
    fanMachine (machine nz jp jnz ps hs) (fun _=>rfl) (fan_exact w) hr
  have he:s=(ready w).stk:=by
    funext b;have e:=congrFun hp b
    change (s b).map id=_ at e
    simpa [ready,FiniteFanout.cfg] using e
  rw [he] at h;exact h
theorem prefix_run (nz jp jnz ps hs:Bool) (w:Source→List Bool) (n:ℕ) (s:PBank→List Bool)
    (h:Ticks (TM2.step (DescriptorPrefixRepeat.machine nz jp jnz ps hs)) n
      (DescriptorPrefixRepeat.cfg (some startPrefix) (w ∘ readyRoute)) (DescriptorPrefixRepeat.cfg none s)):
    Ticks (TM2.step (machine nz jp jnz ps hs)) (n+1) (ready w) (output w s):=by
  have hr:Related prefixLayout Phase.prefix (fun _=>.done)
      (DescriptorPrefixRepeat.cfg (some startPrefix) (w ∘ readyRoute)) (ready w):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    change (w (readyRoute b)).map id=w (readyRoute b);simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next prefixLayout Phase.prefix (fun _=>.done)
    (DescriptorPrefixRepeat.machine nz jp jnz ps hs) (machine nz jp jnz ps hs) (fun _=>rfl) h hr
  have he:u=(output w s).stk:=by
    funext b;cases b with
    | child b=>have e:=congrFun hp b;change (u (.child b)).map id=s b at e;simpa [output,FiniteFanout.owners] using e
    | work=>apply hf;intro q;change FiniteFanout.Bank.work≠FiniteFanout.Bank.child q;simp
    | source i=>apply hf;intro q;change FiniteFanout.Bank.source i≠FiniteFanout.Bank.child q;simp
  rw [he] at hu
  have hlast:TM2.step (machine nz jp jnz ps hs) ⟨some .done,none,(output w s).stk⟩=some (output w s):=rfl
  exact ticks_join hu (ConditionalTM2.ticks_one hlast)
theorem encoded_source {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let common:=DescriptorActualTerms.common B g k I marks
    let w:=source I marks y c g k hR hP hK
    let U:=outputP X
    ∃ word:List (ColumnToken B N),word.length=B ∧
      chooseScore (signedTerms B g k I marks) [] (columnSupports B N)=some word ∧
      ∃ n≤fanPrice w+B*DescriptorPrefixRepeat.roundP X U+1,∃ s:PBank→List Bool,
      Ticks (TM2.step (machine (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))
        (decide (0≤(-(J:ℚ)).num)) (decide (0≤(common:ℚ).num)))) n
        (input w) (output w s) ∧ s prefixOwner=PrefixRankAppend.wire (PrefixSelect.ranks word):=by
  intro J common w U
  have hB:0<B:=Nat.zero_lt_of_lt i.isLt
  let old:=DescriptorPrefixInput.old I marks y c g k hR hP hK
  have hU:Bounded old U:=fun b=>(old_bound X I marks y c a g k hR hP hK hB hRX hCX hNX hX b).trans (by unfold U outputP;omega)
  obtain ⟨word,hLen,hword,n,hn,z,hz,_⟩:=DescriptorPrefixRepeat.encoded_repeat X U I marks y c i j a d g k
    [] (by simp) hB hy hc hi hj ha hd hR hP hK hRX hCX hNX hX le_rfl old hU
    (frame_exact I marks y c g k hR hP hK hB)
  let V:=PrefixSelect.integerCandidateWidth R C N B g k
  let ds:=List.replicate (RawArgmax.termCount R C N B) 1
  let cnt:=List.replicate ((hits R hR).length+(penalties R B N hP).length+(pairs R C hK).length-1) false
  let s:=DescriptorPrefixRepeat.committed z (PrefixRankAppend.wire (PrefixSelect.ranks word)) cnt V ds
  let nz:=decide (0<common)
  let jp:=decide (0≤J)
  let jnz:=decide (0<J.natAbs)
  let ps:=decide (0≤(-(J:ℚ)).num)
  let hs:=decide (0≤(common:ℚ).num)
  have he:w ∘ readyRoute=DescriptorPrefixRepeat.entry old (PrefixRankAppend.wire []) cnt V N ds:=
    funext (readyRoute_exact I marks y c g k hR hP hK)
  have h':Ticks (TM2.step (DescriptorPrefixRepeat.machine nz jp jnz ps hs)) n
      (DescriptorPrefixRepeat.cfg (some startPrefix) (w ∘ readyRoute)) (DescriptorPrefixRepeat.cfg none s):=by
    rw [he];exact hz
  change n≤B*DescriptorPrefixRepeat.roundP X U at hn
  refine ⟨word,hLen,?_,fanPrice w+(n+1),by omega,s,ticks_join (fan_run nz jp jnz ps hs w) (prefix_run nz jp jnz ps hs w n s h'),rfl⟩
  simpa using hword
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixPreparedRun
