module
public import SharpSparseBases.AlgorithmMachineSampleT0
public import SharpSparseBases.AlgorithmMachinePivotAllFanout
public import SharpSparseBases.AlgorithmMachineUnaryFalseMove
import Mathlib.Tactic
/-! Physical preparation of numerator and denominator odometer caps
from actual residual/length/multiplicity/A/level unary words. Each
repeated use is a charged copy; constant 32 is emitted by a fixed
finite chain. A copied size is converted to false and then decremented,
except the two v+1 factors whose already stored level has length v. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleT0Caps
open Turing StackLinker CountedStackCompiler ConditionalTM2 LocalOdometer
variable {d:ℕ}
inductive Source (d:ℕ) | r | b (i:Fin d) | g | A | v | thirtytwo deriving DecidableEq,Repr,Fintype
abbrev Key (d:ℕ):=Fin (d+1) ⊕ Fin 5
inductive Bank (d:ℕ) | src (k:Source d) | tmp (k:Key d) | child (k:SampleT0.Bank d) | work
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) | seed (i:Fin 33) | copy (p:FiniteFanout.Phase (Fintype.card (Key d)))
 | convert (i:Fin (Fintype.card (Key d))) (p:UnaryFalseMove.Phase) | trim (i:Fin (Fintype.card (Key d)))
 | run (p:SampleT0.Phase d) | done
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Reg
def route:Key d→Source d
 | .inl i=>Fin.cases .r (fun j=>.b j) i
 | .inr i=>![.g,.thirtytwo,.A,.v,.v] i
def trimNeeded:Key d→Bool
 | .inl _=>true | .inr i=>decide (i.val<3)
def high:Key d→Bank d
 | .inl i=>.child (.floor (.num (.hi i)))
 | .inr i=>.child (.floor (.den (.hi i)))
theorem high_inj :Function.Injective (high (d:=d)):=by
 intro a b e;cases a <;> cases b <;> simp_all [high]
noncomputable def copySlot:FiniteFanout.Bank (Key d) (Fintype.card (Source d))→Bank d
 | .child j=>.tmp j | .source i=>.src ((PivotAllFanout.sourceIndex _).symm i) | .work=>.work
noncomputable def copyBack:Bank d→FiniteFanout.Bank (Key d) (Fintype.card (Source d))
 | .tmp j=>.child j | .src j=>.source (PivotAllFanout.sourceIndex _ j) | _=>.work
theorem copy_inj:Function.Injective (copySlot (d:=d)):=by
 apply Function.LeftInverse.injective (g:=copyBack)
 intro k;cases k <;> simp [copySlot,copyBack]
noncomputable def copyLayout (d:ℕ):Layout (@FiniteFanout.Alphabet (Key d) (Fintype.card (Source d))) (Alphabet d):=
 ⟨⟨copySlot,copy_inj⟩,fun _=>Equiv.refl Bool⟩
def convSlot (j:Key d):UnaryFalseMove.Bank→Bank d
 | .source=>.tmp j | .out=>high j
def convLayout (j:Key d):Layout UnaryFalseMove.Alphabet (Alphabet d):=
 ⟨⟨convSlot j,by intro a b e;cases a <;> cases b <;> first | rfl | cases j <;> cases e⟩,fun _=>Equiv.refl Bool⟩
def childLayout (d:ℕ):Layout (SampleT0.Alphabet d) (Alphabet d):=
 ⟨⟨Bank.child,fun _ _ e=>Bank.child.inj e⟩,fun _=>Equiv.refl Bool⟩
noncomputable def atCount (d n:ℕ):Phase d:=
  if h:n<Fintype.card (Key d) then .convert ⟨n,h⟩ .next else .run (.num .push)
noncomputable def copyStart (d:ℕ):Phase d:=.copy (.run (LocalRouteCopy.firstPhase (Fintype.card (Key d))))
noncomputable def machine:Phase d→Stmt d
 | .seed i=>if h:i.val<32 then .push (.src .thirtytwo) (fun _=>true) (.goto fun _=>.seed ⟨i.val+1,by omega⟩)
      else .goto fun _=>copyStart d
 | .copy p=>relocate (copyLayout d) Phase.copy (fun _=>atCount d 0) (PivotAllFanout.machine route p)
 | .convert i p=>relocate (convLayout (PivotAllFanout.destIndex _ i)) (Phase.convert i)
      (fun _=>.trim i) (UnaryFalseMove.machine p)
 | .trim i=>if trimNeeded (PivotAllFanout.destIndex _ i) then
      .pop (high (PivotAllFanout.destIndex _ i)) (fun _ _=>none) (.goto fun _=>atCount d (i.val+1))
      else .goto fun _=>atCount d (i.val+1)
 | .run p=>relocate (childLayout d) Phase.run (fun _=>.done) (SampleT0.machine p)
 | .done=>.halt
def sourceWords (r A v g:ℕ) (b:Fin d→ℕ):Source d→List Bool
 | .r=>List.replicate r false | .A=>List.replicate A true | .v=>List.replicate v true
 | .g=>List.replicate g true | .b i=>List.replicate (b i) false | .thirtytwo=>[]
def owners (src:Source d→List Bool):Bank d→List Bool
 | .src k=>src k | _=>[]
def input (r A v g:ℕ) (b:Fin d→ℕ):Cfg d:=
 ⟨some (.seed 0),none,owners (sourceWords r A v g b)⟩
def seeded (src:Source d→List Bool):Source d→List Bool:=Function.update src .thirtytwo (List.replicate 32 true)
theorem raw_cap (r A v g:ℕ) (b:Fin d→ℕ) (j:Key d):
    (seeded (sourceWords r A v g b) (route j)).length-(if trimNeeded j then 1 else 0)=
      match j with
      | .inl i=>ParameterFloorProduct.sourceNumerator r b i-1
      | .inr i=> (![g,32,A,v+1,v+1] :Fin 5→ℕ) i-1:=by
  cases j with
  | inl i=>refine Fin.cases ?_ (fun k=>?_) i <;> simp [seeded,sourceWords,route,trimNeeded,ParameterFloorProduct.sourceNumerator]
  | inr i=>fin_cases i <;> simp [seeded,sourceWords,route,trimNeeded]
theorem stack_calls (p:Phase d):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact FiniteFanout.calls _ _ _ p
  | convert i p=>rw [machine,relocate_calls];exact (UnaryFalseMove.stack_calls p).trans (by decide)
  | run p=>rw [machine,relocate_calls];exact SampleT0.stack_calls p
  | seed i=>simp [machine];split <;> simp [stackCalls]
  | trim i=>simp [machine];split <;> simp [stackCalls]
  | done=>simp [machine,stackCalls]
def seedAt (src:Source d→List Bool) (i:ℕ):Bank d→List Bool:=
  owners (Function.update src .thirtytwo (List.replicate i true))
theorem seedRun (src:Source d→List Bool) (i:Fin 33):
  Ticks (TM2.step machine) (33-i.val) (⟨some (.seed i),none,seedAt src i.val⟩:Cfg d)
    ⟨some (copyStart d),none,owners (seeded src)⟩:=by
  by_cases hi:i.val<32
  · let j:Fin 33:=⟨i.val+1,by omega⟩
    have hStep:TM2.step machine (⟨some (.seed i),none,seedAt src i.val⟩:Cfg d)=
      some ⟨some (.seed j),none,seedAt src j.val⟩:=by
      simp [machine,hi,TM2.step,TM2.stepAux,j,seedAt,owners,List.replicate_succ]
      funext k;cases k with
      | src k=>by_cases e:k=.thirtytwo <;> simp [e,Function.update,owners]
      | _=>rfl
    have H:=seedRun src j
    convert ticks_join (ticks_one hStep) H using 1;change 33-i.val=1+(33-(i.val+1));omega
  · have he:i.val=32:=by have:=i.isLt;omega
    have hr:33-i.val=1:=by omega
    rw [hr]
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,seedAt,seeded,he]
termination_by 33-i.val
decreasing_by omega

def capResult (word:List Bool) (j:Key d):List Bool:=List.replicate (word.length-(if trimNeeded j then 1 else 0)) false
theorem convertStep (i:Fin (Fintype.card (Key d))) (s:Bank d→List Bool) (word:List Bool)
    (hWord:s (.tmp (PivotAllFanout.destIndex _ i))=word) (hHigh:s (high (PivotAllFanout.destIndex _ i))=[]):
    let j:=PivotAllFanout.destIndex (Key d) i
    Ticks (TM2.step machine) (word.length+3) (⟨some (.convert i .next),none,s⟩:Cfg d)
      ⟨some (atCount d (i.val+1)),none,
        Function.update (Function.update s (.tmp j) []) (high j) (capResult word j)⟩:=by
  intro j
  obtain ⟨a,hA,hAP,hAF⟩:=halt_to_next (convLayout j) (Phase.convert i) (fun _=>.trim i)
    UnaryFalseMove.machine machine (fun _=>rfl) (UnaryFalseMove.encoded word [] none)
    (b:=⟨some (.convert i .next),none,s⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];cases k <;> first | exact hWord | exact hHigh⟩
  let b:=Function.update (Function.update s (.tmp j) []) (high j) (List.replicate word.length false)
  have he:a=b:=by
    funext k
    by_cases h1:k=.tmp j
    · subst k
      have H:=congrFun hAP .source;change List.map id _=_ at H;rw [List.map_id] at H
      change a (.tmp j)=[] at H
      exact H.trans (by unfold b;rw [Function.update_of_ne (by cases j <;> intro e <;> cases e),Function.update_self])
    · by_cases h2:k=high j
      · subst k
        have H:=congrFun hAP .out;change List.map id _=_ at H;rw [List.map_id,List.append_nil] at H
        change a (high j)=List.replicate word.length false at H
        rw [H];unfold b;rw [Function.update_self]
      · unfold b
        rw [Function.update_of_ne h2,Function.update_of_ne h1]
        exact hAF _ (by intro k e;cases k <;> first | exact h1 e | exact h2 e)
  rw [he] at hA
  have hStep:TM2.step machine (⟨some (.trim i),none,b⟩:Cfg d)=
    some ⟨some (atCount d (i.val+1)),none,Function.update (Function.update s (.tmp j) []) (high j) (capResult word j)⟩:=by
    have hB:b (high j)=List.replicate word.length false:=Function.update_self ..
    by_cases ht:trimNeeded j=true
    · have ht':trimNeeded (PivotAllFanout.destIndex (Key d) i)=true:=ht
      simp [machine,ht',TM2.step,TM2.stepAux,capResult,ht]
      change Function.update b (high j) (b (high j)).tail=_
      rw [hB]
      simp [b,List.tail_replicate,Function.update_idem]
    · have hf:trimNeeded j=false:=by cases hh:trimNeeded j <;> simp_all
      have hf':trimNeeded (PivotAllFanout.destIndex (Key d) i)=false:=hf
      simp [machine,hf',TM2.step,TM2.stepAux,b,capResult,hf]
  exact (by simpa [Nat.add_assoc] using ticks_join hA (ticks_one hStep))
def wordAt (src:Source d→List Bool) (j:Key d):List Bool:=src (route j)
noncomputable def prepState (src:Source d→List Bool) (n:ℕ) (s:Bank d→List Bool):Prop:=
 (∀i:Fin (Fintype.card (Key d)),let j:=PivotAllFanout.destIndex _ i;
   s (.tmp j)=(if i.val<n then [] else wordAt src j) ∧
   s (high j)=(if i.val<n then capResult (wordAt src j) j else [])) ∧
 (∀k,(∀j:Key d,k≠.tmp j)→(∀j:Key d,k≠high j)→s k=owners src k)
theorem convert_update (src:Source d→List Bool) (s:Bank d→List Bool) (i:Fin (Fintype.card (Key d)))
    (h:prepState src i.val s):
    let j:=PivotAllFanout.destIndex (Key d) i
    prepState src (i.val+1) (Function.update (Function.update s (.tmp j) []) (high j) (capResult (wordAt src j) j)):=by
  intro j
  constructor
  · intro k
    let a:=PivotAllFanout.destIndex (Key d) k
    have hEq: a=j ↔ k=i:=(PivotAllFanout.destIndex _).injective.eq_iff
    have H:=h.1 k
    change s (.tmp a)=(if k.val < i.val then [] else wordAt src a) ∧
      s (high a)=(if k.val < i.val then capResult (wordAt src a) a else []) at H
    have hSep:∀a b:Key d,high a≠.tmp b:=by intro a b e;cases a <;> cases e
    by_cases he:k=i
    · subst k
      change Function.update (Function.update s (.tmp j) []) (high j) _ (.tmp j)=(if i.val < i.val+1 then [] else _) ∧
        Function.update (Function.update s (.tmp j) []) (high j) _ (high j)=(if i.val < i.val+1 then capResult (wordAt src j) j else [])
      rw [Function.update_of_ne (hSep j j).symm,Function.update_self,Function.update_self]
      simp
    · have ha:a≠j:=fun e=>he (hEq.mp e)
      change Function.update (Function.update s (.tmp j) []) (high j) _ (.tmp a)=_ ∧
        Function.update (Function.update s (.tmp j) []) (high j) _ (high a)=_
      rw [Function.update_of_ne (hSep j a).symm,Function.update_of_ne (fun e=>ha (Bank.tmp.inj e)),
        Function.update_of_ne (fun e=>ha (high_inj e)),Function.update_of_ne (hSep a j)]
      by_cases hk:k.val < i.val
      · have hk':k.val < i.val+1:=by omega
        simp only [hk,hk',ite_true] at H ⊢
        exact H
      · have hk':¬k.val < i.val+1:=by have he':k.val≠i.val:=fun e=>he (Fin.ext e);omega
        simp only [hk,hk',ite_false] at H ⊢
        exact H
  · intro k h1 h2
    rw [Function.update_of_ne (h2 j),Function.update_of_ne (h1 j)]
    exact h.2 k h1 h2
theorem convertFrom (src:Source d→List Bool) (s:Bank d→List Bool) (n L:ℕ)
    (hn:n≤Fintype.card (Key d)) (h:prepState src n s) (hL:∀j,(wordAt src j).length≤L):
    ∃t≤(Fintype.card (Key d)-n)*(L+3),∃z,
      Ticks (TM2.step machine) t (⟨some (atCount d n),none,s⟩:Cfg d)
        ⟨some (.run (.num .push)),none,z⟩ ∧ prepState src (Fintype.card (Key d)) z:=by
  by_cases hn':n<Fintype.card (Key d)
  · let i:Fin (Fintype.card (Key d)):=⟨n,hn'⟩
    let j:=PivotAllFanout.destIndex (Key d) i
    have H:=h.1 i
    change s (.tmp j)=(if n<n then [] else wordAt src j) ∧ s (high j)=(if n<n then capResult (wordAt src j) j else []) at H
    simp at H
    have hStep:=convertStep i s (wordAt src j) H.1 H.2
    let a:=Function.update (Function.update s (.tmp j) []) (high j) (capResult (wordAt src j) j)
    obtain ⟨m,hm,z,hRest,hZ⟩:=convertFrom src a (n+1) L (by omega) (convert_update src s i h) hL
    have ha:atCount d n=.convert i .next:=dite_eq_left hn'
    refine ⟨(wordAt src j).length+3+m,?_,z,?_,hZ⟩
    · have hle:=hL j
      have he:Fintype.card (Key d)-n=Fintype.card (Key d)-(n+1)+1:=by omega
      rw [he,Nat.add_mul]
      omega
    · rw [ha]
      exact ticks_join hStep hRest
  · have he:n=Fintype.card (Key d):=by omega
    subst n
    refine ⟨0,by simp,s,?_,h⟩
    simp [atCount]
    exact Ticks.nil _
termination_by Fintype.card (Key d)-n
decreasing_by omega

theorem encoded_source (r A v:ℕ) (b:Fin d→ℕ) (U L:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hU:∀i,ParameterFloorProduct.sourceNumerator r b i≤U) (hV:∀i,ParameterFloorProduct.sourceDenominator A v i≤U)
    (hL:∀j,(wordAt (seeded (sourceWords r A v (2^v) b)) j).length≤L):
    let src:=sourceWords r A v (2^v) b
    let full:=seeded src
    let T:=r*∏i,b i
    let D:=2^v*(32*A*(v+1)^2)
    ∃n≤33+PivotAllFanout.price route full+Fintype.card (Key d)*(L+3)+
      T*CapacityUnary.stageClock (d+1) U+1+(3*T+4)+D*CapacityUnary.stageClock 5 U+1+(T+1)*(3*D+5)+5,∃z,
      Ticks (TM2.step machine) n (input r A v (2^v) b) ⟨none,none,z⟩ ∧
      z (.child .T)=List.replicate T true ∧ z (.child (SampleT0.quotaKey d))=List.replicate (T/D) true ∧
      ∀j,z (.src j)=full j:=by
  intro src full T D
  have hSeed:Ticks (TM2.step machine) 33 (input r A v (2^v) b) ⟨some (copyStart d),none,owners full⟩:=by
    have H:=seedRun src 0
    have h0:seedAt src 0=owners src:=by
      funext k;cases k with
      | src k=>cases k <;> simp [seedAt,owners,src,sourceWords]
      | _=>rfl
    change Ticks (TM2.step machine) 33 ⟨some (.seed 0),none,seedAt src 0⟩ ⟨some (copyStart d),none,owners full⟩ at H
    rw [h0] at H
    exact H
  obtain ⟨s,hS,hSP,hSF⟩:=halt_to_next (copyLayout d) Phase.copy (fun _=>atCount d 0)
    (PivotAllFanout.machine route) machine (fun _=>rfl) (PivotAllFanout.encoded route full)
    (b:=⟨some (copyStart d),none,owners full⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  have hReady:prepState full 0 s:=by
    constructor
    · intro i
      let j:=PivotAllFanout.destIndex (Key d) i
      have H:=congrFun hSP (.child j)
      change List.map id _=_ at H;rw [List.map_id] at H
      refine ⟨?_,?_⟩
      · change s (.tmp j)=full (route j) at H
        simpa [wordAt,j] using H
      · have HH:=hSF (high j) (by intro k e;cases k <;> cases hJ:j <;> simp [copyLayout,copySlot,high,hJ] at e)
        have hh:owners full (high j)=[]:=by cases j <;> rfl
        change s (high j)=owners full (high j) at HH
        rw [hh] at HH
        simpa [j] using HH
    · intro k h1 h2
      cases k with
      | src k=>
        have H:=congrFun hSP (.source (PivotAllFanout.sourceIndex _ k))
        change List.map id _=_ at H;rw [List.map_id] at H
        change s (.src ((PivotAllFanout.sourceIndex _).symm ((PivotAllFanout.sourceIndex _) k)))=_ at H
        rw [Equiv.symm_apply_apply] at H
        simpa [FiniteFanout.owners,PivotAllFanout.wordsIndex,owners] using H
      | tmp k=>exact False.elim (h1 k rfl)
      | work=>have H:=congrFun hSP .work;change List.map id _=_ at H;rw [List.map_id] at H;exact H
      | child k=>exact hSF _ (by intro k e;cases k <;> cases e)
  obtain ⟨t,ht,a,hARun,hReady'⟩:=convertFrom full s 0 L (Nat.zero_le _) hReady hL
  have hChild:project (childLayout d) a=(SampleT0.input (ParameterFloorProduct.sourceNumerator r b)
      (ParameterFloorProduct.sourceDenominator A v)).stk:=by
    have hHigh (j:Key d):a (high j)=capResult (wordAt full j) j:=by
      obtain ⟨i,rfl⟩:=(PivotAllFanout.destIndex (Key d)).surjective j
      have H:=(hReady'.1 i).2
      rw [ite_eq_left i.isLt] at H
      exact H
    funext k
    change List.map id _=_
    rw [List.map_id]
    cases k with
    | floor k=>cases k with
      | num k=>cases k with
        | hi i=>
          have H:=hHigh (.inl i)
          unfold capResult wordAt at H
          rw [raw_cap] at H
          exact H
        | lo i=>exact hReady'.2 _ (by intro j e;cases e) (by intro j e;cases j <;> cases e)
      | den k=>cases k with
        | hi i=>
          have H:=hHigh (.inr i)
          unfold capResult wordAt at H
          rw [raw_cap] at H
          exact H
        | lo i=>exact hReady'.2 _ (by intro j e;cases e) (by intro j e;cases j <;> cases e)
      | div k=>cases k <;> exact hReady'.2 _ (by intro j e;cases e) (by intro j e;cases j <;> cases e)
    | _=>exact hReady'.2 _ (by intro j e;cases e) (by intro j e;cases j <;> cases e)
  obtain ⟨m,hm,z0,hRun,hT,hQ⟩:=SampleT0.encoded_source r A v b U hr hA hb hU hV
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (childLayout d) Phase.run (fun _=>.done)
    SampleT0.machine machine (fun _=>rfl) hRun
    (b:=⟨some (.run (.num .push)),none,a⟩) ⟨rfl,rfl,hChild⟩
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,none,z⟩:Cfg d) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨33+PivotAllFanout.price route full+t+m+1,?_,z,ticks_join (ticks_join (ticks_join (ticks_join hSeed hS) hARun) hZ) hStop,?_,?_,?_⟩
  · simp only [Nat.sub_zero] at ht
    change m≤T*CapacityUnary.stageClock (d+1) U+1+(3*T+4)+D*CapacityUnary.stageClock 5 U+1+(T+1)*(3*D+5)+4 at hm
    omega
  · have H:=congrFun hZP .T;change List.map id _=_ at H;rw [List.map_id,hT] at H;exact H
  · have H:=congrFun hZP (SampleT0.quotaKey d);change List.map id _=_ at H;rw [List.map_id,hQ] at H;exact H
  · intro j
    rw [hZF _ (by intro k e;cases e)]
    exact hReady'.2 _ (by intro k e;cases e) (by intro k e;cases k <;> cases e)
end SharpSparseBases.Algorithm.Binary.SampleT0Caps
