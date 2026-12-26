module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialScoreSource
public import SharpSparseBases.AlgorithmMachineWeightedScaleSource
import Mathlib.Tactic

/-! Paid serial execution of the two initial source score computations.
The K magnitude is already most-significant-first, exactly the existing
schoolbook multiplier's input representation. Alias its physical owner
rather than creating a second word. The J sign is saved in finite control. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialPair
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev SBank:=DescriptorInitialScoreLink.Bank
abbrev SPhase:=DescriptorInitialScoreLink.Phase
def multiplier:WeightedScale.Bank:=.mul .multiplier
abbrev Bank:=(Bool×SBank) ⊕ {b:WeightedScale.Bank // b≠multiplier}
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | j (p:SPhase) | resetK | k (jp:Bool) (p:SPhase) | resetScale (jp:Bool)
  | scale (jp:Bool) (p:WeightedScale.Phase) | done (jp:Bool) deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def scoreSlot (side:Bool) (b:SBank):Bank:=.inl (side,b)
def scoreLayout (side:Bool):Layout DescriptorInitialScoreLink.Alphabet Alphabet:=
  ⟨⟨scoreSlot side,fun _ _ h=>congrArg Prod.snd (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def scaleSlot (b:WeightedScale.Bank):Bank:=if h:b=multiplier then
  scoreSlot true DescriptorInitialScoreLink.magnitudeBank else .inr ⟨b,h⟩
theorem scaleSlot_inj:Function.Injective scaleSlot:=by
  intro a b h
  by_cases ha:a=multiplier <;> by_cases hb:b=multiplier
  · exact ha.trans hb.symm
  · simp [scaleSlot,ha,hb,scoreSlot] at h
  · simp [scaleSlot,ha,hb,scoreSlot] at h
  · simpa [scaleSlot,ha,hb] using h
def scaleLayout:Layout WeightedScale.Alphabet Alphabet:=
  ⟨⟨scaleSlot,scaleSlot_inj⟩,fun _=>Equiv.refl Bool⟩
def startScale:WeightedScale.Phase:=.mul (.initRead,.done)
noncomputable def machine (jgen kgen:DescriptorFamilies.Phase→DescriptorFamilies.Stmt)
    (kp:SPhase):Phase→Stmt
  | .j p=>relocate (scoreLayout false) Phase.j (fun _=>.resetK) (DescriptorInitialScoreLink.machine jgen p)
  | .resetK=>.branch (fun r=>r.getD false) (.load (fun _=>none) (.goto fun _=>.k true kp)) (.load (fun _=>none) (.goto fun _=>.k false kp))
  | .k jp p=>relocate (scoreLayout true) (Phase.k jp) (fun _=>.resetScale jp)
      (DescriptorInitialScoreLink.machine kgen p)
  | .resetScale jp=>.load (fun _=>none) (.goto fun _=>.scale jp startScale)
  | .scale jp p=>relocate scaleLayout (Phase.scale jp) (fun _=>.done jp) (WeightedScale.machine p)
  | .done jp=>.load (fun _=>some jp) .halt
def owners (j k:SBank→List Bool) (s:WeightedScale.Bank→List Bool):Bank→List Bool
  | .inl (false,b)=>j b | .inl (true,b)=>k b | .inr b=>s b.val
def cfg (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
theorem score_view (side:Bool) (j k:SBank→List Bool) (s:WeightedScale.Bank→List Bool):
    project (scoreLayout side) (owners j k s)=(if side then k else j):=by
  funext b
  cases side
  · change (j b).map id=j b;simp
  · change (k b).map id=k b;simp
theorem scale_view (j k:SBank→List Bool) (s:WeightedScale.Bank→List Bool)
    (h:k DescriptorInitialScoreLink.magnitudeBank=s multiplier):
    project scaleLayout (owners j k s)=s:=by
  funext b
  change (owners j k s (scaleSlot b)).map id=s b
  rw [List.map_id]
  by_cases hb:b=multiplier
  · subst b;rw [show scaleSlot multiplier=scoreSlot true DescriptorInitialScoreLink.magnitudeBank by unfold scaleSlot;rw [dite_eq_left rfl]];exact h
  · simp [scaleSlot,hb,owners]
theorem j_run (jg kg:DescriptorFamilies.Phase→DescriptorFamilies.Stmt) (kp:SPhase)
    (a z:DescriptorInitialScoreLink.Cfg) (k:SBank→List Bool) (s:WeightedScale.Bank→List Bool)
    (p:SPhase) (n:ℕ) (ha:a.l=some p) (hz:z.l=none)
    (h:Ticks (TM2.step (DescriptorInitialScoreLink.machine jg)) n a z):
    Ticks (TM2.step (machine jg kg kp)) n
      (cfg (some (.j p)) a.var (owners a.stk k s))
      (cfg (some .resetK) z.var (owners z.stk k s)):=by
  have hr:Related (scoreLayout false) Phase.j (fun _=>.resetK) a
      (cfg (some (.j p)) a.var (owners a.stk k s)):=by
    refine ⟨?_,rfl,?_⟩
    · change some (.j p)=some (Label Phase.j (fun _=>.resetK) a)
      unfold Label;rw [ha]
    · exact score_view false _ _ _
  have hh:Ticks (TM2.step (DescriptorInitialScoreLink.machine jg)) n a ⟨none,z.var,z.stk⟩:=by
    have he:z=⟨none,z.var,z.stk⟩:=by cases z;simp_all
    rwa [←he]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (scoreLayout false) Phase.j (fun _=>.resetK)
    (DescriptorInitialScoreLink.machine jg) (machine jg kg kp) (fun _=>rfl) hh hr
  have he:u=owners z.stk k s:=by
    funext b
    cases b with
    | inl q=>
      rcases q with ⟨b,q⟩
      cases b with
      | false=>have e:=congrFun hp q;change (u (.inl (false,q))).map id=z.stk q at e;simpa [owners] using e
      | true=>apply hf;intro x;change Sum.inl (true,q)≠Sum.inl (false,x);simp
    | inr q=>apply hf;intro x;change Sum.inr q≠Sum.inl (false,x);simp
  rw [he] at hu
  exact hu
theorem k_run (jg kg:DescriptorFamilies.Phase→DescriptorFamilies.Stmt) (kp:SPhase)
    (a z:DescriptorInitialScoreLink.Cfg) (j:SBank→List Bool) (s:WeightedScale.Bank→List Bool)
    (jp:Bool) (p:SPhase) (n:ℕ) (ha:a.l=some p) (hz:z.l=none)
    (h:Ticks (TM2.step (DescriptorInitialScoreLink.machine kg)) n a z):
    Ticks (TM2.step (machine jg kg kp)) n
      (cfg (some (.k jp p)) a.var (owners j a.stk s))
      (cfg (some (.resetScale jp)) z.var (owners j z.stk s)):=by
  have hr:Related (scoreLayout true) (Phase.k jp) (fun _=>.resetScale jp) a
      (cfg (some (.k jp p)) a.var (owners j a.stk s)):=by
    refine ⟨?_,rfl,?_⟩
    · change some (.k jp p)=some (Label (Phase.k jp) (fun _=>.resetScale jp) a)
      unfold Label;rw [ha]
    · exact score_view true _ _ _
  have hh:Ticks (TM2.step (DescriptorInitialScoreLink.machine kg)) n a ⟨none,z.var,z.stk⟩:=by
    have he:z=⟨none,z.var,z.stk⟩:=by cases z;simp_all
    rwa [←he]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (scoreLayout true) (Phase.k jp) (fun _=>.resetScale jp)
    (DescriptorInitialScoreLink.machine kg) (machine jg kg kp) (fun _=>rfl) hh hr
  have he:u=owners j z.stk s:=by
    funext b
    cases b with
    | inl q=>
      rcases q with ⟨b,q⟩
      cases b with
      | true=>have e:=congrFun hp q;change (u (.inl (true,q))).map id=z.stk q at e;simpa [owners] using e
      | false=>apply hf;intro x;change Sum.inl (false,q)≠Sum.inl (true,x);simp
    | inr q=>apply hf;intro x;change Sum.inr q≠Sum.inl (true,x);simp
  rw [he] at hu
  exact hu
theorem scale_run (jg kg:DescriptorFamilies.Phase→DescriptorFamilies.Stmt) (kp:SPhase)
    (jp:Bool) (j k:SBank→List Bool) (V K G:ℕ)
    (hK:K<2^V) (hG:G<2^V) (hP:2*(K*G)<2^V)
    (hword:k DescriptorInitialScoreLink.magnitudeBank=(bits V K).reverse):
    ∃ n≤20*V^2+18*V+10,
      Ticks (TM2.step (machine jg kg kp)) n
        (cfg (some (.scale jp startScale)) none (owners j k (WeightedScale.input V K G).stk))
        (cfg (some (.done jp)) (some false)
          (owners j (Function.update k DescriptorInitialScoreLink.magnitudeBank [])
            (WeightedScale.output V G (K*G)).stk)):=by
  let a:=WeightedScale.input V K G
  let z:=WeightedScale.output V G (K*G)
  have hm: a.stk multiplier=(bits V K).reverse:=rfl
  obtain ⟨n,hn,h⟩:=WeightedScale.encoded V K G hK hG hP
  have hr:Related scaleLayout (Phase.scale jp) (fun _=>.done jp) a
    (cfg (some (.scale jp startScale)) none (owners j k a.stk)):=by
    exact ⟨rfl,rfl,scale_view j k a.stk (hword.trans hm.symm)⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next scaleLayout (Phase.scale jp) (fun _=>.done jp)
    WeightedScale.machine (machine jg kg kp) (fun _=>rfl) h hr
  have he:u=owners j (Function.update k DescriptorInitialScoreLink.magnitudeBank []) z.stk:=by
    funext b
    cases b with
    | inr b=>
      have e:=congrFun hp b.val
      change (u (scaleSlot b.val)).map id=z.stk b.val at e
      rw [List.map_id,show scaleSlot b.val=.inr b by unfold scaleSlot;rw [dite_eq_right b.property]] at e
      exact e
    | inl q=>
      rcases q with ⟨b,q⟩
      cases b with
      | false=>
        apply hf;intro x;change Sum.inl (false,q)≠scaleSlot x
        by_cases hx:x=multiplier <;> simp [scaleSlot,hx,scoreSlot]
      | true=>
        by_cases hq:q=DescriptorInitialScoreLink.magnitudeBank
        · subst q
          have e:=congrFun hp multiplier
          change (u (scaleSlot multiplier)).map id=[] at e
          rw [List.map_id,show scaleSlot multiplier=scoreSlot true DescriptorInitialScoreLink.magnitudeBank by unfold scaleSlot;rw [dite_eq_left rfl]] at e
          simpa [owners,scoreSlot] using e
        · rw [show owners j (Function.update k DescriptorInitialScoreLink.magnitudeBank []) z.stk (.inl (true,q))=k q by simp [owners,Function.update_of_ne hq]]
          apply hf;intro x;change Sum.inl (true,q)≠scaleSlot x
          by_cases hx:x=multiplier <;> simp [scaleSlot,hx,scoreSlot,hq]
  rw [he] at hu
  exact ⟨n,hn,hu⟩
theorem encoded_pair (jg kg:DescriptorFamilies.Phase→DescriptorFamilies.Stmt)
    (jp:Bool) (p q:SPhase) (j k jo ko:SBank→List Bool) (V K G nj nk:ℕ)
    (hj:Ticks (TM2.step (DescriptorInitialScoreLink.machine jg)) nj
      ⟨some p,none,j⟩ ⟨none,some jp,jo⟩)
    (hk:Ticks (TM2.step (DescriptorInitialScoreLink.machine kg)) nk
      ⟨some q,none,k⟩ ⟨none,some true,ko⟩)
    (hword:ko DescriptorInitialScoreLink.magnitudeBank=(bits V K).reverse)
    (hK:K<2^V) (hG:G<2^V) (hP:2*(K*G)<2^V):
    ∃ n≤nj+nk+20*V^2+18*V+13,
      Ticks (TM2.step (machine jg kg q)) n
        (cfg (some (.j p)) none (owners j k (WeightedScale.input V K G).stk))
        (cfg none (some jp)
          (owners jo (Function.update ko DescriptorInitialScoreLink.magnitudeBank [])
            (WeightedScale.output V G (K*G)).stk)):=by
  let s:=(WeightedScale.input V K G).stk
  have h1:=j_run jg kg q ⟨some p,none,j⟩ ⟨none,some jp,jo⟩ k s p nj rfl rfl hj
  have h2:TM2.step (machine jg kg q) (cfg (some .resetK) (some jp) (owners jo k s))=
     some (cfg (some (.k jp q)) none (owners jo k s)):=by cases jp <;> rfl
  have h3:=k_run jg kg q ⟨some q,none,k⟩ ⟨none,some true,ko⟩ jo s jp q nk rfl rfl hk
  have h4:TM2.step (machine jg kg q) (cfg (some (.resetScale jp)) (some true) (owners jo ko s))=
    some (cfg (some (.scale jp startScale)) none (owners jo ko s)):=rfl
  obtain ⟨m,hm,h5⟩:=scale_run jg kg q jp jo ko V K G hK hG hP hword
  let final:=owners jo (Function.update ko DescriptorInitialScoreLink.magnitudeBank []) (WeightedScale.output V G (K*G)).stk
  have h6:TM2.step (machine jg kg q) (cfg (some (.done jp)) (some false) final)=
    some (cfg none (some jp) final):=rfl
  refine ⟨nj+1+nk+1+m+1,by omega,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) (ticks_one h4)) h5) (ticks_one h6)⟩
end SharpSparseBases.Algorithm.Binary.DescriptorInitialPair
