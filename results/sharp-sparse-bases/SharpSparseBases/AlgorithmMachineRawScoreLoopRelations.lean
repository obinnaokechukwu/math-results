module
public import SharpSparseBases.AlgorithmMachineRawScoreLoopFrame

/-! Small exact physical owner relations for raw-score restart. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop
set_option synthInstance.maxSize 1000
open Turing
open StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

set_option linter.unusedSimpArgs false in
theorem header_step (pos neg den : List Bool) (j : Job) (tail : List Bool) :
    Ticks (TM2.step machine) 2
      (cfg (some .next) none pos neg den (j.wire++tail))
      (cfg (some (.load j.sign (.marker 0))) (some j.sign) pos neg den (FieldPacket.wire j.fields++tail)) := by
  have h₁ : TM2.step machine (cfg (some .next) none pos neg den (j.wire++tail))=
      some (cfg (some .sign) (some true) pos neg den (j.sign::(FieldPacket.wire j.fields++tail))) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Job.wire,stream,Function.update]
    funext k
    cases k with
    | inl k=>rfl
    | inr k=>cases k <;> rename_i j <;> cases j <;> rfl
  have h₂ : TM2.step machine (cfg (some .sign) (some true) pos neg den (j.sign::(FieldPacket.wire j.fields++tail)))=
      some (cfg (some (.load j.sign (.marker 0))) (some j.sign) pos neg den (FieldPacket.wire j.fields++tail)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,stream,Function.update]
    funext k
    cases k with
    | inl k=>rfl
    | inr k=>cases k <;> rename_i j <;> cases j <;> rfl
  exact Ticks.cons h₁ (ticks_one h₂)

theorem score_related (j : Job) (v pos neg : ℕ) (ds : List ℕ) (a : ℕ)
    (ha : a=if j.sign then pos else neg) (hv : j.accWidth=v)
    (u : Bank→List Bool)
    (hpacket : ∀ i,u (.inl (fieldSlot i))=j.fields i)
    (hnotfield : ∀ k,fieldAt k=none→k≠denominatorBank→u (.inl k)=[])
    (hden : u (.inl denominatorBank)=MultiplierProduct.wire v ds)
    (hacc : ∀ s,u (accBank s)=if s then bits v pos else bits v neg) :
    Related (scoreLayout j.sign) (Phase.score j.sign) (fun _=>.retire j.sign (.clear 0))
      (RawScore.input j.b j.width j.pad a j.numerator j.index j.caps j.query j.factors ds)
      ⟨some (.score j.sign (.prep (.odo (.init .next)))),none,u⟩ := by
  refine ⟨rfl,rfl,?_⟩
  funext k
  rw [score_project]
  change u (scoreSlot j.sign k)=j.startStacks a ds k
  rw [Job.startStacks_eq]
  by_cases hk:k=runningBank
  · subst k
    change u (accBank j.sign)=bits j.accWidth a
    rw [hacc,hv,ha]
    split <;> rfl
  · have hs:scoreSlot j.sign k=.inl k := by unfold scoreSlot;rw [ite_eq_right hk]
    rw [hs,ite_eq_right hk]
    by_cases hd:k=denominatorBank
    · subst k
      change u (.inl denominatorBank)=MultiplierProduct.wire j.accWidth ds
      rw [hv]
      exact hden
    · rw [ite_eq_right hd]
      cases h:fieldAt k with
      | none=>exact hnotfield k h hd
      | some i=>rw [←fieldAt_some k i h];exact hpacket i

theorem retire_related (j : Job) (a : ℕ) (ds : List ℕ) (r : Register)
    (z : Bank→List Bool)
    (hscore : ∀ k,z (scoreSlot j.sign k)=j.spentStacks a ds k) (htemp : z retireTemp=[]) :
    Related (retireLayout j.sign) (Phase.retire j.sign) (fun _=>.next)
      (RawRetire.active (.clear 0) r (RawRetire.owners j.retired
        (bits j.accWidth (j.contribution ds+a)) [] []))
      ⟨some (.retire j.sign (.clear 0)),r,z⟩ := by
  refine ⟨rfl,rfl,?_⟩
  funext k
  rw [retire_project]
  cases k with
  | retired i=>
    have hslot : scoreSlot j.sign (retireField i)=retireSlot j.sign (.retired i) := by
      unfold scoreSlot
      rw [ite_eq_right (retire_not_running i)]
      rfl
    rw [←hslot]
    change z (scoreSlot j.sign (retireField i))=j.retired i
    rw [hscore,Job.spentStacks_eq,ite_eq_right (retire_not_result i),ite_eq_right (retire_not_den i),retireAt_slot]
  | result=>
    change z (scoreSlot j.sign resultBank)=_
    rw [hscore,Job.spentStacks_eq]
    rfl
  | running=>
    change z (scoreSlot j.sign runningBank)=_
    rw [hscore,Job.spentStacks_eq]
    rfl
  | temp=>exact htemp

theorem final_owners (j : Job) (v pos neg : ℕ) (ds : List ℕ) (tail : List Bool)
    (hv : j.accWidth=v) (u z t : Bank→List Bool) (a : ℕ) (ha : a=if j.sign then pos else neg)
    (hnotfield : ∀ k,fieldAt k=none→k≠denominatorBank→u (.inl k)=[])
    (htail : u stream=tail)
    (hacc : ∀ s,u (accBank s)=if s then bits v pos else bits v neg)
    (hscore : ∀ k,z (scoreSlot j.sign k)=j.spentStacks a ds k)
    (hscoreFrame : ∀ k,(∀ b,k≠scoreSlot j.sign b)→z k=u k)
    (hret : ∀ k,t (retireSlot j.sign k)=
      RawRetire.owners (fun _=>[]) [] (bits j.accWidth (j.contribution ds+a)) [] k)
    (hretFrame : ∀ k,(∀ b,k≠retireSlot j.sign b)→t k=z k) :
    t=owners (bits v (if j.sign then j.contribution ds+pos else pos))
        (bits v (if j.sign then neg else j.contribution ds+neg)) (MultiplierProduct.wire v ds) tail := by
  funext k
  cases k with
  | inl k=>
    by_cases hres:k=resultBank
    · subst k;exact hret .result
    cases hr:retireAt k with
    | some i=>
      have hslot:=retireAt_some k i hr
      rw [←hslot]
      have h:=hret (.retired i)
      change t (.inl (retireField i))=[] at h
      have hn:=retire_not_den i
      simp only [owners,hn,ite_false]
      exact h
    | none=>
      rw [hretFrame _ (retire_outside j.sign k hr hres)]
      by_cases hk:k=runningBank
      · subst k
        rw [hscoreFrame _ (score_shadow_running j.sign),hnotfield _ (by decide) (by decide)]
        rfl
      · have heq:scoreSlot j.sign k=.inl k := by unfold scoreSlot;rw [ite_eq_right hk]
        rw [←heq,hscore,Job.spentStacks_eq,ite_eq_right hres]
        by_cases hd:k=denominatorBank
        · rw [ite_eq_left hd,hv,heq]
          simp [owners,hd]
        · rw [ite_eq_right hd,hr,heq]
          simp [owners,hd]
  | inr k=>
    cases k with
    | inr k=>
      cases k
      · change t stream=tail
        rw [hretFrame _ (retire_stream_frame j.sign),hscoreFrame _ (score_stream_frame j.sign)]
        exact htail
      · exact hret .temp
    | inl k=>
      by_cases hk:k=j.sign
      · subst k
        have h:=hret RawRetire.Bank.running
        change t (accBank j.sign)=bits j.accWidth (j.contribution ds+a) at h
        rw [hv] at h
        cases hs:j.sign
        · rw [hs] at h
          simpa only [ha,hs,Bool.false_eq_true,ite_false,owners,accBank] using h
        · rw [hs] at h
          simpa only [ha,hs,ite_true,owners,accBank] using h
      · change t (accBank k)=_
        rw [hretFrame _ (retire_other_acc j.sign k hk),hscoreFrame _ (score_other_acc j.sign k hk),hacc]
        cases k
        · cases hs:j.sign
          · exact False.elim (hk hs.symm)
          · rfl
        · cases hs:j.sign
          · rfl
          · exact False.elim (hk hs.symm)

end SharpSparseBases.Algorithm.Binary.RawScoreLoop
