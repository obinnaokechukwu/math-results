module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialInputRoute
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace DescriptorInitialScoreLink
noncomputable section
deriving instance Fintype for Bank
end
end DescriptorInitialScoreLink
namespace DescriptorInitialPair
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
def slots:Fin (Fintype.card Bank)→Bank:=(Fintype.equivFin Bank).symm
def sources:Source→Fin (Fintype.card Source):=Fintype.equivFin Source
def routes:Fin (Fintype.card Bank)→Fin (Fintype.card Source):=sources ∘ inputRoute ∘ slots
abbrev FanBank:=FiniteFanout.Bank Bank (Fintype.card Source)
abbrev FanPhase:=FiniteFanout.Phase (Fintype.card Bank)
theorem slots_inj:Function.Injective slots:=(Fintype.equivFin Bank).symm.injective
def inputs (s:Source→List Bool):Fin (Fintype.card Source)→List Bool:=s ∘ (Fintype.equivFin Source).symm
def fanMachine:=FiniteFanout.machine slots slots_inj routes
def fanStart:FanPhase:=.run (LocalRouteCopy.firstPhase (Fintype.card Bank))
def fanPrice (s:Source→List Bool):ℕ:=LocalRouteCopy.priceFrom routes ⟨0,by
  let h:Nonempty Bank:=⟨.inl (false,.gen .pairCap)⟩
  exact Fintype.card_pos⟩ (inputs s)+1
theorem fan_exact (s:Source→List Bool):
    Ticks (TM2.step fanMachine) (fanPrice s)
      (FiniteFanout.cfg (some fanStart) none (fun _=>[]) (inputs s))
      (FiniteFanout.cfg none none (s ∘ inputRoute) (inputs s)):=by
  have hD:0<Fintype.card Bank:=Fintype.card_pos_iff.mpr ⟨.inl (false,.gen .pairCap)⟩
  obtain ⟨z,h,hL,hV,hSlot,_,hSource,hWork⟩:=FiniteFanout.encoded_active slots slots_inj routes
    (fun _=>[]) (inputs s) hD (fun _=>rfl)
  have he:z.stk=FiniteFanout.owners (s ∘ inputRoute) (inputs s):=by
    funext b
    cases b with
    | source i=>exact hSource i
    | work=>exact hWork
    | child b=>
      let i:Fin (Fintype.card Bank):=(Fintype.equivFin Bank) b
      have hi:slots i=b:=(Fintype.equivFin Bank).symm_apply_apply b
      rw [←hi,hSlot i]
      change s ((Fintype.equivFin Source).symm ((Fintype.equivFin Source) (inputRoute (slots i))))=s (inputRoute (slots i))
      rw [Equiv.symm_apply_apply]
  have hz:z=FiniteFanout.cfg (some .done) none (s ∘ inputRoute) (inputs s):=by
    cases z
    simp_all [FiniteFanout.cfg]
  rw [hz] at h
  have ht:TM2.step fanMachine (FiniteFanout.cfg (some .done) none (s ∘ inputRoute) (inputs s))=
      some (FiniteFanout.cfg none none (s ∘ inputRoute) (inputs s)):=rfl
  exact ticks_join h (ticks_one ht)
end
end DescriptorInitialPair
end SharpSparseBases.Algorithm.Binary
