module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixReadyRoute
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixRepeatTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixInput
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
def slots:Fin (Fintype.card PBank)→PBank:=(Fintype.equivFin PBank).symm
def sources:Source→Fin (Fintype.card Source):=Fintype.equivFin Source
def routes:Fin (Fintype.card PBank)→Fin (Fintype.card Source):=sources ∘ readyRoute ∘ slots
abbrev FanBank:=FiniteFanout.Bank PBank (Fintype.card Source)
abbrev FanPhase:=FiniteFanout.Phase (Fintype.card PBank)
theorem slots_inj:Function.Injective slots:=(Fintype.equivFin PBank).symm.injective
def inputs (s:Source→List Bool):Fin (Fintype.card Source)→List Bool:=s ∘ (Fintype.equivFin Source).symm
def fanMachine:=FiniteFanout.machine slots slots_inj routes
def fanStart:FanPhase:=.run (LocalRouteCopy.firstPhase (Fintype.card PBank))
def fanPrice (s:Source→List Bool):ℕ:=LocalRouteCopy.priceFrom routes ⟨0,by
  let h:Nonempty PBank:=⟨.inl .out⟩
  exact Fintype.card_pos⟩ (inputs s)+1
theorem fan_exact (s:Source→List Bool):
    Ticks (TM2.step fanMachine) (fanPrice s)
      (FiniteFanout.cfg (some fanStart) none (fun _=>[]) (inputs s))
      (FiniteFanout.cfg none none (s ∘ readyRoute) (inputs s)):=by
  have hD:0<Fintype.card PBank:=Fintype.card_pos_iff.mpr ⟨.inl .out⟩
  obtain ⟨z,h,hL,hV,hSlot,_,hSource,hWork⟩:=FiniteFanout.encoded_active slots slots_inj routes
    (fun _=>[]) (inputs s) hD (fun _=>rfl)
  have he:z.stk=FiniteFanout.owners (s ∘ readyRoute) (inputs s):=by
    funext b
    cases b with
    | source i=>exact hSource i
    | work=>exact hWork
    | child b=>
      let i:Fin (Fintype.card PBank):=(Fintype.equivFin PBank) b
      have hi:slots i=b:=(Fintype.equivFin PBank).symm_apply_apply b
      rw [←hi,hSlot i]
      change s ((Fintype.equivFin Source).symm ((Fintype.equivFin Source) (readyRoute (slots i))))=s (readyRoute (slots i))
      rw [Equiv.symm_apply_apply]
  have hz:z=FiniteFanout.cfg (some .done) none (s ∘ readyRoute) (inputs s):=by
    cases z
    simp_all [FiniteFanout.cfg]
  rw [hz] at h
  have ht:TM2.step fanMachine (FiniteFanout.cfg (some .done) none (s ∘ readyRoute) (inputs s))=
      some (FiniteFanout.cfg none none (s ∘ readyRoute) (inputs s)):=rfl
  exact ticks_join h (ticks_one ht)
end
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixInput
