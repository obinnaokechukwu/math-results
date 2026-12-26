module
public import SharpSparseBases.AlgorithmMachineAdaptiveScheduler
public import SharpSparseBases.AlgorithmTrials
import Mathlib.Tactic
/-! Exact inductive scheduling contract. The only remaining callback is
a physically executed generator at the actual current residual, not a
future queue or a supplied selection. A real feedback-kernel run is
required for each generated source queue. Both callbacks have explicit
clock and frame obligations. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveScheduler
open SharpSparseBases.Algorithm
open Turing StackLinker ConditionalTM2
variable {B G Box:Type} [DecidableEq B] {C:ℕ}
variable (cl:Bool→Layout ResidualCheck.Alphabet (@Alphabet B)) (rl:Layout RoundFeedbackKernel.Alphabet (@Alphabet B))
variable (gen:Bool→G→TM2.Stmt (@Alphabet B) G Register) (start:Bool→G)
def loopClock (C fuel G F:ℕ):ℕ:=fuel*(2*C+3+1+G+F)+(2*C+4)
theorem encoded_adaptive_loop
    (generate:Finset (Fin C)→List (Trial (Fin C) Box))
    (merge:Box→Box→Box)
    (Ready Generated:Bool→Box→Finset (Fin C)→(B→List Bool)→Prop)
    (Gtime Ftime:ℕ)
    (hg:∀r:Finset (Fin C),r.Nonempty→∃t∈generate r,0<(newlyServed r t).card)
    (hcheck:∀side current r s,Ready side current r s→project (cl side) s=
      (ResidualCheck.cfg (some (.scan false)) none (Bitmap.mask r) []).stk)
    (hgen:∀side current r s,r.Nonempty→Ready side current r s→
      ∃ n≤Gtime,∃ z,Ticks (TM2.step (gen side)) n ⟨some (start side),none,s⟩ ⟨none,none,z⟩ ∧ Generated side current r z)
    (hfeedback:∀side current r s,r.Nonempty→Generated side current r s→
      ∃ best,bestTrial r (generate r)=some best ∧
      ∃ n≤Ftime,∃ a b:RoundFeedbackKernel.Bank→List Bool,
        project rl s=a ∧
        Ticks (TM2.step RoundFeedbackKernel.machine) n (RoundFeedbackKernel.cfg (some (.seed side)) none a)
          (RoundFeedbackKernel.cfg none none b) ∧
        ∀z,project rl z=b→(∀ j,(∀k,j≠rl.slot k)→z j=s j)→
          Ready (!side) (merge current best.box) (r\best.marks) z)
    (fuel:ℕ) (side:Bool) (current:Box) (r:Finset (Fin C)) (s:B→List Bool)
    (hcard:r.card≤fuel) (hReady:Ready side current r s):
    ∃ ts,trialLoop generate fuel r=some ts ∧
      ∃ n≤loopClock C fuel Gtime Ftime,∃ side' z,
        Ticks (TM2.step (machine cl rl gen start)) n (cfg (some (.check side (.scan false))) none s)
          (cfg none none z) ∧ Ready side' (ts.foldl (fun cur t=>merge cur t.box) current) ∅ z:=by
  induction fuel generalizing side current r s with
  | zero=>
    have he:r=∅:=Finset.card_eq_zero.mp (by omega)
    subst r
    have h:=checkRun cl rl gen start side (Bitmap.mask (∅:Finset (Fin C))) s (hcheck _ _ _ _ hReady)
    rw [ResidualCheck.bitmap_any,show decide ((∅:Finset (Fin C)).Nonempty)=false by rfl,Bitmap.mask_length] at h
    have h1:Ticks (TM2.step (machine cl rl gen start)) (2*C+3) (cfg (some (.check side (.scan false))) none s)
        (cfg (some (.done side)) (some false) s):=h
    refine ⟨[],by simp [trialLoop],2*C+4,by simp [loopClock],side,s,?_,hReady⟩
    have H:=ticks_join h1 (endRun cl rl gen start side s)
    exact H
  | succ fuel ih=>
    by_cases he:r=∅
    · subst r
      have h:=checkRun cl rl gen start side (Bitmap.mask (∅:Finset (Fin C))) s (hcheck _ _ _ _ hReady)
      rw [ResidualCheck.bitmap_any,show decide ((∅:Finset (Fin C)).Nonempty)=false by rfl,Bitmap.mask_length] at h
      have h1:Ticks (TM2.step (machine cl rl gen start)) (2*C+3) (cfg (some (.check side (.scan false))) none s)
          (cfg (some (.done side)) (some false) s):=h
      refine ⟨[],by simp [trialLoop],2*C+4,by unfold loopClock;omega,side,s,?_,hReady⟩
      have H:=ticks_join h1 (endRun cl rl gen start side s)
      exact H
    · have hr: r.Nonempty:=Finset.ne_empty_iff_nonempty.mp he
      have h:=checkRun cl rl gen start side (Bitmap.mask r) s (hcheck _ _ _ _ hReady)
      rw [ResidualCheck.bitmap_any,decide_eq_true hr,Bitmap.mask_length] at h
      have h1:Ticks (TM2.step (machine cl rl gen start)) (2*C+3) (cfg (some (.check side (.scan false))) none s)
          (cfg (some (.reset side)) (some true) s):=h
      obtain ⟨ng,hng,g,hG,hg'⟩:=hgen side current r s hr hReady
      have h2:=resetRun cl rl gen start side s
      have h3:=generatorRun cl rl gen start side s g ng hG
      obtain ⟨best,hbest,nf,hnf,a,b,hP,hF,hnext⟩:=hfeedback side current r g hr hg'
      obtain ⟨z,h4,hz,hframe⟩:=feedbackRun cl rl gen start side g hF hP
      obtain ⟨t,ht,_,hpos,_⟩:=bestTrial_correct r (generate r) (hg r hr)
      have hb:best=t:=Option.some.inj (hbest.symm.trans ht)
      rw [←hb] at hpos
      have hsum:=Finset.card_sdiff_add_card_inter r best.marks
      change 0<(r∩best.marks).card at hpos
      have hcard':(r\best.marks).card≤fuel:=by omega
      obtain ⟨ts,hts,n,hn,side',out,h5,hout⟩:=ih (!side) (merge current best.box) (r\best.marks) z hcard' (hnext z hz hframe)
      refine ⟨best::ts,by simp [trialLoop,he,hbest,hts],2*C+3+1+ng+nf+n,?_,side',out,
        ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5,hout⟩
      have H:loopClock C (fuel+1) Gtime Ftime=loopClock C fuel Gtime Ftime+(2*C+3+1+Gtime+Ftime):=by
        unfold loopClock
        rw [Nat.add_mul,Nat.one_mul]
        omega
      rw [H]
      omega
end SharpSparseBases.Algorithm.Binary.AdaptiveScheduler
