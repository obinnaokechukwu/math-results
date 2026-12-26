module
public import SharpSparseBases.AlgorithmMachinePivotDecisionRun
public import SharpSparseBases.AlgorithmMachineFiniteFanout
import Mathlib.Tactic
/-! Physical initialisation of every constant template from three retained
sources. No precomputed count, score or power is installed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotDecisionSetup
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open PivotDecisionLayout
def covZero (a:Bool):PivotDecisionLayout.Bank:=.cover a (.cover (.child (.cover .zero)))
def covSeed (a:Bool):PivotDecisionLayout.Bank:=.cover a (.cover .seed)
def powerSeed (a:Bool):PivotDecisionLayout.Bank:=.cover a (.power (.miss (.prod (.inl .multiplier))))
def covCount (a:Bool):PivotDecisionLayout.Bank:=.cover a (.cover .remaining)
def slots:Fin 12→PivotDecisionLayout.Bank:=
  ![.length,.cov false,.cov true,.cost (.inl .zero),covZero false,covZero true,
    covSeed false,covSeed true,powerSeed false,powerSeed true,covCount false,covCount true]
theorem slots_inj:Function.Injective slots:=by decide
def route:Fin 12→Fin 3:=![0,0,0,0,0,0,1,1,1,1,2,2]
def templates (w C:ℕ):Fin 3→List Bool:=![bits w 0,(bits w 1).reverse,List.replicate C true]
def skeleton {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):Store
  | .queue=>TrialList.queueWire ((M::ms).map Bitmap.mask)
  | .quota=>bits w s | .minus=>bits w (s-1)
  | .oldU=>Bitmap.mask U | .cost (.inl .base)=>bits w B | .cost (.inl .weight)=>bits w W
  | _=>[]
theorem skeleton_empty {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):
    ∀j,skeleton M ms U w s B W (slots j)=[]:=by
  intro j;fin_cases j <;> rfl
theorem template_at {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):
    ∀j,rawFrame M ms U w s B W (slots j)=templates w C (route j):=by
  intro j;fin_cases j <;> rfl
theorem template_frame {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ)
    (k:PivotDecisionLayout.Bank) (hk:∀j,k≠slots j):
    rawFrame M ms U w s B W k=skeleton M ms U w s B W k:=by
  cases k with
  | length=>exact (hk 0 rfl).elim
  | cov a=>
    cases a
    · exact (hk 1 rfl).elim
    · exact (hk 2 rfl).elim
  | cost b=>
    cases b with
    | inl b=>cases b <;> first | rfl | exact (hk 3 rfl).elim
    | inr b=>simp [rawFrame,skeleton,PivotCostOperands.owners]
  | cover a b=>
    have hz:PivotDecisionLayout.Bank.cover a b≠covZero a:=by cases a <;> first | exact hk 4 | exact hk 5
    have hs:PivotDecisionLayout.Bank.cover a b≠covSeed a:=by cases a <;> first | exact hk 6 | exact hk 7
    have hp:PivotDecisionLayout.Bank.cover a b≠powerSeed a:=by cases a <;> first | exact hk 8 | exact hk 9
    have hc:PivotDecisionLayout.Bank.cover a b≠covCount a:=by cases a <;> first | exact hk 10 | exact hk 11
    by_cases hslot:coverSlot a b=PivotDecisionLayout.Bank.cover a b
    · simp only [rawFrame,hslot,ite_true,skeleton]
      have hbz:b≠.cover (.child (.cover .zero)):=fun h=>hz (congrArg (PivotDecisionLayout.Bank.cover a) h)
      have hbs:b≠.cover .seed:=fun h=>hs (congrArg (PivotDecisionLayout.Bank.cover a) h)
      have hbp:b≠.power (.miss (.prod (.inl .multiplier))):=fun h=>hp (congrArg (PivotDecisionLayout.Bank.cover a) h)
      have hbc:b≠.cover .remaining:=fun h=>hc (congrArg (PivotDecisionLayout.Bank.cover a) h)
      have hq:b≠coverQueue:=by intro h;subst b;cases a <;> cases hslot
      have hquota:b≠coverQuota:=by intro h;subst b;cases a <;> cases hslot
      have hminus:b≠coverMinus:=by intro h;subst b;cases a <;> cases hslot
      have hU:b≠coverU:=by intro h;subst b;cases a <;> cases hslot
      have hval:b≠coverValue:=by intro h;subst b;cases a <;> cases hslot
      cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      all_goals cases b with
      | power b=>
        cases b with
        | original=>exact (hq rfl).elim
        | target b=>cases b with | parse b=>cases b <;> rfl | flags=>rfl
        | miss b=>cases b with
          | wire b=>cases b with
            | word v=>cases v <;> first | exact (hquota rfl).elim | exact (hminus rfl).elim
            | _=>rfl
          | prod b=>cases b with
            | inl b=>cases b <;> first | rfl | exact (hbp rfl).elim
            | inr b=>cases b <;> rfl
        | _=>rfl
      | cover b=>
        cases b with
        | seed=>exact (hbs rfl).elim
        | remaining=>exact (hbc rfl).elim
        | child b=>cases b with
          | miss b=>cases b with
            | original=>rfl
            | target b=>cases b with | lookup b=>cases b <;> rfl | _=>rfl
            | miss b=>cases b with
              | wire b=>cases b with | word v=>cases v <;> rfl | _=>rfl
              | prod b=>cases b with | inl b=>cases b <;> rfl | inr b=>cases b <;> rfl
            | _=>rfl
          | cover b=>cases b with
            | zero=>exact (hbz rfl).elim
            | power=>rfl
            | read b=>cases b <;> first | rfl | exact (hU rfl).elim
            | step b=>cases b with
              | total=>exact (hval rfl).elim
              | sub b=>cases b <;> rfl
              | add b=>cases b <;> rfl
              | _=>rfl
            | _=>rfl
        | _=>rfl
    · simp [rawFrame,hslot,skeleton]
  | _=>rfl
abbrev Bank:=FiniteFanout.Bank PivotDecisionLayout.Bank 3
abbrev Phase:=FiniteFanout.Phase 12
abbrev Alphabet:=@FiniteFanout.Alphabet PivotDecisionLayout.Bank 3
abbrev machine:=FiniteFanout.machine slots slots_inj route
def price (w C:ℕ):ℕ:=LocalRouteCopy.priceFrom route 0 (templates w C)
theorem encoded_setup {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):
    Ticks (TM2.step machine) (price w C+1)
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase 12))) none (skeleton M ms U w s B W) (templates w C))
      (FiniteFanout.cfg none none (rawFrame M ms U w s B W) (templates w C)):=by
  obtain ⟨z,hz,hl,hv,hD,hF,hS,hW⟩:=FiniteFanout.encoded_active slots slots_inj route (skeleton M ms U w s B W) (templates w C)
    (by decide) (skeleton_empty M ms U w s B W)
  rcases z with ⟨q,v,z⟩
  change q=some .done at hl;change v=none at hv;subst q;subst v
  have he:z=FiniteFanout.owners (rawFrame M ms U w s B W) (templates w C):=by
    funext k;cases k with
    | child k=>
      by_cases h:∃ j,k=slots j
      · obtain ⟨j,rfl⟩:=h
        exact (hD j).trans (template_at M ms U w s B W j).symm
      · exact (hF k (fun j hj=>h ⟨j,hj⟩)).trans (template_frame M ms U w s B W k (fun j hj=>h ⟨j,hj⟩)).symm
    | source j=>exact hS j
    | work=>exact hW
  have hhalt:TM2.step machine (FiniteFanout.cfg (some .done) none (rawFrame M ms U w s B W) (templates w C))=
    some (FiniteFanout.cfg none none (rawFrame M ms U w s B W) (templates w C)):=rfl
  rw [he] at hz
  exact ticks_join hz (ticks_one hhalt)
end SharpSparseBases.Algorithm.Binary.PivotDecisionSetup
