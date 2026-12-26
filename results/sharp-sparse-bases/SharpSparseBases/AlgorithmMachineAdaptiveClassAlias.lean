module
public import SharpSparseBases.AlgorithmMachineAdaptiveLiteralInvariant
public import SharpSparseBases.AlgorithmMachineClassRawProjection
import Mathlib.Tactic
/-! Actual dynamic class-query aliases for the adaptive rational host.
Only the residual owner changes with the ping-pong side; source
incidence, width seeds, original radices/axes stay fixed. Class-only
scratch occupies disjoint generator banks. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker
variable {d:ℕ} {X:Type}
def classBase (e:ClassRawQuery.Bank (d+2)↪X) (k:ClassRawQuery.Bank (d+2)):Bank d X:=
  match ClassRawHandoff.ratSlot k with
  | .inl a=>.inl a | .inr b=>.inr (.inr (e b))
theorem classBase_inj (e:ClassRawQuery.Bank (d+2)↪X):Function.Injective (classBase e):=by
  intro a b h
  apply ClassRawHandoff.rat_inverse.injective
  unfold classBase at h
  cases ha:ClassRawHandoff.ratSlot a <;> cases hb:ClassRawHandoff.ratSlot b
  all_goals rw [ha,hb] at h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · exact congrArg Sum.inr (e.injective (Sum.inr.inj (Sum.inr.inj h)))
def classSlot (e:ClassRawQuery.Bank (d+2)↪X) (side:Bool) (k:ClassRawQuery.Bank (d+2)):Bank d X:=
  if side && decide (k=.static .residual) then roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank))
  else classBase e k
theorem classSlot_inj (e:ClassRawQuery.Bank (d+2)↪X) (side:Bool):Function.Injective (classSlot e side):=by
  cases side
  · exact fun a b h=>classBase_inj e h
  · intro a b h
    by_cases ha:a=.static .residual <;> by_cases hb:b=.static .residual
    · exact ha.trans hb.symm
    · simp [classSlot,ha,hb] at h
      change Sum.inr (Sum.inl (DynamicLoop.Bank.inner (.round .nextRemaining)))=classBase e b at h
      unfold classBase at h
      split at h <;> cases h
    · simp [classSlot,ha,hb] at h
      change classBase e a=Sum.inr (Sum.inl (DynamicLoop.Bank.inner (.round .nextRemaining))) at h
      unfold classBase at h
      split at h <;> cases h
    · exact classBase_inj e (by simpa [classSlot,ha,hb] using h)
def classLayout (d:ℕ) (e:ClassRawQuery.Bank (d+2)↪X) (side:Bool):Layout (ClassRawQuery.Alphabet (d+2)) (Alphabet d X):=
  ⟨⟨classSlot e side,classSlot_inj e side⟩,fun _=>Equiv.refl Bool⟩
theorem class_saved_disjoint (e:ClassRawQuery.Bank (d+2)↪X) (save:X)
    (hs:∀k,e k≠save) (side:Bool) (k:ClassRawQuery.Bank (d+2)):
    classSlot e side k≠.inr (.inr save):=by
  unfold classSlot
  split
  · exact residual_distinct _ _
  · unfold classBase;split
    · intro h;cases h
    · intro h;exact hs _ (Sum.inr.inj (Sum.inr.inj h))

open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem class_dynamic_project (e:ClassRawQuery.Bank (d+2)↪X) (save:X) (side:Bool)
    (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (u target:ℕ) (current:Box (R:=R) (N:=N) (Z:=Z)) (r:Finset (Fin C)) (s:Bank d X→List Bool)
    (hs:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder (R:=R) (N:=N) order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r s)
    (hScratch:∀k,ClassRawHandoff.ratSlot (d:=d) k=.inr k→
      s (.inr (.inr (e k)))=ClassRawHandoff.freshTarget target k):
    project (classLayout d e side) s=(ClassRawQuery.input (ClassRawHandoff.reversed (axisSizes R N order)) (2*u+1) target
      (reqs order (ThinScan.sourceRetained inc)) (Bitmap.mask r)).stk:=by
  let static:=TrialEvaluate.staticWords (2*u+1) (common fr) (RawRationalCosts.values (axisSizes R N order) fr)
    (reqs order (ThinScan.sourceRetained inc)) (Bitmap.mask r)
  obtain ⟨_,_,_,hAxis,hRad,hUnit,_,_⟩:=hs.1
  have hStat (f:TrialEvaluate.Field) (hf:f≠.residual):
      s (roundSlot (.inner (.list (.child (.static f)))))=static f:=by
    have H:=congrFun hs.2.2 (.inner (.list (.child (.static f))))
    change List.map id _=DynamicRound.base _ _ _ _ (DynamicLoop.swap side (.list (.child (.static f)))) at H
    rw [List.map_id] at H
    have he:DynamicLoop.swap side (.list (.child (.static f)))=.list (.child (.static f)):=by
      cases side <;> cases f <;> first | rfl | exact False.elim (hf rfl)
    rw [he] at H
    exact H
  have hRes:s (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask r:=by
    have H:=congrFun hs.2.2 (.inner (DynamicLoop.swap side DynamicRound.residualBank))
    change List.map id _=DynamicRound.base _ _ _ _ (DynamicLoop.swap side (DynamicLoop.swap side DynamicRound.residualBank)) at H
    rw [List.map_id,DynamicLoop.swap_inv] at H
    exact H
  funext k;change List.map id _=_;rw [List.map_id]
  cases k with
  | axis i=>cases side <;> exact hAxis i.rev
  | radix i=>cases side <;> exact hRad i.rev
  | unit=>cases side <;> exact hUnit
  | static f=>
    cases f with
    | incidence=>cases side <;> exact hStat .incidence (by decide)
    | zeroNum=>cases side <;> exact hStat .zeroNum (by decide)
    | zeroCount=>cases side <;> exact hStat .zeroCount (by decide)
    | residual=>cases side <;> exact hRes
    | D=>cases side <;> exact hScratch (.static .D) rfl
    | weights=>cases side <;> exact hScratch (.static .weights) rfl
  | target=>cases side <;> exact hScratch .target rfl
  | saved=>cases side <;> exact hScratch .saved rfl
  | rev=>cases side <;> exact hScratch .rev rfl
  | prep b=>cases side <;> exact hScratch (.prep b) rfl
  | child b=>cases side <;> exact hScratch (.child b) rfl
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
