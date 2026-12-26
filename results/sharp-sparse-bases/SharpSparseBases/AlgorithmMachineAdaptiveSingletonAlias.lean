module
public import SharpSparseBases.AlgorithmMachineSingletonTape
public import SharpSparseBases.AlgorithmMachineAdaptiveClassAlias
import Mathlib.Tactic
/-! Physical singleton raw setup reuses the exact dynamic class alias;
only actual singleton scratch gets its own disjoint generator banks. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker
variable {d:ℕ} {X:Type}
def singletonSlot (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (side:Bool):RawSingleton.Bank (d+2)→Bank d X
  | .raw k=>classSlot e side k
  | .gen k=>.inr (.inr (g k))
theorem singletonSlot_inj (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (hd:∀a b,e a≠g b) (side:Bool):Function.Injective (singletonSlot e g side):=by
  intro a b h;cases a with
  | raw a=>cases b with
    | raw b=>exact congrArg RawSingleton.Bank.raw (classSlot_inj e side h)
    | gen b=>
      change classSlot e side a=.inr (.inr (g b)) at h
      unfold classSlot at h
      split at h
      · exact False.elim (residual_distinct _ _ h)
      · unfold classBase at h;split at h
        · cases h
        · exact False.elim (hd _ _ (Sum.inr.inj (Sum.inr.inj h)))
  | gen a=>cases b with
    | raw b=>
      symm at h
      change classSlot e side b=.inr (.inr (g a)) at h
      unfold classSlot at h
      split at h
      · exact False.elim (residual_distinct _ _ h)
      · unfold classBase at h;split at h
        · cases h
        · exact False.elim (hd _ _ (Sum.inr.inj (Sum.inr.inj h)))
    | gen b=>exact congrArg RawSingleton.Bank.gen (g.injective (Sum.inr.inj (Sum.inr.inj h)))
def singletonLayout (d:ℕ) (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (hd:∀a b,e a≠g b) (side:Bool):Layout (RawSingleton.Alphabet (d+2)) (Alphabet d X):=
  ⟨⟨singletonSlot e g side,singletonSlot_inj e g hd side⟩,fun _=>Equiv.refl Bool⟩
theorem singleton_saved_disjoint (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (save:X) (he:∀k,e k≠save) (hg:∀k,g k≠save) (side:Bool) (k:RawSingleton.Bank (d+2)):
    singletonSlot e g side k≠.inr (.inr save):=by
  cases k with
  | raw k=>exact class_saved_disjoint e save he side k
  | gen k=>intro h;exact hg k (Sum.inr.inj (Sum.inr.inj h))
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem singleton_dynamic_project (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (hd:∀a b,e a≠g b) (save:X) (side:Bool)
    (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (u:ℕ) (current:Box (R:=R) (N:=N) (Z:=Z)) (r:Finset (Fin C)) (s:Bank d X→List Bool)
    (hs:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder (R:=R) (N:=N) order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r s)
    (hScratch:∀k,ClassRawHandoff.ratSlot (d:=d) k=.inr k→s (.inr (.inr (e k)))=[])
    (hGen:∀k,s (.inr (.inr (g k)))=[]):
    project (singletonLayout d e g hd side) s=(RawSingleton.input
      (ClassRawHandoff.reversed (axisSizes R N order)) (2*u+1)
      (reqs order (ThinScan.sourceRetained inc)) (Bitmap.mask r)).stk:=by
  have H:=class_dynamic_project e save side order inc fr u 0 current r s hs
    (by intro k hk;rw [hScratch k hk];cases k <;> rfl)
  funext k;cases k with
  | gen k=>change List.map id _=_;rw [List.map_id];exact hGen k
  | raw k=>
    have h:=congrFun H k
    change List.map id _=_ at h;rw [List.map_id] at h
    change List.map id _=_;rw [List.map_id]
    change s (classSlot e side k)=_
    change s (classSlot e side k)=_ at h
    rw [h]
    cases k <;> rfl
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
