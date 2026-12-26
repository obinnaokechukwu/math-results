module
public import SharpSparseBases.AlgorithmMachineRawSingletonOrder
public import SharpSparseBases.AlgorithmMachineGridRawClassProvisionEndpoint
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawSingleton
open Turing StackLinker CountedStackCompiler ConditionalTM2
open LocalOdometer
def positiveP (H W:ℕ):ℕ:=GridClassProvisionLink.trialP H W+11*W+5*(2*(H*W)+2*W+2)+20+
  10*(H*W)+W+17
def clockP (H W:ℕ):ℕ:=GridRawClassProvisionLink.rawClassPrepP H W+1+
  W^H*SingleMaskEnum.oneClock H W+W^H*(7*(H*W)+11)+W^H*positiveP H W+8
theorem clock_bound {H:ℕ} (r:Fin H→ℕ) (hr:∀i,0<r i) (W w:ℕ) (hU:∀i,r i≤W)
    (hw:w≤W) (requests:List Recount.Request) (residual:List Bool)
    (hreq:requests.length≤W) (hwire:(Recount.recountWire requests).length≤W) (hres:residual.length≤W):
    clock r W w requests residual≤clockP H W:=by
  let L:=(List.ofFn r).sum
  let C:=capacity (initialState r)
  have hL:L≤H*W:=by
    have H:=GridSiteClock.sum_bound (List.ofFn r) W (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hU i)
    simpa [L] using H
  have hC:C≤W^H:=by
    rw [show C=capacity (initialState r) from rfl,initial_capacity _ hr]
    have H:(List.ofFn r).prod≤W^(List.ofFn r).length:=by
      have gen (xs:List ℕ) (hx:∀x∈xs,x≤W):xs.prod≤W^xs.length:=by
        induction xs with
        | nil=>simp
        | cons x xs ih=>
          simp only [List.prod_cons,List.length_cons,pow_succ]
          exact (Nat.mul_le_mul (hx x (List.mem_cons_self ..)) (ih (fun y hy=>hx y (List.mem_cons_of_mem _ hy)))).trans_eq (Nat.mul_comm _ _)
      exact gen _ (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hU i)
    simpa using H
  have hprep:=GridRawClassProvisionLink.rawClassPrep_bound r W w hU hw
  have htr:=GridClassProvisionLink.trial_bound H W w L requests residual hw hL hreq hwire hres
  have hpos:SingletonPositive.price w L requests residual≤positiveP H W:=by
    unfold SingletonPositive.price CellClassify.clock positiveP
    omega
  have h1:=Nat.mul_le_mul_right (SingleMaskEnum.oneClock H W) hC
  have h2:=Nat.mul_le_mul hC (show 7*L+11≤7*(H*W)+11 by omega)
  have h3:=Nat.mul_le_mul hC hpos
  unfold clock SingletonGenerator.clock clockP
  change ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+3+
    (C*SingleMaskEnum.oneClock H W+C*(7*L+11)+C*SingletonPositive.price w L requests residual+8)≤_
  omega
end SharpSparseBases.Algorithm.Binary.RawSingleton
