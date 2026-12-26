module
public import SharpSparseBases.AlgorithmMachineSampleMainActual
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm SampleOuterLoop
theorem sample_copy_priceFrom_bound (d r P:ℕ) (hr:r≤P) (i:Fin (d+1)):
    LocalRouteCopy.priceFrom (fun _:Fin (d+1)=>(0:Fin 1)) i (fun _=>List.replicate r false)≤
      (d+1-i.val)*(2*P+4)+1:=by
  rw [LocalRouteCopy.priceFrom,List.length_replicate]
  split
  · rename_i hi
    have H:=sample_copy_priceFrom_bound d r P hr ⟨i.val+1,hi⟩
    change LocalRouteCopy.priceFrom (fun _:Fin (d+1)=>(0:Fin 1)) ⟨i.val+1,hi⟩ (fun _=>List.replicate r false)≤(d+1-(i.val+1))*(2*P+4)+1 at H
    have he:d+1-i.val=d+1-(i.val+1)+1:=by omega
    rw [he,Nat.add_mul]
    omega
  · have he:d+1-i.val=1:=by have:=i.isLt;omega
    rw [he];simp;omega
termination_by d+1-i.val
decreasing_by omega
theorem sample_copy_price_bound (d r P:ℕ) (hr:r≤P):
    SampleRawParams.copyPrice d r≤(d+1)*(2*P+4)+1:=by
  exact sample_copy_priceFrom_bound d r P hr 0
def sampleLoopP (d P Tg:ℕ):ℕ:=
    (2*P+3)+(P+2)+((d+1)*(2*P+4)+1)+d+2+
    (P+1)*P^d*LengthOdometerLoop.stageClock (d+1) (P+1)+2+
    (P+1)*P^d*(decodeP d P+(Tg+DecoderScratch d*(P+1)+3))+3
theorem sample_loop_bound (d C r P Tg:ℕ) (hC:C≤P) (hr:r≤P):
    (2*C+3)+(r+2)+SampleRawParams.copyPrice d r+d+2+
      (r+1)*r^d*LengthOdometerLoop.stageClock (d+1) (r+1)+2+
      (SampleParameterOrder.jobs d r).length*(decodeP d P+(Tg+DecoderScratch d*(P+1)+3))+3 ≤sampleLoopP d P Tg:=by
  have hcopy:=sample_copy_price_bound d r P hr
  have hp:=Nat.mul_le_mul (show r+1≤P+1 by omega) (Nat.pow_le_pow_left hr d)
  have hs:LengthOdometerLoop.stageClock (d+1) (r+1)≤LengthOdometerLoop.stageClock (d+1) (P+1):=by
    unfold LengthOdometerLoop.stageClock
    have h1:=Nat.mul_le_mul_left (d+1) (show 6*(r+1)+14≤6*(P+1)+14 by omega)
    have h2:=Nat.mul_le_mul_left (d+1) (show r+1+2≤P+1+2 by omega)
    omega
  have h1:=Nat.mul_le_mul hp hs
  have h2:=Nat.mul_le_mul_right (decodeP d P+(Tg+DecoderScratch d*(P+1)+3)) hp
  rw [SampleParameterOrder.jobs_length]
  unfold sampleLoopP
  omega
def sampleInputP (d S:ℕ):ℕ:=ambientBound d S+(ambientBound d S)^(d+1)+(2*upperWidth d S+1)+4*singletonAmbient d S
theorem sample_input_bound {d:ℕ} (rad:Fin (d+2)→ℕ) (w N A C:ℕ) (req:List Recount.Request)
    (res:List Bool) (L:ℕ)
    (hRad:∀i,rad i≤L) (hw:w≤L) (hA:A≤L) (hC:C≤L)
    (hReq:(Recount.recountWire req).length≤L) (hRes:res.length≤L):
    Bounded (initialOwners (d:=d) res (sampleStatic rad w N A C req)) L:=by
  intro k
  cases k with
  | params k=>cases k <;> simp_all [initialOwners]
  | decode k=>simp [initialOwners]
  | group k=>cases k with
    | source k=>
      cases k <;> simp_all [initialOwners,sampleStatic,bits_length]
      rename_i i;exact (hRad i).trans (Nat.le_succ _)
    | _=>simp [initialOwners,sampleStatic]
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
