module
public import SharpSparseBases.AlgorithmMachineAdaptiveSingletonRun
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawSingleton
open Turing CountedStackCompiler ConditionalTM2
variable {h:ℕ}
def parked (r:Fin h→ℕ) (w:ℕ) (req:List Recount.Request) (residual out:List Bool):Bank h→List Bool:=
  Function.update (input r w req residual).stk (queueKey h) out
theorem kept_shape (r:Fin h→ℕ) (w:ℕ) (req:List Recount.Request) (residual out:List Bool)
    (s:Bank h→List Bool)
    (ho:s (queueKey h)=out)
    (ha:∀i,s (.raw (.axis i))=List.replicate (r i) true)
    (hr:∀i,s (.raw (.radix i))=List.replicate (r i-1) false)
    (hu:s (.raw .unit)=bits w 1)
    (hs:∀f,s (.raw (.static f))=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) req residual f):
    (fun k=>if keep k then s k else [])=parked r w req residual out:=by
  funext k
  cases k with
  | gen k=>cases k with
    | gen k=>rfl
    | rev k=>rfl
    | scan k=>cases k with
      | out=>exact ho
      | _=>rfl
  | raw k=>cases k with
    | axis i=>exact ha i
    | radix i=>exact hr i
    | unit=>exact hu
    | static f=>cases f <;> first | exact hs _ | rfl
    | _=>rfl
theorem actual_rearm (r:Fin h→ℕ) (w:ℕ) (req:List Recount.Request) (residual out:List Bool)
    (s:Bank h→List Bool) (t L:ℕ)
    (run:Ticks (TM2.step machine) t (input r w req residual) ⟨none,some false,s⟩)
    (hL:Bounded (input r w req residual).stk L)
    (ho:s (queueKey h)=out)
    (ha:∀i,s (.raw (.axis i))=List.replicate (r i) true)
    (hr:∀i,s (.raw (.radix i))=List.replicate (r i-1) false)
    (hu:s (.raw .unit)=bits w 1)
    (hs:∀f,s (.raw (.static f))=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) req residual f):
    let slots:=FiniteDrain.scratchSlots (keep (h:=h))
    ∃n≤Fintype.card (Bank h)*(L+t*4+1)+1,
      Ticks (TM2.step (FiniteDrain.machine slots)) n
        (FiniteDrain.cfg (some (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch (keep (h:=h)))))) (some false) s)
        (FiniteDrain.cfg none none (parked r w req residual out)):=by
  intro slots
  obtain ⟨n,hn,z,hRun,hhalt,hreg,hshape⟩:=rearm_after (input r w req residual) ⟨none,some false,s⟩ t L run hL
  have hstack:z.stk=parked r w req residual out:=by
    exact (funext hshape).trans (kept_shape r w req residual out s ho ha hr hu hs)
  have he:z=FiniteDrain.cfg none none (parked r w req residual out):=by
    cases z
    simp only [FiniteDrain.cfg] at *
    congr
  rw [he] at hRun
  exact ⟨n,hn,hRun⟩
end SharpSparseBases.Algorithm.Binary.RawSingleton
