module
public import SharpSparseBases.AlgorithmMachineClassRawFullFrame
public import SharpSparseBases.AlgorithmMachineClassRawTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassRawQuery
open Turing CountedStackCompiler ConditionalTM2
variable {h:ℕ}
theorem encoded_query_rearm (r:Fin h→ℕ) (hr:∀i,0<r i) (U w target:ℕ) (hU:∀i,r i≤U) (hh:0<h)
    (requests:List Recount.Request) (residual:List Bool)
    (ha:∀q∈requests,∀c∈q,∀i∈c,i<(List.ofFn r).sum) (hres:requests.length=residual.length)
    (hw:0<w) (hc:residual.length<2^w):
    let slots:=FiniteDrain.scratchSlots (keep (h:=h))
    ∃ n≤price r U w target requests residual,∃ s,
      Ticks (TM2.step machine) n (input r w target requests residual) ⟨none,some false,s⟩ ∧
      s (denseKey h)=ClassDense.denseTable r residual requests target ∧
      ∃ t≤Fintype.card (Bank h)*(inputSize U w target requests residual+n*4+1)+1,
      Ticks (TM2.step (FiniteDrain.machine slots)) t
        (FiniteDrain.cfg (some (FiniteDrain.start (Fintype.card (FiniteDrain.Scratch (keep (h:=h)))))) (some false) s)
        (FiniteDrain.cfg none none (owners r w target requests residual)):=by
  intro slots
  obtain ⟨n,hn,s,hT,hDense,hRad,hSizes,hStatic,hTarget,hUnit⟩:=
    encoded_query_full_frame r hr U w target hU hh requests residual ha hres hw hc
  have hb:=input_bound r U w target hU requests residual
  obtain ⟨t,ht,z,hDrain,hl,hv,hKeep⟩:=rearm_after (input r w target requests residual) ⟨none,some false,s⟩ n
    (inputSize U w target requests residual) hT hb
  have he:z.stk=owners r w target requests residual:=by
    funext k
    rw [hKeep]
    cases k with
    | axis i=>exact hSizes i
    | radix i=>exact hRad i
    | unit=>exact hUnit
    | target=>exact hTarget
    | static f=>cases f <;> first | exact hStatic _ | rfl
    | _=>rfl
  have hz:z=FiniteDrain.cfg none none (owners r w target requests residual):=by
    cases z
    simp [FiniteDrain.cfg] at hl hv he ⊢
    exact ⟨hl,hv,he⟩
  rw [hz] at hDrain
  exact ⟨n,hn,s,hT,hDense,t,ht,hDrain⟩
end SharpSparseBases.Algorithm.Binary.ClassRawQuery
