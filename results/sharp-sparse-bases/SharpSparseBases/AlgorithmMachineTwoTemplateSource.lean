module
public import SharpSparseBases.AlgorithmMachineTwoTemplateReady

/-! Exact source frame sensitivity to the future-draw count. For each
of the two branches only three literal static words change: unary ell,
unary first cap, binary first query degree. The retained selected
prefix is a distinct owner already committed by PrefixSelect. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTemplateLower
set_option synthInstance.maxSize 10000
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateCycle TwoCandidateStatic TwoCountJobs
variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem job_input_generic (b:Bool) (w l l':ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r)
    (F G:Fin 12→List Bool) (j:TwoSourceJob.Bank)
    (h:∀ q:TwoJobPack.Bank,j=.inr q→TwoSourceJob.ready w l F [] q=TwoSourceJob.ready w l' G [] q):
    (TwoSourceJob.input b w l pre x y c F []).stk j=
      (TwoSourceJob.input b w l' pre x y c G []).stk j:=by
  cases j with
  | inl j=>rfl
  | inr j=>exact h j rfl

theorem job_input_congr (b:Bool) (B V l l' k weight:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r)
    (j:TwoSourceJob.Bank) (hE:j≠.inr (.core .ell)) (hC:j≠.inr (.writer (some 0))) (hQ:j≠.inr (.writer (some 6))):
    (TwoSourceJob.input b (width N B) l pre x y c (TwoTableLoopSource.staticFields (N:=N) b B V l k weight) []).stk j=
      (TwoSourceJob.input b (width N B) l' pre x y c (TwoTableLoopSource.staticFields (N:=N) b B V l' k weight) []).stk j:=by
  apply job_input_generic
  intro q e
  exact ready_congr b B V l l' k weight q
    (fun f=>hE (e.trans (congrArg Sum.inr f))) (fun f=>hC (e.trans (congrArg Sum.inr f))) (fun f=>hQ (e.trans (congrArg Sum.inr f)))

theorem source_generic (b:Bool) (w l l':ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (F G:Fin 12→List Bool) (j:TwoTableJob.Bank)
    (h:∀ q:TwoSourceJob.Bank,j=.job q→
      (TwoSourceJob.input b w l pre (TwoTableJob.row T ⟨0,hR⟩) (TwoTableJob.row T ⟨0,hR⟩) ⟨0,hr⟩ F []).stk q=
      (TwoSourceJob.input b w l' pre (TwoTableJob.row T ⟨0,hR⟩) (TwoTableJob.row T ⟨0,hR⟩) ⟨0,hr⟩ G []).stk q):
    (TwoTableJob.source b w l T pre ⟨0,hR⟩ ⟨0,hR⟩ ⟨0,hr⟩ F []).stk j=
      (TwoTableJob.source b w l' T pre ⟨0,hR⟩ ⟨0,hR⟩ ⟨0,hr⟩ G []).stk j:=by
  cases j with
  | table | «prefix» | saved | other | work=>rfl
  | index side=>cases side <;> cases b <;> rfl
  | job j=>exact rawJob_congr _ _ j (h j rfl)

theorem source_equal (b:Bool) (B V l l' k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (j:TwoTableJob.Bank) (hE:j≠qEll) (hC:j≠qCap) (hQ:j≠qQuery):
    (TwoTableJob.source b (width N B) l T pre ⟨0,hR⟩ ⟨0,hR⟩ ⟨0,hr⟩
        (TwoTableLoopSource.staticFields (N:=N) b B V l k weight) []).stk j=
      (TwoTableJob.source b (width N B) l' T pre ⟨0,hR⟩ ⟨0,hR⟩ ⟨0,hr⟩
        (TwoTableLoopSource.staticFields (N:=N) b B V l' k weight) []).stk j:=by
  apply source_generic
  intro q e
  exact job_input_congr b B V l l' k weight pre _ _ _ q
    (fun f=>hE (e.trans (congrArg TwoTableJob.Bank.job f)))
    (fun f=>hC (e.trans (congrArg TwoTableJob.Bank.job f)))
    (fun f=>hQ (e.trans (congrArg TwoTableJob.Bank.job f)))

end SharpSparseBases.Algorithm.Binary.TwoTemplateLower
