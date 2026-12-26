module
public import SharpSparseBases.AlgorithmMachineSampleClassGuard
public import SharpSparseBases.AlgorithmMachineGridRawClassUnit
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleClassGuard
open Turing StackLinker CountedStackCompiler ConditionalTM2 SharpSparseBases.Algorithm
variable {d:ℕ}
theorem encoded_query_guard_unit (rad:Fin (d+2)→ℕ) (hr:∀i,0<rad i) (U w v:ℕ)
    (hU:∀i,rad i≤U) (req:List Recount.Request) (res:List Bool)
    (ha:∀q∈req,∀c∈q,∀i ∈ c,i<(List.ofFn rad).sum) (hres:req.length=res.length)
    (hw:0<w) (hc:res.length<2^w):
    let F:=ClassDense.denseTable rad res req v
    ∃n≤ClassRawStatic.price rad w+ClassRawQuery.copyPrice rad 0+1+
      ClassDense.clock (d+2) U (List.ofFn rad).sum (LocalOdometer.capacity (LocalOdometer.initialState rad)) w v req res+1+
      2*F.length+4,∃z,Ticks (TM2.step machine) n (input rad w v req res) ⟨none,some (F.any id),z⟩ ∧
      z (denseKey d)=F ∧ (∀i,z (.cls (.radix i))=List.replicate (rad i-1) false) ∧
      (∀i,z (.cls (.axis i))=List.replicate (rad i) true) ∧
      (∀f,z (.cls (.static f))=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn rad).sum) req res f) ∧
      z (.cls .target)=LevelMatch.tok v ∧ z (.cls .unit)=bits w 1:=by
  intro F
  obtain ⟨n,hn,a,hA,hOut,hRad,hAxis,hStatic,hTarget,hUnit⟩:=ClassRawQuery.encoded_query_unit rad hr U w v hU (by omega) req res ha hres hw hc
  obtain ⟨s,hS,hSP,hSF⟩:=halt_to_next (classLayout d) Phase.cls (fun _=>.scan (.scan false))
    ClassRawQuery.machine machine (fun _=>rfl) hA (b:=input rad w v req res) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have hs:s (denseKey d)=F:=by
    have H:=congrFun hSP (ClassRawQuery.denseKey (d+2));change List.map id _=_ at H;rw [List.map_id,hOut] at H;exact H
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (scanLayout d) Phase.scan (fun _=>.done)
    WordNonzero.machine machine (fun _=>rfl) (WordNonzero.encoded F (some false))
    (b:=⟨some (.scan (.scan false)),some false,s⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];cases k with
      | word=>exact hs
      | saved=>exact hSF _ (by intro k e;cases e)⟩
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,some (F.any id),z⟩:Cfg d)
    ⟨none,some (F.any id),z⟩:=ticks_one rfl
  refine ⟨_,?_,z,ticks_join (ticks_join hS hZ) hStop,?_,?_,?_,?_,?_,?_⟩
  · omega
  · have H:=congrFun hZP .word;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  · intro i
    have H:=congrFun hSP (.radix i);change List.map id _=_ at H;rw [List.map_id,hRad] at H
    exact (hZF _ (by intro k e;cases k <;> cases e)).trans H
  · intro i
    have H:=congrFun hSP (.axis i);change List.map id _=_ at H;rw [List.map_id,hAxis] at H
    exact (hZF _ (by intro k e;cases k <;> cases e)).trans H
  · intro f
    have H:=congrFun hSP (.static f);change List.map id _=_ at H;rw [List.map_id,hStatic] at H
    exact (hZF _ (by intro k e;cases k <;> cases e)).trans H
  · have H:=congrFun hSP .target;change List.map id _=_ at H;rw [List.map_id,hTarget] at H
    exact (hZF _ (by intro k e;cases k <;> cases e)).trans H
  · have H:=congrFun hSP .unit;change List.map id _=_ at H;rw [List.map_id,hUnit] at H
    exact (hZF _ (by intro k e;cases k <;> cases e)).trans H
end SharpSparseBases.Algorithm.Binary.SampleClassGuard
