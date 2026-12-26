module
public import SharpSparseBases.AlgorithmMachineTwoTemplateFields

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
theorem update_congr_at {A:Type} [DecidableEq A] (g g':A→List Bool) (i j:A) (v:List Bool)
    (h:g j=g' j):Function.update g i v j=Function.update g' i v j:=by
  by_cases e:j=i
  · subst j;rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne e,Function.update_of_ne e,h]

theorem rawJob_congr (g g':TwoSourceJob.Bank→List Bool) (j:TwoSourceJob.Bank) (h:g j=g' j):
    TwoTableJob.rawJob g j=TwoTableJob.rawJob g' j:=by
  exact update_congr_at _ _ _ _ _ (update_congr_at _ _ _ _ _ (update_congr_at _ _ _ _ _ h))

theorem factor_start_congr (w l l':ℕ) (j:TwoFactorRows.Bank) (h:j≠.ell):
    (TwoFactorRows.start w l (TwoFactorRows.rowsWire w []) [false]).stk j=
      (TwoFactorRows.start w l' (TwoFactorRows.rowsWire w []) [false]).stk j:=by
  cases j with
  | ell=>exact (h rfl).elim
  | child j=>rfl
  | raw | save | copyWork | recordWork | agg=>rfl

theorem writer_ready_some (fields:Fin 12→List Bool) (j:Fin 12):
    TwoJobPack.ready fields [] (some j)=Function.update fields 4 [] j:=rfl
theorem writer_ready_of_coords (F G:Fin 12→List Bool) (j:FieldPacketWriter.Bank)
    (hC:j≠some 0) (hQ:j≠some 6) (h:∀ i:Fin 12,i≠0→i≠6→F i=G i):
    TwoJobPack.ready F [] j=TwoJobPack.ready G [] j:=by
  cases j with
  | none=>rfl
  | some j=>
    rw [writer_ready_some,writer_ready_some]
    exact update_congr_at F G 4 j [] (h j (fun e=>hC (congrArg some e)) (fun e=>hQ (congrArg some e)))

theorem writer_ready_congr (b:Bool) (B V l l' k weight:ℕ) (j:FieldPacketWriter.Bank)
    (hC:j≠some 0) (hQ:j≠some 6):
    TwoJobPack.ready (TwoTableLoopSource.staticFields (N:=N) b B V l k weight) [] j=
      TwoJobPack.ready (TwoTableLoopSource.staticFields (N:=N) b B V l' k weight) [] j:=
  writer_ready_of_coords _ _ j hC hQ (static_field_equal b B V l l' k weight)

theorem pack_input_congr (b:Bool) (B V l l' k weight:ℕ) (j:TwoJobPack.Bank)
    (hE:j≠.core .ell) (hC:j≠.writer (some 0)) (hQ:j≠.writer (some 6)):
    (TwoJobPack.input (width N B) l [] (TwoTableLoopSource.staticFields (N:=N) b B V l k weight) []).stk j=
      (TwoJobPack.input (width N B) l' [] (TwoTableLoopSource.staticFields (N:=N) b B V l' k weight) []).stk j:=by
  cases j with
  | core j=>exact factor_start_congr _ _ _ _ (fun h=>hE (congrArg TwoJobPack.Bank.core h))
  | writer j=>
    exact writer_ready_congr b B V l l' k weight j
      (fun h=>hC (congrArg TwoJobPack.Bank.writer h)) (fun h=>hQ (congrArg TwoJobPack.Bank.writer h))

theorem ready_congr (b:Bool) (B V l l' k weight:ℕ) (j:TwoJobPack.Bank)
    (hE:j≠.core .ell) (hC:j≠.writer (some 0)) (hQ:j≠.writer (some 6)):
    TwoSourceJob.ready (width N B) l (TwoTableLoopSource.staticFields (N:=N) b B V l k weight) [] j=
      TwoSourceJob.ready (width N B) l' (TwoTableLoopSource.staticFields (N:=N) b B V l' k weight) [] j:=by
  exact update_congr_at _ _ _ _ _ (pack_input_congr b B V l l' k weight j hE hC hQ)
end SharpSparseBases.Algorithm.Binary.TwoTemplateLower
