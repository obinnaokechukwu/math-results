module
public import SharpSparseBases.AlgorithmMachineTwoTemplateSource

/-! Exact finite word routing plan for a literal H2 raw score job
static frame. The original table and the selected prefix/row owners
are separate from arithmetic templates; no score or job result is
encoded as a static frame word. The plan is independent of runtime
dimensions, except which of the two fixed branches is active. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFramePlanCore
open TwoCountJobs
open TwoCandidateCycle (CBank)
set_option synthInstance.maxSize 10000
set_option maxRecDepth 8000
set_option maxHeartbeats 200000
inductive Word | empty | falseOne | zeroN | zeroW | oneW | revOneW | ell | field (i:Fin 12)
  | table | prefix | row (side:Bool) deriving DecidableEq,Fintype
def value (N w l:ℕ) (fields:Fin 12→List Bool) (table pre row0 row1:List Bool):Word→List Bool
  | .empty=>[] | .falseOne=>[false] | .zeroN=>List.replicate N false
  | .zeroW=>bits w 0 | .oneW=>bits w 1 | .revOneW=>(bits w 1).reverse
  | .ell=>List.replicate l true | .field i=>fields i
  | .table=>table | .prefix=>pre | .row false=>row0 | .row true=>row1
def maskPlan (side:Bool) (j:TwoRowMasks.Bank):Word:=
  match j with
  | .rank .row=>.row side
  | .any (.set .mask) | .target=>.zeroN
  | _=>.empty
def columnPlan:TwoColumnRows.Bank→Word
  | .count .template=>.zeroW
  | .out=>.falseOne
  | _=>.empty
def sourceRowPlan (pair:Bool):TwoSourceRow.Bank→Word
  | .inl .prefixWire=>.prefix
  | .inl (.set .table)=>.zeroN
  | .inl _=>.empty
  | .inr (.inl (side,j))=>if side && !pair then .empty else maskPlan side j
  | .inr (.inr j)=>columnPlan j
def factorChildPlan:TwoFactorLoop.Bank→Word
  | .inl (.block (.inr (.inr (.inl .zero))))=>.zeroW
  | .inl (.block (.inr (.inr (.inl .one))))=>.oneW
  | .inl .seed=>.revOneW
  | .inl .terminator=>.falseOne
  | _=>.empty
def packPlan:TwoJobPack.Bank→Word
  | .core (.child j)=>factorChildPlan j
  | .core .ell=>.ell
  | .core .agg=>.falseOne
  | .writer (some i)=>if i=4 then .empty else .field i
  | _=>.empty
def sourcePlan (pair:Bool):TwoSourceJob.Bank→Word
  | .inl j=>sourceRowPlan pair j
  | .inr j=>packPlan j
def rawPlan (pair:Bool) (j:TwoSourceJob.Bank):Word:=
  if j=TwoTableJob.jobPrefix ∨ j=TwoTableJob.jobRow false ∨ j=TwoTableJob.jobRow true then .empty else sourcePlan pair j
def tablePlan (pair:Bool):TwoTableJob.Bank→Word
  | .table=>.table | .prefix=>.prefix | .job j=>rawPlan pair j | _=>.empty

variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem zero_hist (N:ℕ):HistogramBump.wire (List.replicate N 0)=List.replicate N false:=by
  induction N with
  | zero=>rfl
  | succ N ih=>
    change false::HistogramBump.wire (List.replicate N 0)=List.replicate (N+1) false
    rw [ih,List.replicate_succ]

theorem factorChild_exact (w:ℕ) (j:TwoFactorLoop.Bank) (N l:ℕ) (fields:Fin 12→List Bool) (table pre row0 row1:List Bool):
    TwoFactorRows.childState w [] [] [] [] [] j=value N w l fields table pre row0 row1 (factorChildPlan j):=by
  cases j with
  | inr j=>rfl
  | inl j=>cases j with
    | block j=>cases j with
      | inl j=>rfl
      | inr j=>cases j with
        | inl j=>cases j <;> rfl
        | inr j=>cases j with
          | inl j=>cases j <;> rfl
          | inr j=>rfl
    | _=>rfl

theorem pack_exact (j:TwoJobPack.Bank) (N w l:ℕ) (fields:Fin 12→List Bool) (table pre row0 row1:List Bool):
    TwoSourceJob.ready w l fields [] j=value N w l fields table pre row0 row1 (packPlan j):=by
  unfold TwoSourceJob.ready
  by_cases h:j=TwoSourceJob.packRaw
  · subst j;rw [Function.update_self];rfl
  · rw [Function.update_of_ne h]
    cases j with
    | core j=>cases j with
      | child j=>exact factorChild_exact w j N l fields table pre row0 row1
      | raw=>exact (h rfl).elim
      | _=>rfl
    | writer j=>cases j with
      | none=>rfl
      | some j=>
        by_cases e:j=4
        · subst j;rfl
        · rw [packPlan,ite_eq_right e]
          exact Function.update_of_ne e _ _

theorem rawJob_other (g:TwoSourceJob.Bank→List Bool) (j:TwoSourceJob.Bank)
    (h0:j≠TwoTableJob.jobPrefix) (h1:j≠TwoTableJob.jobRow false) (h2:j≠TwoTableJob.jobRow true):
    TwoTableJob.rawJob g j=g j:=by
  unfold TwoTableJob.rawJob TwoTableJob.emptyRows
  rw [Function.update_of_ne h0,Function.update_of_ne h2,Function.update_of_ne h1]

theorem sourceRow_exact (pair:Bool) (N w l:ℕ) (fields:Fin 12→List Bool) (table pre row0 row1:List Bool)
    (v:Fin p→Fin N) (x y:Fin r→Fin N) (hr:0<r)
    (hpre:pre=PrefixRankAppend.wire (TwoColumnSource.ranks v))
    (hx:row0=PrefixRankAppend.wire (TwoColumnSource.ranks x))
    (hy:row1=PrefixRankAppend.wire (TwoColumnSource.ranks y))
    (j:TwoSourceRow.Bank):
    (TwoSourceRow.sourceInput pair w v x y ⟨0,hr⟩).stk j=
      value N w l fields table pre row0 row1 (sourceRowPlan pair j):=by
  cases j with
  | inl j=>cases j with
    | prefixWire=>exact hpre.symm
    | set j=>cases j with
      | table=>exact zero_hist N
      | _=>rfl
  | inr q=>cases q with
    | inl q=>
      rcases q with ⟨b,j⟩
      subst pre row0 row1
      cases pair <;> cases b <;> cases j with
      | rank j=>cases j <;> rfl
      | any j=>cases j with
        | prefixWire=>rfl
        | set j=>cases j <;> rfl
      | _=>rfl
    | inr j=>cases j with
      | count j=>cases j <;> first | rfl | (rename_i j;cases j <;> rfl)
      | kind j=>cases pair <;> cases j <;> rfl
      | emit j=>cases j <;> rfl
      | out=>rfl

theorem rows_irrel (N w l:ℕ) (fields:Fin 12→List Bool) (table pre a b:List Bool) (q:Word)
    (hX:q≠.row false) (hY:q≠.row true):
    value N w l fields table pre a b q=value N w l fields table pre [] [] q:=by
  cases q with
  | row k=>
    cases k
    · exact (hX rfl).elim
    · exact (hY rfl).elim
  | _=>rfl

theorem job_exact (pair:Bool) (w l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (fields:Fin 12→List Bool) (j:TwoTableJob.Bank):
    (TwoTableJob.source pair w l T pre ⟨0,hR⟩ ⟨0,hR⟩ ⟨0,hr⟩ fields []).stk j=
      value N w l fields (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (TwoTableJob.prefixWire pre)
        [] [] (tablePlan pair j):=by
  cases j with
  | table | «prefix» | saved | other | work=>rfl
  | index b=>cases pair <;> cases b <;> rfl
  | job j=>
    let x:=TwoTableJob.row T ⟨0,hR⟩
    let g:=(TwoSourceJob.input pair w l pre x x ⟨0,hr⟩ fields []).stk
    change TwoTableJob.rawJob g j=value N w l fields _ _ [] [] (rawPlan pair j)
    by_cases h0:j=TwoTableJob.jobPrefix
    · subst j;rw [TwoTableJob.raw_prefix];rfl
    · by_cases h1:j=TwoTableJob.jobRow false
      · subst j;rw [TwoTableJob.raw_row];rfl
      · by_cases h2:j=TwoTableJob.jobRow true
        · subst j;rw [TwoTableJob.raw_row];rfl
        · rw [rawJob_other g j h0 h1 h2]
          unfold rawPlan
          rw [ite_eq_right (by simp [h0,h1,h2])]
          cases j with
          | inr j=>exact pack_exact j N w l fields _ _ [] []
          | inl j=>
            -- On every unblanked owner the row and prefix payloads are irrelevant.
            have hz:sourceRowPlan pair j≠.prefix ∧ sourceRowPlan pair j≠.row false ∧ sourceRowPlan pair j≠.row true:=by
              cases pair <;> cases j with
              | inl j=>cases j with
                | prefixWire=>exact (h0 rfl).elim
                | set j=>cases j <;> decide
              | inr z=>cases z with
                | inl z=>
                  rcases z with ⟨b,j⟩
                  cases b <;> cases j with
                  | rank j=>cases j <;> first | exact (h1 rfl).elim | exact (h2 rfl).elim | decide
                  | any j=>cases j with | prefixWire=>decide | set j=>cases j <;> decide
                  | _=>decide
                | inr j=>cases j with
                  | count j=>cases j <;> simp [sourceRowPlan,columnPlan]
                  | _=>simp [sourceRowPlan,columnPlan]
            have he:=sourceRow_exact pair N w l fields (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (TwoTableJob.prefixWire pre)
              (PrefixRankAppend.wire (TwoColumnSource.ranks x)) (PrefixRankAppend.wire (TwoColumnSource.ranks x)) pre x x hr rfl rfl rfl j
            rw [show g (.inl j)=(TwoSourceRow.sourceInput pair w pre x x ⟨0,hr⟩).stk j from rfl,he]
            exact rows_irrel N w l fields _ _ _ _ (sourceRowPlan pair j) hz.2.1 hz.2.2
end SharpSparseBases.Algorithm.Binary.TwoFramePlanCore
