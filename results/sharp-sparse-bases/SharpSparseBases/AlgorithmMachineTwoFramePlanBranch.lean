module
public import SharpSparseBases.AlgorithmMachineTwoFramePlanCore

/-! Fixed branch template route classifications and score-weight
independence. Only the numerator owner depends on the integer
score magnitude, and the candidate template physically blanks that
owner. Every other word is formed from source dimensions and literal
constant records. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFramePlanBranch
open TwoFramePlanCore TwoTableLoopSource TwoCountJobs
set_option synthInstance.maxSize 10000
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
inductive Code | empty | table | falseOne | raw (j:Word) | radixHi (i:Fin 3)
  deriving DecidableEq,Fintype
def branchPlan (pair:Bool):TwoTableLoop.Bank→Code
  | .job .table=>.table
  | .job .prefix=>.falseOne
  | .job (.job j)=>if .job j=TwoFrameRearm.outBank then .falseOne else .empty
  | .job _=>.empty
  | .template j=>.raw (tablePlan pair j.val)
  | .od (.hi i)=>.radixHi i
  | _=>.empty
def value (N R r B V l k weight:ℕ) (pair:Bool) (table:List Bool):Code→List Bool
  | .empty=>[] | .table=>table | .falseOne=>[false]
  | .raw j=>TwoFramePlanCore.value N (width N B) l (staticFields (N:=N) pair B V l k weight) table [false] [] [] j
  | .radixHi i=>List.replicate (rad pair R r i-1) false
variable {N R r:ℕ} {Z:Fin 0→Type}
theorem initialJobPlan (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (j:TwoTableJob.Bank) (pair:Bool) (B V l k weight:ℕ):
    initialJob T emptyPrefix [false] j=
      value N R r B V l k weight pair (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (branchPlan pair (.job j)):=by
  cases j with
  | table | «prefix» | index _ | saved | other | work=>rfl
  | job j=>
    change (if TwoTableJob.Bank.job j=TwoFrameRearm.outBank then [false] else [])=_
    change _=value N R r B V l k weight pair _ (if TwoTableJob.Bank.job j=TwoFrameRearm.outBank then Code.falseOne else Code.empty)
    split <;> rfl
theorem branch_exact (pair:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N))
    (hR:0<R) (hr:0<r) (j:TwoTableLoop.Bank):
    TwoTableBoth.branchIn pair B V l k weight T emptyPrefix hR hr [false] j=
      value N R r B V l k weight pair (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (branchPlan pair j):=by
  cases j with
  | job j=>exact initialJobPlan T j pair B V l k weight
  | template j=>exact job_exact pair (width N B) l T emptyPrefix hR hr (staticFields (N:=N) pair B V l k weight) j.val
  | od j=>cases j <;> rfl
  | work=>rfl

theorem static_weight_update (pair:Bool) (B V l k weight weight':ℕ):
    staticFields (N:=N) pair B V l k weight=
      Function.update (staticFields (N:=N) pair B V l k weight') 10
        (staticFields (N:=N) pair B V l k weight 10):=by
  funext j
  fin_cases j <;> rfl

theorem static_weight_eq (pair:Bool) (B V l k weight weight':ℕ) (i:Fin 12) (h:i≠10):
    staticFields (N:=N) pair B V l k weight i=staticFields (N:=N) pair B V l k weight' i:=by
  rw [congrFun (static_weight_update (N:=N) pair B V l k weight weight') i,Function.update_of_ne h]

theorem word_field_irrel (N w l:ℕ) (f g:Fin 12→List Bool) (tab:List Bool) (j:Word)
    (he:∀ i,i≠10→f i=g i) (h:j≠.field 10):
    TwoFramePlanCore.value N w l f tab [false] [] [] j=
      TwoFramePlanCore.value N w l g tab [false] [] [] j:=by
  cases j with
  | field i=>exact he i (fun e=>h (congrArg Word.field e))
  | row b=>cases b <;> rfl
  | _=>rfl

theorem word_weight_eq (N B V l k weight weight':ℕ) (pair:Bool) (tab:List Bool) (j:Word)
    (h:j≠.field 10):
    TwoFramePlanCore.value N (width N B) l (staticFields (N:=N) pair B V l k weight) tab [false] [] [] j=
      TwoFramePlanCore.value N (width N B) l (staticFields (N:=N) pair B V l k weight') tab [false] [] [] j:=
  word_field_irrel N (width N B) l _ _ tab j (static_weight_eq (N:=N) pair B V l k weight weight') h
theorem code_weight_eq (N R r B V l k weight weight':ℕ) (pair:Bool) (tab:List Bool) (j:Code)
    (h:j≠.raw (.field 10)):
    value N R r B V l k weight pair tab j=value N R r B V l k weight' pair tab j:=by
  cases j with
  | raw j=>exact word_weight_eq N B V l k weight weight' pair tab j (fun e=>h (congrArg Code.raw e))
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem sourceRow_no_field (pair:Bool) (j:TwoSourceRow.Bank):
    sourceRowPlan pair j ≠ .field 10:=by
  cases pair <;> cases j with
  | inl j=>cases j with
    | prefixWire=>simp [sourceRowPlan,maskPlan,columnPlan]
    | set j=>cases j <;> simp [sourceRowPlan,maskPlan,columnPlan]
  | inr q=>cases q with
    | inl q=>rcases q with ⟨b,j⟩;cases b <;> cases j with
      | rank j=>cases j <;> simp [sourceRowPlan,maskPlan,columnPlan]
      | any j=>cases j with
        | prefixWire=>simp [sourceRowPlan,maskPlan,columnPlan]
        | set j=>cases j <;> simp [sourceRowPlan,maskPlan,columnPlan]
      | _=>simp [sourceRowPlan,maskPlan,columnPlan]
    | inr j=>cases j with
      | count j=>cases j <;> simp [sourceRowPlan,maskPlan,columnPlan]
      | _=>simp [sourceRowPlan,maskPlan,columnPlan]
theorem factor_no_field (j:TwoFactorLoop.Bank):
    factorChildPlan j ≠ .field 10:=by
  cases j with
  | inr j=>simp [factorChildPlan]
  | inl j=>cases j with
    | block j=>cases j with
      | inl j=>simp [factorChildPlan]
      | inr j=>cases j with
        | inl j=>simp [factorChildPlan]
        | inr j=>cases j with
          | inl j=>cases j <;> simp [factorChildPlan]
          | inr j=>simp [factorChildPlan]
    | _=>simp [factorChildPlan]
theorem pack_field10 (j:TwoJobPack.Bank) (h:packPlan j=.field 10):
    j=.writer (some 10):=by
  cases j with
  | core j=>cases j with
    | child j=>exact (factor_no_field j h).elim
    | _=>cases h
  | writer j=>cases j with
    | none=>cases h
    | some j=>
      change (if j=4 then Word.empty else .field j)=.field 10 at h
      split at h
      · cases h
      · cases h;rfl
theorem field10_only (pair:Bool) (j:TwoTableJob.Bank) (h:tablePlan pair j=.field 10):
    j=.job (.inr (.writer (some 10))):=by
  cases j with
  | job j=>
    change rawPlan pair j=.field 10 at h
    unfold rawPlan at h
    split at h
    · cases h
    · cases j with
      | inl j=>exact (sourceRow_no_field pair j h).elim
      | inr j=>rw [pack_field10 j h]
  | _=>cases h
theorem branch_field10_only (pair:Bool) (j:TwoTableLoop.Bank) (h:branchPlan pair j=.raw (.field 10)):
    (pair,j)=TwoTableCandidate.numBank pair:=by
  cases j with
  | template q=>
    have e:=field10_only pair q.val (Code.raw.inj h)
    apply congrArg (fun x=> (pair,TwoTableLoop.Bank.template x))
    apply Subtype.ext
    exact e
  | job j=>cases j with
    | job j=>change (if TwoTableJob.Bank.job j=TwoFrameRearm.outBank then Code.falseOne else Code.empty)=_ at h;split at h <;> cases h
    | _=>cases h
  | od j=>cases j <;> cases h
  | work=>cases h
end SharpSparseBases.Algorithm.Binary.TwoFramePlanBranch
