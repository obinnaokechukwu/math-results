module
public import WindowTexActualTotalBinaryStorePhysicalCutMaterial
public import WindowTexOriginalHierarchyRealRateScalingMaterial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- Exact raw premise from the already proved finite alphabet
physical upper: fixed program, fixed start and actual 2*n rounds.
The final pre-report is the initial scan of the next virtual round,
not an extra externally consulted command. -/
def TexActualTotalStoreRawMeasuredMaterial {k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram 2 k Q Sym (Fin 3))(blank:Fin 3)
    (q:Q)(heads:Fin 2→Int)(tape:TapeView 2 Sym)(C:ℝ):Prop :=
  ∀ (commands:Nat→StoreTuple k)(coins:CoinTable)(n:Nat),0<n→
    ∃ paid finish rows,
      texUnitOriginalRunWork (originalPaperPreDriver program)
        (texActualTotalStoreCompiledSourceMaterial blank commands) coins paid
        (texActualTotalStoreRawCfgMaterial (.working q) heads tape 0 0 none)=some (finish,rows) ∧
      rows.filterMap TrailingReport.reply=texActualTotalStoreReportsMaterial blank commands n++
        [texActualVirtualPreReport (texActualTotalStoreStageMaterial blank commands n)] ∧
      (∃ mode,finish.work.header.control=.inputReady mode) ∧
      finish.cursor=2*n ∧ finish.work.header.ordinal=2*n+1 ∧
      (paid:ℝ)≤C*originalPaperRealRoundRate ((2*n:Nat):ℝ)

def TexActualTotalStoreMeasuredUpperMaterial {k:Nat}{Q Sym:Type}
    (M:TrailingMachine 2 Q (StoreTuple k) Sym (Fin k→Bool))
    (start:TrailingState 2 Q Sym (StoreTuple k))(C:ℝ):Prop :=
  (∀ state old xs,M.firstRequest state old xs≠.coin) ∧
  (∀ state old xs fresh,M.coinAfterConsult state old xs fresh=false) ∧
  ∀ (commands:Nat→StoreTuple k)(coins:CoinTable)(n:Nat),0<n→
    ∃ paid finish rows,
      runTrailingToReply M (fun i=>some (commands i)) coins n paid start=some (finish,rows) ∧
      rows.filterMap TrailingReport.reply=
        texActualTotalStoreReportIntervalMaterial
          (fun i j=>originalVirtualStoreLogicalReply (commands i j) (texActualTotalStoreLogicalStageMaterial commands i j)) n 0 ∧
      (∀ row∈rows,∀ seen,row.consulted=some seen→seen.position<n) ∧
      (paid:ℝ)≤C*originalPaperRealRoundRate (n:ℝ)

/-- Actual finite feedback port over the fixed measured raw machine.
The lower valid-word proof is unaffected. Empty pop and test are
included by the total stack invariant, and both internal rounds run
inside the measured raw simulator's clock. -/
theorem texActualTotalStorePhysicalMeasuredUpperMaterial {k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram 2 k Q Sym (Fin 3))(blank:Fin 3)
    (q:Q)(heads:Fin 2→Int)(tape:TapeView 2 Sym)(C:ℝ)(nonneg:0≤C)
    (det:∀ state xs,program.asks state xs=false)
    (raw:TexActualTotalStoreRawMeasuredMaterial program blank q heads tape C):
    TexActualTotalStoreMeasuredUpperMaterial
      (texActualTotalStorePhysicalPortMaterial program blank)
      (texActualTotalStorePhysicalCfgMaterial (.boot q) heads tape 0 none)
      (4*C) := by
  refine ⟨?_,?_,?_⟩
  · intro state old xs
    cases state <;> simp [texActualTotalStorePhysicalPortMaterial,originalPaperPortCoinRequest,det]
  · intro state old xs fresh
    rfl
  · intro commands coins n nPos
    obtain ⟨paid,rawFinish,rows,work,reports,ready,cursor,ordinal,bound⟩:=raw commands coins n nPos
    obtain ⟨finish,out,cut,answers,consults⟩:=
      texActualTotalStorePhysicalCutMaterial program blank commands coins det q heads tape n paid work reports ready cursor ordinal
    have tOne:1≤(n:ℝ):=by exact_mod_cast Nat.succ_le_of_lt nPos
    have scaled:=texHierarchyFixedMultiplicativeRealRateMaterial 2 (n:ℝ) (by norm_num) tOne
    have logTwo:originalPaperRealBaseTwoLog 2=1:=by simpa using original_paper_base_two_log_pow 1
    rw [logTwo] at scaled
    have scalar:((2:ℝ)*(1+1))=4:=by ring
    rw [scalar] at scaled
    refine ⟨paid,finish,out,cut,answers,consults,?_⟩
    calc
      (paid:ℝ)≤C*originalPaperRealRoundRate ((2*n:Nat):ℝ):=bound
      _=C*originalPaperRealRoundRate (2*(n:ℝ)):=by norm_num
      _≤C*(4*originalPaperRealRoundRate (n:ℝ)):=mul_le_mul_of_nonneg_left scaled nonneg
      _=(4*C)*originalPaperRealRoundRate (n:ℝ):=by ring

end TwoTapes.Physical.Preparation
