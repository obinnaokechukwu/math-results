module
public import WindowTexActualTotalBinaryStoreStrictOrdinaryCutMaterial
import Mathlib.Data.Nat.Cast.Order.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- Literal staged ordinary model, with exact first arrival at the
requested total command count. The observed clock is the number of
real paid Tape steps, rather than an arbitrary fuel bound. -/
def TexActualTotalStoreOrdinaryMeasuredUpperMaterial {k:Nat}{Q Sym:Type}
    (M:Machine 2 Q (StoreTuple k) Sym (Fin k→Bool))(start:ReplayState 2 Q Sym)(C:ℝ):Prop :=
  (∀ state cmd xs,M.requestsCoin state cmd xs=false) ∧
  ∀ (commands:Nat→StoreTuple k)(coins:CoinTable)(n:Nat),0<n→
    ∃ paid finish out,
      decode M (fun i=>some (commands i)) coins paid start=some (finish,out) ∧
      finish.header.ordinal=n ∧
      out.filterMap id=texActualTotalStoreReportIntervalMaterial
        (fun i j=>originalVirtualStoreLogicalReply (commands i j) (texActualTotalStoreLogicalStageMaterial commands i j)) n 0 ∧
      (∀ t<paid,∀ here trace,decode M (fun i=>some (commands i)) coins t start=some (here,trace) →
        here.header.ordinal<n) ∧
      (paid:ℝ)≤C*originalPaperRealRoundRate (n:ℝ)

theorem texActualTotalStoreOrdinaryMeasuredUpperMaterial {k:Nat}{Q Sym:Type}
    (M:TrailingMachine 2 Q (StoreTuple k) Sym (Fin k→Bool))
    (strict:TexActualTotalStoreStrictPortMaterial M)
    (start:TrailingState 2 Q Sym (StoreTuple k))(C:ℝ)
    (aligned:start.cursor=start.work.header.ordinal)
    (upper:TexActualTotalStoreMeasuredUpperMaterial M start C):
    TexActualTotalStoreOrdinaryMeasuredUpperMaterial (texActualTotalStoreOrdinaryMachineMaterial M) start.work C := by
  refine ⟨fun _ _ _=>rfl,?_⟩
  intro commands coins n nPos
  obtain ⟨fuel,finish,rows,actual,answers,_consults,bound⟩:=upper.2.2 commands coins n nPos
  obtain ⟨decoded,clock,ordinal,proper⟩:=
    texActualTotalStoreStrictOrdinaryCutMaterial M strict commands coins n fuel aligned actual
  refine ⟨rows.length,finish.work,rows.map TrailingReport.reply,decoded,ordinal,?_,proper,?_⟩
  · have mapEq:(rows.map TrailingReport.reply).filterMap id=rows.filterMap TrailingReport.reply:=by
      induction rows with
      | nil=>rfl
      | cons row rest ih=>
        cases h:row.reply <;> simp [h]
    exact mapEq.trans answers
  · exact (Nat.cast_le.mpr clock).trans bound

end TwoTapes.Physical.Preparation
