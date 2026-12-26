module
public import WindowTexActualTotalBinaryStorePhysicalPortMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- All actual work rows preserve the physical reference operation
and underlying simulator mode. Boot and first report are suppressed,
and only the second prints the earned answer. -/
theorem texActualTotalStorePhysicalWorkRowsMaterial {p k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram p k Q Sym (Fin 3))(_blank:Fin 3)
    (q:Q)(xs:Fin p→Sym)(bit:Option Bool)(held:StoreTuple k)(answer:Fin k→Bool):
    let raw:=program.workTick q xs bit
    let reference:=originalPaperPreWorkLift raw
    let boot:=texActualTotalStoreBootLiftMaterial raw
    let first:=texActualTotalStoreFirstWorkLiftMaterial held answer raw
    let second:=texActualTotalStoreSecondWorkLiftMaterial answer raw
    (boot.work.write=reference.work.write ∧ boot.work.move=reference.work.move ∧
      texActualTotalStorePortUnderlyingMaterial boot.work.control=reference.work.control ∧ boot.work.reply=none ∧ boot.moveInputRight=false) ∧
    (first.work.write=reference.work.write ∧ first.work.move=reference.work.move ∧
      texActualTotalStorePortUnderlyingMaterial first.work.control=reference.work.control ∧ first.work.reply=none ∧ first.moveInputRight=false) ∧
    (second.work.write=reference.work.write ∧ second.work.move=reference.work.move ∧
      texActualTotalStorePortUnderlyingMaterial second.work.control=reference.work.control ∧ second.work.reply=raw.reply.map (fun _=>answer) ∧
      second.moveInputRight=raw.reply.isSome) := by
  intro raw reference boot first second
  dsimp only [reference,boot,first,second]
  cases h:raw.reply <;> simp [originalPaperPreWorkLift,texActualTotalStoreBootLiftMaterial,texActualTotalStoreFirstWorkLiftMaterial,
    texActualTotalStoreSecondWorkLiftMaterial,h,texActualTotalStorePortUnderlyingMaterial]

/-- One literal paid accept tick per virtual subround. The first is
the only actual consultation; the second accepts its earned report
with no physical write/move or input advance. -/
theorem texActualTotalStorePhysicalAcceptRowsMaterial {p k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram p k Q Sym (Fin 3))(blank:Fin 3)
    (q:Q)(xs:Fin p→Sym)(cmd:StoreTuple k)(firstReport midReport:Fin k→Fin 3)(old:Option (StoreTuple k)):
    let M:=texActualTotalStorePhysicalPortMaterial program blank
    let answer:=texActualTotalStoreReplyMaterial blank cmd firstReport
    let fst:=M.transition (.inputReady q firstReport) old (some cmd) xs none
    let snd:=M.transition (.secondReady q cmd answer midReport) old none xs none
    M.firstRequest (.inputReady q firstReport) old xs=.consult ∧
    M.firstRequest (.secondReady q cmd answer midReport) old xs=.neither ∧
    M.coinAfterConsult (.inputReady q firstReport) old cmd xs=false ∧
    fst.work.control=.firstWork (program.accept q (texActualTotalStoreFirstActionMaterial blank cmd firstReport)) cmd answer ∧
    snd.work.control=.secondWork (program.accept q (texActualTotalStoreSecondActionMaterial blank cmd midReport)) answer ∧
    fst.work.write=xs ∧ snd.work.write=xs ∧ fst.work.move=(fun _=>.stay) ∧ snd.work.move=(fun _=>.stay) ∧
    fst.work.reply=none ∧ snd.work.reply=none ∧ fst.moveInputRight=false ∧ snd.moveInputRight=false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A held command or pending report cannot cause any further source
consultation, even when a coin is requested by the reference. -/
theorem texActualTotalStorePhysicalNoEarlyConsultMaterial {p k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram p k Q Sym (Fin 3))(blank:Fin 3)
    (q:Q)(xs:Fin p→Sym)(old:Option (StoreTuple k))(cmd:StoreTuple k)(answer:Fin k→Bool)(scan:Fin k→Fin 3):
    let M:=texActualTotalStorePhysicalPortMaterial program blank
    M.firstRequest (.boot q) old xs≠.consult ∧
    M.firstRequest (.firstWork q cmd answer) old xs≠.consult ∧
    M.firstRequest (.secondReady q cmd answer scan) old xs≠.consult ∧
    M.firstRequest (.secondWork q answer) old xs≠.consult ∧
    (∀ state bit,M.consultAfterCoin state old xs bit=false) := by
  intro M
  dsimp only [M]
  cases h:program.asks q xs <;> simp [texActualTotalStorePhysicalPortMaterial,originalPaperPortCoinRequest,h]

end TwoTapes.Physical.Preparation
