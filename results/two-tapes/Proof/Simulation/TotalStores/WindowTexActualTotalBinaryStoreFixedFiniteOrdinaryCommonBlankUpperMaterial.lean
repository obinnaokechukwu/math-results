module
public import WindowTexActualFiniteControllerOnlineTapeReductionMeasuredMaterial
public import WindowTexActualTotalStoreCommonBlankMeasuredUpperMaterial
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- Unconditional deterministic total binary-store upper. The same
finite two-tape physical machine and cold start are chosen before all
commands, coin tables and horizons, and an answer is returned after
each total command, including empty pop and test. The representation
has a permanent distinct bottom marker and two actual feedback
subrounds; the physical translator is finite. -/
theorem texActualTotalStoreFixedFiniteOrdinaryCommonBlankUpperMaterial (k:Nat)(kPos:0<k):
    ∃ (Q Sym:Type),Finite Q ∧ Finite Sym ∧
      ∃ (M:Machine 2 Q (StoreTuple k) Sym (Fin k→Bool))
        (mode:Q)(physicalBlank:Sym)(C:ℝ),
        0≤C ∧ TexActualTotalStoreOrdinaryMeasuredUpperMaterial M
          ⟨⟨mode,fun _=>0,0,0⟩,fun _=>some physicalBlank⟩ C := by
  obtain ⟨Q,Sym,states,symbols,_arena,P,startMode,inputLetter,coldLetter,blank,
    ⟨stateCode⟩,⟨symbolCode⟩,_injective,_coldApart,det,_coinIndependent,C,nonneg,runs⟩:=
    texActualFiniteControllerOnlineTapeReductionMeasuredMaterial k 3 kPos (by decide)
  let _ : Finite Q := Finite.of_injective (fun q:Q=>stateCode (.working q))
    (fun q r eq=>OriginalPaperPreDriverPhase.working.inj (stateCode.injective eq))
  let _ : Finite Sym := Finite.of_injective symbolCode symbolCode.injective
  let heads:Fin 2→Int:=fun i=>if i=0 then 0 else 0
  let tape:TapeView 2 Sym:=fun z=>some (if z.1=0 then inputLetter blank else coldLetter)
  have raw:TexActualTotalStoreRawMeasuredMaterial P blank startMode heads tape C:=by
    intro commands coins n nPos
    let source:=texActualTotalStoreCompiledSourceMaterial blank commands
    have positive:0<2*n:=Nat.mul_pos (by decide) nPos
    have total:∀ i<2*n,∃ cmd,source i=some cmd:=fun i _=>texActualTotalStoreCompiledSourceTotalMaterial blank commands i
    obtain ⟨_fuel,finish,rows,logicalMid,past,virtual,reports,_firstCut,work,cursor,ordinal,ready,
      _intake,_reply,_consult,bound,_headFence,_endFence,_space⟩:=
      runs (fun _=>blank) source coins (2*n) positive total
    have initialEq:(⟨fun (j:Fin k) (_z:Int)=>if j.val=0 then blank else blank,fun _=>0⟩:
        TexActualVirtualRecordMaterial k 3)=texActualTotalStoreInitialMaterial k blank:=by
      simp [texActualTotalStoreInitialMaterial]
    rw [initialEq] at virtual
    have known:=texActualTotalStoreWordRunMaterial blank commands n
    have pair:=Option.some.inj (known.symm.trans virtual)
    have stateEq:=(Prod.mk.inj pair).1
    have listEq:=(Prod.mk.inj pair).2
    refine ⟨rows.length,finish,rows,work,?_,ready,cursor,ordinal,bound⟩
    rw [reports,←stateEq,←listEq]
  let M:=texActualTotalStorePhysicalPortMaterial P blank
  let start:=texActualTotalStorePhysicalCfgMaterial (k:=k) (.boot startMode) heads tape 0 none
  have finitePort:Finite (TexActualTotalStorePortPhaseMaterial Q k):=
    texActualTotalStorePhysicalPortFiniteMaterial k
  have portUpper:TexActualTotalStoreMeasuredUpperMaterial M start (4*C):=
    texActualTotalStorePhysicalMeasuredUpperMaterial P blank startMode heads tape C nonneg det raw
  have strict:TexActualTotalStoreStrictPortMaterial M:=texActualTotalStorePortStrictMaterial P blank det
  let ordinary:=texActualTotalStoreOrdinaryMachineMaterial M
  have ordinaryUpper:TexActualTotalStoreOrdinaryMeasuredUpperMaterial ordinary start.work (4*C):=
    texActualTotalStoreOrdinaryMeasuredUpperMaterial M strict start (4*C) rfl portUpper
  let cold:Fin 2→Sym:=fun i=>if i=0 then inputLetter blank else coldLetter
  let _ : Fintype Sym := Fintype.ofFinite Sym
  have finiteSymbol:Finite (Option Sym):=Finite.of_fintype _
  let chosen:=texActualTotalStoreBlankMachineMaterial cold ordinary
  have common:TexActualTotalStoreOrdinaryMeasuredUpperMaterial chosen
      (texActualTotalStoreBlankStateMaterial cold start.work) (4*C):=
    texActualTotalStoreCommonBlankMeasuredUpperMaterial cold ordinary start.work (4*C) ordinaryUpper
  have headEq:heads=(fun _=>0):=by funext i; simp [heads]
  have tapeEq:(fun c:Cell 2=>(tape c).map (texActualTotalStoreBlankPackMaterial cold c.1))=
      (fun _=>some (none:Option Sym)):=by
    classical
    funext c
    change some (texActualTotalStoreBlankPackMaterial cold c.1 (cold c.1))=some none
    simp [texActualTotalStoreBlankPackMaterial]
  have startEq:texActualTotalStoreBlankStateMaterial cold start.work=
      (⟨⟨TexActualTotalStorePortPhaseMaterial.boot startMode,fun _=>0,0,0⟩,
        fun _=>some (none:Option Sym)⟩:ReplayState 2 (TexActualTotalStorePortPhaseMaterial Q k) (Option Sym)):=by
    change (⟨⟨TexActualTotalStorePortPhaseMaterial.boot startMode,heads,0,0⟩,
      fun c=>(tape c).map (texActualTotalStoreBlankPackMaterial cold c.1)⟩:
      ReplayState 2 (TexActualTotalStorePortPhaseMaterial Q k) (Option Sym))=_
    rw [headEq,tapeEq]
  rw [startEq] at common
  exact ⟨TexActualTotalStorePortPhaseMaterial Q k,Option Sym,finitePort,finiteSymbol,
    chosen,.boot startMode,none,4*C,mul_nonneg (by norm_num) nonneg,common⟩

end TwoTapes.Physical.Preparation
