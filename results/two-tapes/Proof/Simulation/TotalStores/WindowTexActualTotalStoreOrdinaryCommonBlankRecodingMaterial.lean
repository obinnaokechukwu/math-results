module
public import StagedDecoderReplay
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- The single common physical blank is none. Other symbols retain
their original finite payload. Each tape's designated original cold
letter is recovered using its existing head index in the finite
transition; no new head, step, or work track is involved. -/
noncomputable def texActualTotalStoreBlankPackMaterial {p:Nat}{Sym:Type}
    (cold:Fin p→Sym)(i:Fin p)(word:Sym):Option Sym := by
  classical
  exact if word=cold i then none else some word

def texActualTotalStoreBlankReadMaterial {p:Nat}{Sym:Type}
    (cold:Fin p→Sym)(i:Fin p)(word:Option Sym):Sym :=
  word.getD (cold i)

theorem texActualTotalStoreBlankReadPackMaterial {p:Nat}{Sym:Type}(cold:Fin p→Sym)(i:Fin p)(word:Sym):
    texActualTotalStoreBlankReadMaterial cold i (texActualTotalStoreBlankPackMaterial cold i word)=word := by
  classical
  by_cases h:word=cold i <;> simp [texActualTotalStoreBlankReadMaterial,texActualTotalStoreBlankPackMaterial,h]

noncomputable def texActualTotalStoreBlankStateMaterial {p:Nat}{Q Sym:Type}
    (cold:Fin p→Sym)(s:ReplayState p Q Sym):ReplayState p Q (Option Sym) :=
  ⟨s.header,fun c=>(s.tape c).map (texActualTotalStoreBlankPackMaterial cold c.1)⟩

noncomputable def texActualTotalStoreBlankMachineMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (cold:Fin p→Sym)(M:Machine p Q Cmd Sym Reply):Machine p Q Cmd (Option Sym) Reply where
  requestsCoin:=fun q cmd xs=>M.requestsCoin q cmd (fun i=>texActualTotalStoreBlankReadMaterial cold i (xs i))
  transition:=fun q cmd xs bit=>
    let a:=M.transition q cmd (fun i=>texActualTotalStoreBlankReadMaterial cold i (xs i)) bit
    ⟨a.control,fun i=>texActualTotalStoreBlankPackMaterial cold i (a.write i),a.move,a.reply⟩

theorem texActualTotalStoreBlankScanMaterial {p:Nat}{Q Sym:Type}
    (cold:Fin p→Sym)(s:ReplayState p Q Sym):
    scannedSymbols (texActualTotalStoreBlankStateMaterial cold s)=
      (scannedSymbols s).map (fun xs i=>texActualTotalStoreBlankPackMaterial cold i (xs i)) := by
  classical
  by_cases allRaw:∀ i,(s.tape (i,s.header.heads i)).isSome
  · have allPacked:∀ i,((texActualTotalStoreBlankStateMaterial cold s).tape
        (i,(texActualTotalStoreBlankStateMaterial cold s).header.heads i)).isSome:=by
      intro i
      simpa [texActualTotalStoreBlankStateMaterial] using allRaw i
    rw [scannedSymbols,dite_eq_left allPacked,scannedSymbols,dite_eq_left allRaw]
    simp only [Option.map_some,Option.some.injEq]
    funext i
    exact Option.get_map
  · have noPacked:¬ ∀ i,((texActualTotalStoreBlankStateMaterial cold s).tape
        (i,(texActualTotalStoreBlankStateMaterial cold s).header.heads i)).isSome:=by
      intro packed
      apply allRaw
      intro i
      simpa [texActualTotalStoreBlankStateMaterial] using packed i
    rw [scannedSymbols,dite_eq_right noPacked,scannedSymbols,dite_eq_right allRaw]
    rfl

/-- One actual decoded transition has exactly the same control,
heads, ordinals, coin use and reply. Only the finite tape letters at
the same visited physical cells are recoded. -/
theorem texActualTotalStoreBlankAdvanceMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (cold:Fin p→Sym)(M:Machine p Q Cmd Sym Reply)(coins:CoinTable)
    (s:ReplayState p Q Sym)(cmd:Cmd)(xs:Fin p→Sym):
    advance (texActualTotalStoreBlankMachineMaterial cold M) coins
      (texActualTotalStoreBlankStateMaterial cold s) cmd
      (fun i=>texActualTotalStoreBlankPackMaterial cold i (xs i))=
      (texActualTotalStoreBlankStateMaterial cold (advance M coins s cmd xs).1,(advance M coins s cmd xs).2) := by
  classical
  have readEq:(fun i=>texActualTotalStoreBlankReadMaterial cold i
      (texActualTotalStoreBlankPackMaterial cold i (xs i)))=xs:=
    funext (fun i=>texActualTotalStoreBlankReadPackMaterial cold i (xs i))
  unfold advance texActualTotalStoreBlankMachineMaterial texActualTotalStoreBlankStateMaterial
  simp only [readEq]
  simp only [Prod.mk.injEq,ReplayState.mk.injEq,eq_self,true_and,and_true]
  funext c
  by_cases h:c.2=s.header.heads c.1 <;> simp [h]

theorem texActualTotalStoreBlankDecodeStepMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (cold:Fin p→Sym)(M:Machine p Q Cmd Sym Reply)(source:CommandSchedule Cmd)(coins:CoinTable)
    (s:ReplayState p Q Sym):
    decodeStep (texActualTotalStoreBlankMachineMaterial cold M) source coins (texActualTotalStoreBlankStateMaterial cold s)=
      (decodeStep M source coins s).map (fun out=>(texActualTotalStoreBlankStateMaterial cold out.1,out.2)) := by
  cases cmd:source s.header.ordinal with
  | none=>simp [decodeStep,texActualTotalStoreBlankStateMaterial,cmd]
  | some cmdVal=>
    cases scan:scannedSymbols s with
    | none=>
      have packedScan:=texActualTotalStoreBlankScanMaterial cold s
      rw [scan] at packedScan
      have headOrd:(texActualTotalStoreBlankStateMaterial cold s).header.ordinal=s.header.ordinal:=rfl
      simp [decodeStep,headOrd,cmd,packedScan,scan]
    | some xs=>
      have packedScan:=texActualTotalStoreBlankScanMaterial cold s
      rw [scan] at packedScan
      have headOrd:(texActualTotalStoreBlankStateMaterial cold s).header.ordinal=s.header.ordinal:=rfl
      simp [decodeStep,headOrd,cmd,packedScan,scan,texActualTotalStoreBlankAdvanceMaterial cold M coins s cmdVal xs]

theorem texActualTotalStoreBlankDecodeMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (cold:Fin p→Sym)(M:Machine p Q Cmd Sym Reply)(source:CommandSchedule Cmd)(coins:CoinTable)
    (paid:Nat)(s:ReplayState p Q Sym):
    decode (texActualTotalStoreBlankMachineMaterial cold M) source coins paid (texActualTotalStoreBlankStateMaterial cold s)=
      (decode M source coins paid s).map (fun out=>(texActualTotalStoreBlankStateMaterial cold out.1,out.2)) := by
  induction paid generalizing s with
  | zero=>rfl
  | succ paid ih=>
    cases step:decodeStep M source coins s with
    | none=>simp [decode,texActualTotalStoreBlankDecodeStepMaterial,step]
    | some pair=>
      obtain ⟨next,row⟩:=pair
      cases tail:decode M source coins paid next <;>
        simp [decode,texActualTotalStoreBlankDecodeStepMaterial,step,ih,tail]

end TwoTapes.Physical.Preparation
