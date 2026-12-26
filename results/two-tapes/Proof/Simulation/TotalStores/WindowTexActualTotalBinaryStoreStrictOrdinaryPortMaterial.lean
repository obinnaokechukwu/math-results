module
public import WindowTexActualTotalBinaryStorePhysicalReplayCoreMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- The actual total store port is stricter than a generic trailing
input machine. The old latch has no effect, there are no coins, and
the input cursor moves precisely when the current answer is printed. -/
structure TexActualTotalStoreStrictPortMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (M:TrailingMachine p Q Cmd Sym Reply):Prop where
  requestOld:∀ q old xs,M.firstRequest q old xs=M.firstRequest q none xs
  transitionOld:∀ q old fresh xs bit,M.transition q old fresh xs bit=M.transition q none fresh xs bit
  noCoin:∀ q old xs,M.firstRequest q old xs≠.coin
  noCoinAfter:∀ q old cmd xs,M.coinAfterConsult q old cmd xs=false
  inputAdvance:∀ q old fresh xs bit,(M.transition q old fresh xs bit).moveInputRight=
    (M.transition q old fresh xs bit).work.reply.isSome

theorem texActualTotalStorePortStrictMaterial {p k:Nat}{Q Sym:Type}
    (program:OriginalPaperPreWorkProgram p k Q Sym (Fin 3))(blank:Fin 3)
    (det:∀ q xs,program.asks q xs=false):
    TexActualTotalStoreStrictPortMaterial (texActualTotalStorePhysicalPortMaterial program blank) := by
  constructor
  · intro q old xs; rfl
  · intro q old fresh xs bit; rfl
  · intro q old xs
    cases q <;> simp [texActualTotalStorePhysicalPortMaterial,originalPaperPortCoinRequest,det]
  · intro q old cmd xs; rfl
  · intro q old fresh xs bit
    cases q with
    | boot q=>
      cases h:(program.workTick q xs bit).reply <;>
        simp [texActualTotalStorePhysicalPortMaterial,texActualTotalStoreBootLiftMaterial,h]
    | inputReady q scan=>cases fresh <;> rfl
    | firstWork q held answer=>
      cases h:(program.workTick q xs bit).reply <;>
        simp [texActualTotalStorePhysicalPortMaterial,texActualTotalStoreFirstWorkLiftMaterial,h]
    | secondReady q held answer scan=>rfl
    | secondWork q answer=>
      cases h:(program.workTick q xs bit).reply <;>
        simp [texActualTotalStorePhysicalPortMaterial,texActualTotalStoreSecondWorkLiftMaterial,h]

def texActualTotalStoreOrdinaryFreshMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (M:TrailingMachine p Q Cmd Sym Reply)(q:Q)(cmd:Cmd)(xs:Fin p→Sym):Option Cmd :=
  match M.firstRequest q none xs with
  | .consult=>some cmd
  | _=>none

/-- Ordinary staged machine: the currently permitted command is
available as usual, but ignored at every nonconsulting controller
phase. The same actual work action is executed, without an input
head or any extra work tape. -/
def texActualTotalStoreOrdinaryMachineMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (M:TrailingMachine p Q Cmd Sym Reply):Machine p Q Cmd Sym Reply where
  requestsCoin:=fun _ _ _=>false
  transition:=fun q cmd xs _=>
    (M.transition q none (texActualTotalStoreOrdinaryFreshMaterial M q cmd xs) xs none).work

def texActualTotalStoreTagLatchMaterial {Cmd:Type}
    (old fresh:Option (LatchedInput Cmd)):Option (LatchedInput Cmd) :=
  match fresh with | none=>old | some seen=>some seen

theorem texActualTotalStoreStrictOrdinaryTickMaterial {p:Nat}{Q Cmd Sym Reply:Type}
    (M:TrailingMachine p Q Cmd Sym Reply)(strict:TexActualTotalStoreStrictPortMaterial M)
    (commands:Nat→Cmd)(coins:CoinTable)
    {s next:TrailingState p Q Sym Cmd}{row:TrailingReport p Cmd Reply}
    (aligned:s.cursor=s.work.header.ordinal)
    (actual:trailingStep M (fun n=>some (commands n)) coins s=some (next,row)):
    decodeStep (texActualTotalStoreOrdinaryMachineMaterial M) (fun n=>some (commands n)) coins s.work=
      some (next.work,row.reply) ∧ next.cursor=next.work.header.ordinal := by
  cases scan:scannedSymbols s.work with
  | none=>simp [trailingStep,scan] at actual
  | some xs=>
    let h:=s.work.header
    let cmd:=commands h.ordinal
    let old:=s.latch.map (fun x=>x.symbol)
    let tag:Option (LatchedInput Cmd):=
      match M.firstRequest h.control none xs with
      | .consult=>some ⟨h.ordinal,cmd⟩
      | _=>none
    have req:M.firstRequest h.control old xs=M.firstRequest h.control none xs:=strict.requestOld _ _ _
    have tagFresh:tag.map (fun x=>x.symbol)=texActualTotalStoreOrdinaryFreshMaterial M h.control cmd xs:=by
      cases r:M.firstRequest h.control none xs <;> simp [tag,texActualTotalStoreOrdinaryFreshMaterial,r]
    have selected:collectTrailingSample M (fun n=>some (commands n)) coins s xs=some ⟨tag,none⟩:=by
      change ((match M.firstRequest h.control old xs with
        | .neither=>some ⟨none,none⟩
        | .consult=>do
          let seen←checkedConsult (fun n=>some (commands n)) s.cursor h.ordinal
          let used:=if M.coinAfterConsult h.control old seen.symbol xs then some (coins h.ordinal h.nextCoin) else none
          return ⟨some seen,used⟩
        | .coin=>do
          let bit:=coins h.ordinal h.nextCoin
          if M.consultAfterCoin h.control old xs bit then do
            let seen←checkedConsult (fun n=>some (commands n)) s.cursor h.ordinal
            return ⟨some seen,some bit⟩
          else some ⟨none,some bit⟩) : Option (TrailingSample Cmd))=some ⟨tag,none⟩
      rw [req]
      cases r:M.firstRequest h.control none xs with
      | neither=>simp [tag,r]
      | coin=>exact False.elim (strict.noCoin h.control none xs r)
      | consult=>
        have cursor:s.cursor=h.ordinal:=aligned
        simp [checkedConsult,cursor,tag,r,cmd,strict.noCoinAfter]
    let a:=M.transition h.control old (tag.map (fun x=>x.symbol)) xs none
    let reached:TrailingState p Q Sym Cmd:=
      ⟨⟨⟨a.work.control,fun i=>h.heads i+(a.work.move i).offset,
        (if a.work.reply.isSome then h.ordinal+1 else h.ordinal),
        (if a.work.reply.isSome then 0 else h.nextCoin)⟩,
        fun c=>if c.2=h.heads c.1 then some (a.work.write c.1) else s.work.tape c⟩,
        (if a.moveInputRight then s.cursor+1 else s.cursor),
        texActualTotalStoreTagLatchMaterial s.latch tag⟩
    let out:TrailingReport p Cmd Reply:=⟨s.cursor,h.heads,h.ordinal,none,tag,a.work.reply⟩
    have literal:trailingStep M (fun n=>some (commands n)) coins s=some (reached,out):=by
      cases tagEq:tag <;> simp [trailingStep,scan,selected,advance,reached,out,h,old,a,texActualTotalStoreTagLatchMaterial,tagEq]
    have eq:=Option.some.inj (actual.symm.trans literal)
    have reachedEq:=(Prod.mk.inj eq).1
    have outEq:=(Prod.mk.inj eq).2
    have aEq:a=M.transition h.control none (texActualTotalStoreOrdinaryFreshMaterial M h.control cmd xs) xs none:=by
      dsimp only [a]
      rw [tagFresh,strict.transitionOld]
    have decoded:decodeStep (texActualTotalStoreOrdinaryMachineMaterial M) (fun n=>some (commands n)) coins s.work=
        some (reached.work,out.reply):=by
      simp [decodeStep,scan,texActualTotalStoreOrdinaryMachineMaterial,advance,reached,out,h,cmd,←aEq]
    have cursorEq:reached.cursor=reached.work.header.ordinal:=by
      change (if a.moveInputRight then s.cursor+1 else s.cursor)=
        (if a.work.reply.isSome then h.ordinal+1 else h.ordinal)
      have move:a.moveInputRight=a.work.reply.isSome:=strict.inputAdvance _ _ _ _ _
      rw [move,show s.cursor=h.ordinal from aligned]
    exact ⟨by rw [reachedEq,outEq]; exact decoded,by rw [reachedEq]; exact cursorEq⟩

end TwoTapes.Physical.Preparation
