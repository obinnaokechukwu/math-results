module
public import WindowTexActualEpochSentinelRootSelectorsMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega
public import WindowTexActualEpochSentinelBankPaidMaterial
public import WindowTexActualEpochNamedBankRoutesMaterial
public import WindowTexActualEpochUnitOpenAuthorMountedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual returned root unit is not the nonroot caller: its
already-authored zero code at Bparent-1 routes to the epoch close
selector and returns the head to Bparent. The actual absent unit
header chooses the unit close bank. All three real paid rows echo
both tapes. The supplied returned row law is a literal static
core instruction (the selected R6 core has it), not a run or
unproved physical arrival. -/
theorem texActualEpochRootUnitReturnCloseSelectorMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (returned peek rootEntry zero producerOld liveOld doneOld : Fin q) (home low : Fin a → Bool)
    (retPeek : returned≠peek) (retZero : returned≠zero) (peekZero : peek≠zero)
    (retProd : returned≠producerOld) (retLive : returned≠liveOld)
    (peekProd : peek≠producerOld) (peekLive : peek≠liveOld)
    (retRow : ∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩)
    (c : Configuration (q+texActualEpochGlobalExtraMaterial opening closing+1) (2*a) b)
    (atRet : c.state=texActualEpochSentinelOldModeMaterial opening closing returned)
    (code : caller (c.tapeB (c.headB-1))=0) (noToken : token (c.tapeB c.headB)=false)
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA) (right : ownsB c.headB) (left : ownsB (c.headB-1)) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let prod:=phaseSpliceOldMode E producerOld
    let live:=phaseSpliceOldMode E liveOld
    let done:=phaseSpliceOldMode E doneOld
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero prod live done home low
    let lift:=@texActualEpochSentinelOldModeMaterial q opening closing
    let close:=Fin.castSucc (texActualEpochGlobalCloseModeMaterial q opening closing)
    let unitClose:=Fin.castSucc (texActualEpochGlobalUnitCloseModeMaterial q opening closing)
    let R:=run S c
    let out:=R 3
    R 1=⟨lift peek,c.tapeA,c.tapeB,c.headA,c.headB-1⟩ ∧
    R 2=⟨close,c.tapeA,c.tapeB,c.headA,c.headB⟩ ∧
    out=⟨unitClose,c.tapeA,c.tapeB,c.headA,c.headB⟩ ∧
    (∀ t<3,(R t).state≠lift zero) ∧
    ∀ t≤3,ownsA (R t).headA ∧ ownsB (R t).headB :=by
  intro E prod live done S lift close unitClose R out
  have oldProd : phaseSpliceOldMode E returned≠prod :=by
    intro eq
    apply retProd
    exact Fin.ext (congrArg (fun v : Fin (q+E)=>v.val) eq)
  have oldLive : phaseSpliceOldMode E returned≠live :=by
    intro eq
    apply retLive
    exact Fin.ext (congrArg (fun v : Fin (q+E)=>v.val) eq)
  have literal (x : Fin (2*a)) (y : Fin b) : S (lift returned) x y=⟨lift peek,x,y,.stay,.left⟩ :=by
    have step:=texActualEpochSentinelOldRowMaterial core caller token T peek rootEntry zero prod live done home low returned x y
      (Or.inl retPeek) oldProd oldLive
    change S (lift returned) x y=⟨lift (core returned x y).state,(core returned x y).writeA,(core returned x y).writeB,
      (core returned x y).moveA,(core returned x y).moveB⟩ at step
    rw [retRow] at step
    exact step
  have echo {n : Nat} (w : Int → Fin n) (i : Int) : overwrite w i (w i)=w :=by
    funext j
    by_cases eq:j=i <;> simp [overwrite,eq]
  have one : R 1=⟨lift peek,c.tapeA,c.tapeB,c.headA,c.headB-1⟩ :=by
    change step S c=_
    have row : S c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨lift peek,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩ :=by
      rw [atRet]
      exact literal _ _
    unfold step
    rw [row]
    change (⟨lift peek,overwrite c.tapeA c.headA (c.tapeA c.headA),overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+(-1)⟩ : Configuration (q+E+1) (2*a) b)=_
    rw [echo,echo,Int.add_zero,←Int.sub_eq_add_neg]
  have two : R 2=⟨close,c.tapeA,c.tapeB,c.headA,c.headB⟩ :=by
    change step S (R 1)=_
    rw [one]
    have row : S (lift peek) (c.tapeA c.headA) (c.tapeB (c.headB-1))=⟨close,c.tapeA c.headA,c.tapeB (c.headB-1),.stay,.right⟩ :=
      (texActualEpochSentinelRootSelectorsMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive
        (c.tapeA c.headA) (c.tapeB (c.headB-1))).2.2 code
    unfold step
    dsimp only
    rw [row]
    change (⟨close,overwrite c.tapeA c.headA (c.tapeA c.headA),overwrite c.tapeB (c.headB-1) (c.tapeB (c.headB-1)),c.headA+0,c.headB-1+1⟩ : Configuration (q+E+1) (2*a) b)=_
    have atB : c.headB-1+1=c.headB :=by omega
    rw [echo,echo,Int.add_zero,atB]
  have three : out=⟨unitClose,c.tapeA,c.tapeB,c.headA,c.headB⟩ :=by
    change step S (R 2)=_
    rw [two]
    have row := (texActualEpochSentinelRootSelectorsMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive
      (c.tapeA c.headA) (c.tapeB c.headB)).1
    rw [noToken] at row
    have actualRow : S close (c.tapeA c.headA) (c.tapeB c.headB)=⟨unitClose,c.tapeA c.headA,c.tapeB c.headB,.stay,.stay⟩ :=row
    unfold step
    dsimp only
    rw [actualRow]
    change (⟨unitClose,overwrite c.tapeA c.headA (c.tapeA c.headA),overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+0⟩ : Configuration (q+E+1) (2*a) b)=_
    rw [echo,echo,Int.add_zero,Int.add_zero]
  have distinctRet : lift returned≠lift zero :=fun eq=>retZero (texActualEpochSentinelOldModeInjectiveMaterial opening closing eq)
  have distinctPeek : lift peek≠lift zero :=fun eq=>peekZero (texActualEpochSentinelOldModeInjectiveMaterial opening closing eq)
  have closeApart : close≠lift zero :=by
    intro eq
    have value:=congrArg Fin.val eq
    change q+(24+opening+closing+12+4+2+3)=zero.val at value
    have bound:=zero.isLt
    omega
  refine ⟨one,two,three,?_,?_⟩
  · intro t ht
    rcases (show t=0∨t=1∨t=2 by omega) with rfl|rfl|rfl
    · change c.state≠lift zero
      rw [atRet]
      exact distinctRet
    · rw [one]
      exact distinctPeek
    · rw [two]
      exact closeApart
  · intro t ht
    rcases (show t=0∨t=1∨t=2∨t=3 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨park,right⟩
    · rw [one]; exact ⟨park,left⟩
    · rw [two]; exact ⟨park,right⟩
    · change ownsA out.headA∧ownsB out.headB
      rw [three]
      exact ⟨park,right⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine three returned-root selector ticks, then actual
measured unit close on its literal bank and one real terminal
dispatch. The mounted close is exactly the same P's bank1 and
the successor is its named length-growth entry. No new clock,
different machine or future physical result is postulated.
The measured local cut is supplied by the actual selected close. -/
theorem texActualEpochRootUnitReturnCloseMountedMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (returned peek rootEntry zero producerOld liveOld doneOld : Fin q) (home low : Fin a → Bool)
    (retPeek : returned≠peek) (retZero : returned≠zero) (peekZero : peek≠zero)
    (retProd : returned≠producerOld) (retLive : returned≠liveOld)
    (peekProd : peek≠producerOld) (peekLive : peek≠liveOld)
    (retRow : ∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩)
    (c : Configuration (q+texActualEpochGlobalExtraMaterial opening closing+1) (2*a) b)
    (atRet : c.state=texActualEpochSentinelOldModeMaterial opening closing returned)
    (code : caller (c.tapeB (c.headB-1))=0) (noToken : token (c.tapeB c.headB)=false)
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA) (right : ownsB c.headB) (left : ownsB (c.headB-1)) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let prod:=phaseSpliceOldMode E producerOld
    let live:=phaseSpliceOldMode E liveOld
    let done:=phaseSpliceOldMode E doneOld
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero prod live done home low
    let lift:=@texActualEpochSentinelOldModeMaterial q opening closing
    let DC:=texActualEpochNamedBankMaterial q T 1
    let DG:=texActualEpochNamedBankMaterial q T 4
    let seed : Configuration 12 (2*a) b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let cfg:=fun d : Configuration 12 (2*a) b=>
      (⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DC d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ : Configuration (q+E+1) (2*a) b)
    let closeOut:=run T.unitClose seed 11
    let R:=run S c
    TexEpochMeasuredBankCut T.unitClose seed 11 (11:Fin 12) ownsA ownsB →
    R 3=cfg seed ∧
    (∀ t≤11,R (3+t)=cfg (run T.unitClose seed t)) ∧
    R 15=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry),closeOut.tapeA,closeOut.tapeB,closeOut.headA,closeOut.headB⟩ ∧
    (∀ t<15,(R t).state≠lift zero) ∧
    ∀ t≤15,ownsA (R t).headA ∧ ownsB (R t).headB :=by
  intro E prod live done S lift DC DG seed cfg closeOut R measured
  obtain ⟨_one,_two,three,away,visits⟩:=
    texActualEpochRootUnitReturnCloseSelectorMaterial core caller token T returned peek rootEntry zero producerOld liveOld doneOld home low
      retPeek retZero peekZero retProd retLive peekProd peekLive retRow c atRet code noToken ownsA ownsB park right left
  have first : R 3=cfg seed :=by
    have row : R 3=⟨Fin.castSucc (texActualEpochGlobalUnitCloseModeMaterial q opening closing),c.tapeA,c.tapeB,c.headA,c.headB⟩ :=three
    rw [row]
    rfl
  have localCut : TexEpochMeasuredBankCut DC.table seed 11 DC.terminal ownsA ownsB :=measured
  obtain ⟨closeAll,closeAway,_hit,dispatch,closeOwned⟩:=
    texActualEpochSentinelBankPaidMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low DC
      (texActualEpochNamedBankMemberMaterial q T 1) seed 11 ownsA ownsB localCut
  have shift (t : Nat) : R (3+t)=run S (cfg seed) t :=by
    change run S c (3+t)=_
    rw [texActualRootFreshGuideRunAddMaterial S c 3 t]
    exact congrArg (fun x=>run S x t) first
  have closeRows (t : Nat) (ht : t≤11) : R (3+t)=cfg (run T.unitClose seed t) :=by
    rw [shift]
    exact closeAll t ht
  have next : DC.next=texActualEpochStaticBankModeMaterial DG DG.entry :=
    (texActualEpochNamedBankRoutesMaterial q T).2.2.2.2.2.2.2.2.2.1
  have final : R 15=⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG DG.entry),closeOut.tapeA,closeOut.tapeB,closeOut.headA,closeOut.headB⟩ :=by
    have readback : run S (cfg seed) 12=⟨Fin.castSucc DC.next,closeOut.tapeA,closeOut.tapeB,closeOut.headA,closeOut.headB⟩ :=dispatch
    change R (3+12)=_
    rw [shift,readback,next]
  refine ⟨first,closeRows,final,?_,?_⟩
  · intro t ht
    by_cases early:t<3
    · exact away t early
    · let d:=t-3
      have le : d≤11 :=by dsimp [d]; omega
      have date : t=3+d :=by dsimp [d]; omega
      rw [date,shift]
      exact closeAway d le
  · intro t ht
    by_cases early:t≤3
    · exact visits t early
    · let d:=t-3
      have le : d≤12 :=by dsimp [d]; omega
      have date : t=3+d :=by dsimp [d]; omega
      rw [date,shift]
      exact closeOwned d le

end TwoTapes.Physical.Preparation
