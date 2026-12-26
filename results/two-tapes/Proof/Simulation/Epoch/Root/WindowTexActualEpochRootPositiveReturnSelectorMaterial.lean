module
public import WindowTexActualEpochSentinelRootSelectorsMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual returned positive root is not the nonroot caller: its
already-authored zero code at Bparent-1 routes to the epoch close
selector and returns the head to Bparent. The actual present positive
header chooses the literal forward-header bank. All three real paid rows echo
both tapes. The supplied returned row law is a literal static
core instruction (the selected R6 core has it), not a run or
unproved physical arrival. -/
theorem texActualEpochRootPositiveReturnSelectorMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (returned peek rootEntry zero producerOld liveOld doneOld : Fin q) (home low : Fin a → Bool)
    (retPeek : returned≠peek) (retZero : returned≠zero) (peekZero : peek≠zero)
    (retProd : returned≠producerOld) (retLive : returned≠liveOld)
    (peekProd : peek≠producerOld) (peekLive : peek≠liveOld)
    (retRow : ∀ x y,core returned x y=⟨peek,x,y,.stay,.left⟩)
    (c : Configuration (q+texActualEpochGlobalExtraMaterial opening closing+1) (2*a) b)
    (atRet : c.state=texActualEpochSentinelOldModeMaterial opening closing returned)
    (code : caller (c.tapeB (c.headB-1))=0) (hasToken : token (c.tapeB c.headB)=true)
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA) (right : ownsB c.headB) (left : ownsB (c.headB-1)) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let prod:=phaseSpliceOldMode E producerOld
    let live:=phaseSpliceOldMode E liveOld
    let done:=phaseSpliceOldMode E doneOld
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero prod live done home low
    let lift:=@texActualEpochSentinelOldModeMaterial q opening closing
    let close:=Fin.castSucc (texActualEpochGlobalCloseModeMaterial q opening closing)
    let forwardHeader:=Fin.castSucc (texActualEpochGlobalHeaderForwardModeMaterial q opening closing)
    let R:=run S c
    let out:=R 3
    R 1=⟨lift peek,c.tapeA,c.tapeB,c.headA,c.headB-1⟩ ∧
    R 2=⟨close,c.tapeA,c.tapeB,c.headA,c.headB⟩ ∧
    out=⟨forwardHeader,c.tapeA,c.tapeB,c.headA,c.headB⟩ ∧
    (∀ t<3,(R t).state≠lift zero) ∧
    ∀ t≤3,ownsA (R t).headA ∧ ownsB (R t).headB :=by
  intro E prod live done S lift close forwardHeader R out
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
  have three : out=⟨forwardHeader,c.tapeA,c.tapeB,c.headA,c.headB⟩ :=by
    change step S (R 2)=_
    rw [two]
    have row := (texActualEpochSentinelRootSelectorsMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive
      (c.tapeA c.headA) (c.tapeB c.headB)).1
    rw [hasToken] at row
    have actualRow : S close (c.tapeA c.headA) (c.tapeB c.headB)=⟨forwardHeader,c.tapeA c.headA,c.tapeB c.headB,.stay,.stay⟩ :=row
    unfold step
    dsimp only
    rw [actualRow]
    change (⟨forwardHeader,overwrite c.tapeA c.headA (c.tapeA c.headA),overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+0⟩ : Configuration (q+E+1) (2*a) b)=_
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
