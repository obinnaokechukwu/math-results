module
public import WindowTexActualEpochSentinelNamedAdjacentBanksMaterial
public import WindowTexActualEpochSentinelRootSelectorsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The four actual consecutive positive epoch opening banks:
growRuler, positiveOpen, growHeader, caller author, with each
real interbank terminal dispatch paid once; finally the existing
positive launch selector reads the actual authored header token
and goes to the literal root entry. Every cut is the measured
local bank at the exact previous output, not an independently
elected seed. No extra transition or omitted terminal tick. -/
theorem texActualEpochPositiveFourBanksLaunchMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (peek rootEntry zero producerOld liveOld doneOld : Fin q) (home low : Fin a → Bool)
    (peekProd : peek≠producerOld) (peekLive : peek≠liveOld) :
    let DG:=texActualEpochNamedBankMaterial q T 4
    let DP:=texActualEpochNamedBankMaterial q T 2
    let DH:=texActualEpochNamedBankMaterial q T 5
    let DA:=texActualEpochNamedBankMaterial q T 7
    ∀ (c : Configuration DG.size (2*a) b) (growPaid openPaid seekPaid : Nat)
      (ownsA ownsB : Int→Prop),
    TexEpochMeasuredBankCut DG.table c growPaid DG.terminal ownsA ownsB →
    let growOut:=run DG.table c growPaid
    let posSeed : Configuration DP.size (2*a) b:=⟨DP.entry,growOut.tapeA,growOut.tapeB,growOut.headA,growOut.headB⟩
    TexEpochMeasuredBankCut DP.table posSeed openPaid DP.terminal ownsA ownsB →
    let posOut:=run DP.table posSeed openPaid
    let seekSeed : Configuration DH.size (2*a) b:=⟨DH.entry,posOut.tapeA,posOut.tapeB,posOut.headA,posOut.headB⟩
    TexEpochMeasuredBankCut DH.table seekSeed seekPaid DH.terminal ownsA ownsB →
    let seekOut:=run DH.table seekSeed seekPaid
    let authSeed : Configuration DA.size (2*a) b:=⟨DA.entry,seekOut.tapeA,seekOut.tapeB,seekOut.headA,seekOut.headB⟩
    TexEpochMeasuredBankCut DA.table authSeed 2 DA.terminal ownsA ownsB →
    let authOut:=run DA.table authSeed 2
    token (authOut.tapeB authOut.headB)=true →
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero
      (phaseSpliceOldMode E producerOld) (phaseSpliceOldMode E liveOld) (phaseSpliceOldMode E doneOld) home low
    let cfgG:=fun d : Configuration DG.size (2*a) b=>(⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DG d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ : Configuration (q+E+1) (2*a) b)
    let cfgH:=fun d : Configuration DH.size (2*a) b=>(⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DH d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ : Configuration (q+E+1) (2*a) b)
    let seed:=cfgG c
    let firstPaid:=growPaid+1+(openPaid+1)
    let throughAuthor:=firstPaid+(seekPaid+1+(2+1))
    let R:=run S seed
    let out:=R (throughAuthor+1)
    R firstPaid=cfgH seekSeed ∧
    R throughAuthor=⟨Fin.castSucc (texActualEpochGlobalLaunchModeMaterial q opening closing),authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩ ∧
    out=⟨texActualEpochSentinelOldModeMaterial opening closing rootEntry,authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩ ∧
    (∀ t<throughAuthor+1,(R t).state≠texActualEpochSentinelOldModeMaterial opening closing zero) ∧
    ∀ t≤throughAuthor+1,ownsA (R t).headA ∧ ownsB (R t).headB :=by
  intro DG DP DH DA c growPaid openPaid seekPaid ownsA ownsB growCut growOut posSeed posCut posOut seekSeed seekCut seekOut authSeed authCut authOut header
    E S cfgG cfgH seed firstPaid throughAuthor R out
  have routes:=texActualEpochNamedBankRoutesMaterial q T
  have growNext : DG.next=texActualEpochStaticBankModeMaterial DP DP.entry :=routes.2.2.2.2.2.2.2.2.2.2.2.2.1
  have posNext : DP.next=texActualEpochStaticBankModeMaterial DH DH.entry :=routes.2.2.2.2.2.2.2.2.2.2.1
  have seekNext : DH.next=texActualEpochStaticBankModeMaterial DA DA.entry :=routes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have authorNext : DA.next=texActualEpochGlobalLaunchModeMaterial q opening closing :=routes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have first:=texActualEpochSentinelNamedAdjacentBanksMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low
    4 2 c growPaid openPaid ownsA ownsB growNext growCut posCut
  have firstHit : R firstPaid=cfgH seekSeed :=by
    have h : R firstPaid=⟨Fin.castSucc DP.next,posOut.tapeA,posOut.tapeB,posOut.headA,posOut.headB⟩:=first.2.2.2.1
    rw [h,posNext]
  have second:=texActualEpochSentinelNamedAdjacentBanksMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low
    5 7 seekSeed seekPaid 2 ownsA ownsB seekNext seekCut authCut
  have shift (t : Nat) : R (firstPaid+t)=run S (cfgH seekSeed) t :=by
    change run S seed (firstPaid+t)=_
    rw [texActualRootFreshGuideRunAddMaterial S seed firstPaid t]
    exact congrArg (fun x=>run S x t) firstHit
  have prelaunch : R throughAuthor=⟨Fin.castSucc (texActualEpochGlobalLaunchModeMaterial q opening closing),authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩ :=by
    have h : run S (cfgH seekSeed) (seekPaid+1+(2+1))=⟨Fin.castSucc DA.next,authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩:=second.2.2.2.1
    change R (firstPaid+(seekPaid+1+(2+1)))=_
    rw [shift,h,authorNext]
  have launchApart : Fin.castSucc (texActualEpochGlobalLaunchModeMaterial q opening closing)≠texActualEpochSentinelOldModeMaterial opening closing zero :=by
    intro eq
    have value:=congrArg Fin.val eq
    change q+(24+opening+closing+12+4+2+3+1)=zero.val at value
    have room:=zero.isLt
    omega
  have row :=(texActualEpochSentinelRootSelectorsMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low
    peekProd peekLive (authOut.tapeA authOut.headA) (authOut.tapeB authOut.headB)).2.1
  rw [header] at row
  have launchRow : S (Fin.castSucc (texActualEpochGlobalLaunchModeMaterial q opening closing))
    (authOut.tapeA authOut.headA) (authOut.tapeB authOut.headB)=
    ⟨texActualEpochSentinelOldModeMaterial opening closing rootEntry,authOut.tapeA authOut.headA,authOut.tapeB authOut.headB,.stay,.stay⟩ :=row
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w :=by
    funext t
    by_cases eq:t=z <;> simp [overwrite,eq]
  have final : out=⟨texActualEpochSentinelOldModeMaterial opening closing rootEntry,authOut.tapeA,authOut.tapeB,authOut.headA,authOut.headB⟩ :=by
    change step S (R throughAuthor)=_
    rw [prelaunch]
    unfold step
    dsimp only
    rw [launchRow]
    change (⟨texActualEpochSentinelOldModeMaterial opening closing rootEntry,
      overwrite authOut.tapeA authOut.headA (authOut.tapeA authOut.headA),
      overwrite authOut.tapeB authOut.headB (authOut.tapeB authOut.headB),
      authOut.headA+0,authOut.headB+0⟩ : Configuration (q+E+1) (2*a) b)=_
    rw [echo,echo,Int.add_zero,Int.add_zero]
  have ownership (t : Nat) (ht : t≤throughAuthor) : ownsA (R t).headA∧ownsB (R t).headB :=by
    by_cases before:t≤firstPaid
    · exact first.2.2.2.2.2 t before
    · let d:=t-firstPaid
      have bound : d≤seekPaid+1+(2+1) :=by dsimp [d,throughAuthor] at *; omega
      have date : t=firstPaid+d :=by dsimp [d]; omega
      rw [date,shift]
      exact second.2.2.2.2.2 d bound
  refine ⟨firstHit,prelaunch,final,?_,?_⟩
  · intro t ht
    by_cases before:t<firstPaid
    · exact first.2.2.2.2.1 t before
    · by_cases last:t=throughAuthor
      · rw [last,prelaunch]
        exact launchApart
      · let d:=t-firstPaid
        have bound : d<seekPaid+1+(2+1) :=by dsimp [d,throughAuthor] at *; omega
        have date : t=firstPaid+d :=by dsimp [d]; omega
        rw [date,shift]
        exact second.2.2.2.2.1 d bound
  · intro t ht
    by_cases before:t≤throughAuthor
    · exact ownership t before
    · have date : t=throughAuthor+1 :=by omega
      rw [date]
      change ownsA out.headA∧ownsB out.headB
      rw [final]
      have own:=ownership throughAuthor le_rfl
      rw [prelaunch] at own
      exact own

end TwoTapes.Physical.Preparation
