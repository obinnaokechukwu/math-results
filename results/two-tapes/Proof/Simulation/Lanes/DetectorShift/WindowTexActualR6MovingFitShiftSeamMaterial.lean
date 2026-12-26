module
public import WindowTexActualR6CoreMovingFitShiftExactRowsMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Whole physical configuration embedding, changing only its finite
control state. -/
def texActualMovingRetagCfgMaterial {n Q a b : Nat} (output : Fin n→Fin Q)
    (d : Configuration n a b) : Configuration Q a b :=
  ⟨output d.state,d.tapeA,d.tapeB,d.headA,d.headB⟩

/-- Exact producing retag on all paid prefixes. An actual local
first-terminal proof licenses the rows before the terminal, and
the producing row itself already changes the control target.
No additional stationary transition is inserted. -/
theorem texActualMovingProducingRetagRunMaterial {n Q a b : Nat}
    (L : Table n a b) (S : Table Q a b) (mode output : Fin n→Fin Q)
    (c : Configuration n a b) (cut : Nat)
    (rows : ∀ i x y,let row:=L i x y
      S (mode i) x y=⟨output row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (before : ∀ t<cut,output (run L c t).state=mode (run L c t).state) :
    ∀ t≤cut,run S (texActualMovingRetagCfgMaterial output c) t=
      texActualMovingRetagCfgMaterial output (run L c t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht' : t<cut := ht
    have prior:=ih (Nat.le_of_lt ht')
    change step S (run S (texActualMovingRetagCfgMaterial output c) t)=texActualMovingRetagCfgMaterial output (step L (run L c t))
    rw [prior]
    let d:=run L c t
    change step S (texActualMovingRetagCfgMaterial output d)=texActualMovingRetagCfgMaterial output (step L d)
    have ordinary : output d.state=mode d.state := before t ht'
    have row:=rows d.state (d.tapeA d.headA) (d.tapeB d.headB)
    unfold texActualMovingRetagCfgMaterial step
    dsimp only
    rw [ordinary,row]

/-- Actual fixed all-lane seed preserves both heads, both physical
tapes, and the initial finite mode value, independent of bank count. -/
theorem texActualMovingLaneSeedFieldsMaterial {q a b : Nat}
    (c : Configuration q a b) (n : Nat) :
    (texActualFixedLanePrefixSeedMaterial c n).state.val=c.state.val ∧
    (texActualFixedLanePrefixSeedMaterial c n).tapeA=c.tapeA ∧
    (texActualFixedLanePrefixSeedMaterial c n).tapeB=c.tapeB ∧
    (texActualFixedLanePrefixSeedMaterial c n).headA=c.headA ∧
    (texActualFixedLanePrefixSeedMaterial c n).headB=c.headB := by
  induction n with
  | zero =>
    refine ⟨?_,rfl,rfl,rfl,rfl⟩
    change q*0+c.state.val=c.state.val
    simp only [Nat.mul_zero,Nat.zero_add]
  | succ n ih =>
    change (texActualFixedLanePrefixSeedMaterial c n).state.val=c.state.val ∧
      (texActualFixedLanePrefixSeedMaterial c n).tapeA=c.tapeA ∧
      (texActualFixedLanePrefixSeedMaterial c n).tapeB=c.tapeB ∧
      (texActualFixedLanePrefixSeedMaterial c n).headA=c.headA ∧
      (texActualFixedLanePrefixSeedMaterial c n).headB=c.headB
    exact ih

theorem texActualMovingRunAddMaterial {q a b : Nat}
    (S : Table q a b) (c : Configuration q a b) (first tail : Nat) :
    run S c (first+tail)=run S (run S c first) tail := by
  induction tail with
  | zero => rfl
  | succ t ih =>
    change step S (run S c (first+t))=step S (run S (run S c first) t)
    rw [ih]

/-- The genuine passed detector output is already the physical shift
entry on the producing tick. Its retagged global configuration agrees
word-for-word and head-for-head with the actual 73k shift seed obtained
by viewing the reached detector terminal. This is not a hypothesized
future shifted W chart. -/
theorem texActualR6MovingPassedFitShiftSeamMaterial {q k a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (d : Configuration (texActualDetectorAllFitCount k) a b)
    (passed : d.state=texActualDetectorAllFitPassStop k) :
    let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch false) d
    let z:=phaseSpliceView (0:Fin 73) tested
    let seed:=texActualFixedLanePrefixSeedMaterial z (k-1)
    texActualMovingRetagCfgMaterial (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth) d=
      texActualMovingRetagCfgMaterial (texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth) seed := by
  intro tested z seed
  have fields:=texActualMovingLaneSeedFieldsMaterial z (k-1)
  have mode : seed.state=texActualR6MovingShiftLaunchMaterial k := by
    apply Fin.ext
    exact fields.1
  have ordinary : texActualR6MovingShiftLaunchMaterial k≠texOriginalActualAllSuccessfulShiftStop k := by
    intro eq
    have val:=congrArg Fin.val eq
    change 0=73*(k-1)+72 at val
    omega
  have exits:=texActualR6MovingFitShiftOutputModesMaterial q W fitWidth shiftWidth postWidth
  have passMode : texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth d.state=
      texActualR6MovingShiftModeMaterial q W shiftWidth (texActualR6MovingShiftLaunchMaterial k) :=
    (congrArg (texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth) passed).trans exits.1
  have shiftMode : texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth seed.state=
      texActualR6MovingShiftModeMaterial q W shiftWidth (texActualR6MovingShiftLaunchMaterial k) :=
    (congrArg (texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth) mode).trans (exits.2.2.2.2 _ ordinary)
  change (⟨texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth d.state,d.tapeA,d.tapeB,d.headA,d.headB⟩ :
      Configuration (q+texActualR6CoreExtraMaterial W) a b)=
    ⟨texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth seed.state,seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩
  have aEq : seed.tapeA=d.tapeA := fields.2.1
  have bEq : seed.tapeB=d.tapeB := fields.2.2.1
  have haEq : seed.headA=d.headA := fields.2.2.2.1
  have hbEq : seed.headB=d.headB := fields.2.2.2.2
  rw [passMode,shiftMode,aEq,bEq,haEq,hbEq]

end TwoTapes.Physical.Preparation
