module
public import WindowTexActualSignedLaneMeasuredBranchJoinMaterial
public import WindowTexActualSelectedAllLaneDistinctHighFactoryMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact canonical terminal mode embeddings and physical pose of the actual
selected signed suffix; isolated from the huge physical receipt context. -/
theorem texActualInitialLaneNamedBranchJoinMaterial {k a b : Nat}
    (order : Table 13 a b) (forward backward : Table (texActualR6LaneSuffixCountMaterial k) a b)
    (c : Configuration 13 a b) (p d : Nat) (dp : 0<d)
    (ownsA ownsB : Int→Prop) (negative : Bool)
    (earlier : ∀ t<p,(run order c t).state≠8 ∧ (run order c t).state≠10 ∧ (run order c t).state≠12)
    (picked : if negative then (run order c p).state=12 else
      (run order c p).state=8∨(run order c p).state=10)
    (visits : ∀ t≤p,ownsA (run order c t).headA ∧ ownsB (run order c t).headB) :
    let n:=texActualR6LaneSuffixCountMaterial k
    let launch : Fin n:=⟨0,by dsimp [n,texActualR6LaneSuffixCountMaterial]; omega⟩
    let stop : Fin n:=⟨n-1,by dsimp [n,texActualR6LaneSuffixCountMaterial]; omega⟩
    TexEpochMeasuredBankCut (if negative then backward else forward)
      (phaseSpliceView launch (run order c p)) d stop ownsA ownsB →
    let front:=texActualEitherTerminalSpliceMaterial order forward (8:Fin 13) 10 launch
    let full:=phaseSpliceTable front backward (⟨12,by omega⟩ : Fin (13+n)) launch
    let seed:=phaseSpliceOldCfg n (phaseSpliceOldCfg n c)
    let R:=run full seed
    let out:=run (if negative then backward else forward) (phaseSpliceView launch (run order c p)) d
    ((R (p+d)).state=texActualR6LaneForwardStopMaterial k∨(R (p+d)).state=texActualR6LaneNegativeStopMaterial k) ∧
    (∀ t<p+d,(R t).state≠texActualR6LaneForwardStopMaterial k∧(R t).state≠texActualR6LaneNegativeStopMaterial k) ∧
    (∀ t≤p+d,ownsA (R t).headA∧ownsB (R t).headB) ∧
    (R (p+d)).tapeA=out.tapeA ∧ (R (p+d)).tapeB=out.tapeB ∧
    (R (p+d)).headA=out.headA ∧ (R (p+d)).headB=out.headB := by
  intro n launch stop measured front full seed R out
  obtain ⟨joined,terminal,first,owned⟩:=texActualSignedLaneMeasuredBranchJoinMaterial order forward backward launch stop c
    p d dp ownsA ownsB negative earlier picked visits measured
  have nPos : 0<n := by dsimp [n,texActualR6LaneSuffixCountMaterial]; omega
  have fStop : phaseSpliceOldMode n (phaseSpliceNewMode 13 stop)=texActualR6LaneForwardStopMaterial k := by
    apply Fin.ext
    change 13+(n-1)=13+n-1
    omega
  have bStop : phaseSpliceNewMode (13+n) stop=texActualR6LaneNegativeStopMaterial k := by
    apply Fin.ext
    change 13+n+(n-1)=13+n+n-1
    omega
  rw [fStop,bStop] at terminal first
  have exactJoined : R (p+d)=(if negative then phaseSpliceNewCfg (13+n) out else
      phaseSpliceOldCfg n (phaseSpliceNewCfg 13 out)) := joined
  refine ⟨terminal,first,owned,?_⟩
  rw [exactJoined]
  cases negative <;> exact ⟨rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
