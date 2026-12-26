module
public import WindowTexActualTotalBinaryStoreParallelRoundsMaterial
public import WindowTexActualVirtualRunBlockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- A mathematical certificate of the actual reached virtual state.
The implementing control needs only the current pre-report and the
current command latch, not this unbounded record. -/
def texActualTotalStoreStageMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k):
    Nat→TexActualVirtualRecordMaterial k 3
  | 0=>texActualTotalStoreInitialMaterial k blank
  | n+1=>
    let v:=texActualTotalStoreStageMaterial blank commands n
    let mid:=texActualVirtualRound v (texActualTotalStoreFirstActionMaterial blank (commands n) (texActualVirtualPreReport v))
    texActualVirtualRound mid (texActualTotalStoreSecondActionMaterial blank (commands n) (texActualVirtualPreReport mid))

def texActualTotalStoreLogicalStageMaterial {k:Nat}(commands:Nat→StoreTuple k):
    Nat→Fin k→List Bool
  | 0=>fun _=>[]
  | n+1=>fun i=>originalVirtualStoreStackNext (commands n i) (texActualTotalStoreLogicalStageMaterial commands n i)

/-- The literal command source selected by the deterministic finite
feedback port. Each command is consulted once, and its two actions
are computed from exactly the appropriate reached pre-report. -/
def texActualTotalStoreCompiledSourceMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k):
    CommandSchedule (OriginalPaperParallelAction k (Fin 3)) :=
  fun date=>
    let n:=date/2
    let v:=texActualTotalStoreStageMaterial blank commands n
    let first:=texActualTotalStoreFirstActionMaterial blank (commands n) (texActualVirtualPreReport v)
    if date%2=0 then some first
    else some (texActualTotalStoreSecondActionMaterial blank (commands n) (texActualVirtualPreReport (texActualVirtualRound v first)))

def texActualTotalStoreReportsMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k):
    Nat→List (Fin k→Fin 3)
  | 0=>[]
  | n+1=>
    let v:=texActualTotalStoreStageMaterial blank commands n
    let mid:=texActualVirtualRound v (texActualTotalStoreFirstActionMaterial blank (commands n) (texActualVirtualPreReport v))
    texActualTotalStoreReportsMaterial blank commands n++[texActualVirtualPreReport v,texActualVirtualPreReport mid]

theorem texActualTotalStoreCompiledSourceEvenMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    texActualTotalStoreCompiledSourceMaterial blank commands (2*n)=
      some (texActualTotalStoreFirstActionMaterial blank (commands n) (texActualVirtualPreReport (texActualTotalStoreStageMaterial blank commands n))) := by
  have d:(2*n)/2=n:=by omega
  have p:(2*n)%2=0:=by omega
  simp only [texActualTotalStoreCompiledSourceMaterial,d,p,ite_true]

theorem texActualTotalStoreCompiledSourceOddMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    let v:=texActualTotalStoreStageMaterial blank commands n
    let mid:=texActualVirtualRound v (texActualTotalStoreFirstActionMaterial blank (commands n) (texActualVirtualPreReport v))
    texActualTotalStoreCompiledSourceMaterial blank commands (2*n+1)=
      some (texActualTotalStoreSecondActionMaterial blank (commands n) (texActualVirtualPreReport mid)) := by
  intro v mid
  have d:(2*n+1)/2=n:=by omega
  have p:(2*n+1)%2≠0:=by omega
  simp only [texActualTotalStoreCompiledSourceMaterial,d,ite_eq_right p,v,mid]

theorem texActualTotalStoreCompiledSourceTotalMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    ∃ cmd,texActualTotalStoreCompiledSourceMaterial blank commands n=some cmd := by
  unfold texActualTotalStoreCompiledSourceMaterial
  split <;> exact ⟨_,rfl⟩

/-- The same actual virtual run, at the exact clock 2*n, produces
the two real pre-reports per command. The source is not re-elected. -/
theorem texActualTotalStoreWordRunMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    texActualVirtualRun (texActualTotalStoreCompiledSourceMaterial blank commands) (2*n) 0
      (texActualTotalStoreInitialMaterial k blank)=
      some (texActualTotalStoreStageMaterial blank commands n,texActualTotalStoreReportsMaterial blank commands n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let source:=texActualTotalStoreCompiledSourceMaterial blank commands
    let v:=texActualTotalStoreStageMaterial blank commands n
    let first:=texActualTotalStoreFirstActionMaterial blank (commands n) (texActualVirtualPreReport v)
    let mid:=texActualVirtualRound v first
    let second:=texActualTotalStoreSecondActionMaterial blank (commands n) (texActualVirtualPreReport mid)
    let finish:=texActualVirtualRound mid second
    have a:source (0+2*n)=some first:=by
      simpa only [Nat.zero_add] using texActualTotalStoreCompiledSourceEvenMaterial blank commands n
    have b:source ((0+2*n)+1)=some second:=by
      simpa only [Nat.zero_add] using texActualTotalStoreCompiledSourceOddMaterial blank commands n
    have one:texActualVirtualRun source 1 ((0+2*n)+1) mid=some (finish,[texActualVirtualPreReport mid]):=
      texActualVirtualRunSucc source 0 ((0+2*n)+1) mid finish second [] b rfl
    have pair:texActualVirtualRun source 2 (0+2*n) v=some (finish,[texActualVirtualPreReport v,texActualVirtualPreReport mid]):=
      texActualVirtualRunSucc source 1 (0+2*n) v finish first [texActualVirtualPreReport mid] a one
    have joined:=texActualVirtualRunJoin source (2*n) 2 0 (texActualTotalStoreInitialMaterial k blank) v finish
      (texActualTotalStoreReportsMaterial blank commands n) [texActualVirtualPreReport v,texActualVirtualPreReport mid] ih pair
    rw [show 2*(n+1)=2*n+2 by omega]
    exact joined

/-- All command words, without a nonempty premise. The frame holds
at every attained stage, and the first actual pre-report at that
stage gives its literal total store reply. -/
theorem texActualTotalStoreWordFrameMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    TexActualTotalStoreParallelFrameMaterial blank (texActualTotalStoreStageMaterial blank commands n)
      (texActualTotalStoreLogicalStageMaterial commands n) := by
  induction n with
  | zero => exact texActualTotalStoreInitialFrameMaterial k blank
  | succ n ih =>
    exact (texActualTotalStoreParallelTwoRoundsMaterial blank (texActualTotalStoreStageMaterial blank commands n)
      (texActualTotalStoreLogicalStageMaterial commands n) (commands n) ih).1

theorem texActualTotalStoreWordReplyMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    texActualTotalStoreReplyMaterial blank (commands n) (texActualVirtualPreReport (texActualTotalStoreStageMaterial blank commands n))=
      (fun i=>originalVirtualStoreLogicalReply (commands n i) (texActualTotalStoreLogicalStageMaterial commands n i)) := by
  exact (texActualTotalStoreParallelTwoRoundsMaterial blank (texActualTotalStoreStageMaterial blank commands n)
    (texActualTotalStoreLogicalStageMaterial commands n) (commands n) (texActualTotalStoreWordFrameMaterial blank commands n)).2

end TwoTapes.Physical.Preparation
