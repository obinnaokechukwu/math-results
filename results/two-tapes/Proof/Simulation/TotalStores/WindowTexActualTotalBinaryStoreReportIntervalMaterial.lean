module
public import WindowTexActualTotalBinaryStorePhysicalReplayCoreMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

def texActualTotalStoreReportIntervalMaterial {V:Type}(report:Nat→V):
    Nat→Nat→List V
  | 0,_=>[]
  | n+1,start=>report start::texActualTotalStoreReportIntervalMaterial report n (start+1)

theorem texActualTotalStoreReportIntervalAppendMaterial {V:Type}(report:Nat→V)(m n start:Nat):
    texActualTotalStoreReportIntervalMaterial report (m+n) start=
      texActualTotalStoreReportIntervalMaterial report m start++
      texActualTotalStoreReportIntervalMaterial report n (start+m) := by
  induction m generalizing start with
  | zero=>simp [texActualTotalStoreReportIntervalMaterial]
  | succ m ih=>
    rw [Nat.succ_add,texActualTotalStoreReportIntervalMaterial,texActualTotalStoreReportIntervalMaterial,List.cons_append,ih]
    have eq:start+1+m=start+(m+1):=by omega
    rw [eq]

theorem texActualTotalStoreExpectedEvenMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    texActualTotalStoreExpectedReportMaterial blank commands (2*n)=
      texActualVirtualPreReport (texActualTotalStoreStageMaterial blank commands n) := by
  have d:(2*n)/2=n:=by omega
  have p:(2*n)%2=0:=by omega
  simp only [texActualTotalStoreExpectedReportMaterial,d,p,ite_true]

theorem texActualTotalStoreExpectedOddMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    let v:=texActualTotalStoreStageMaterial blank commands n
    texActualTotalStoreExpectedReportMaterial blank commands (2*n+1)=
      texActualVirtualPreReport (texActualVirtualRound v
        (texActualTotalStoreFirstActionMaterial blank (commands n) (texActualVirtualPreReport v))) := by
  intro v
  have d:(2*n+1)/2=n:=by omega
  have p:(2*n+1)%2≠0:=by omega
  simp only [texActualTotalStoreExpectedReportMaterial,d,ite_eq_right p,v]

theorem texActualTotalStoreWordReportIntervalMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    texActualTotalStoreReportsMaterial blank commands n=
      texActualTotalStoreReportIntervalMaterial (texActualTotalStoreExpectedReportMaterial blank commands) (2*n) 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [show 2*(n+1)=2*n+2 by omega,texActualTotalStoreReportIntervalAppendMaterial]
    simp only [Nat.zero_add,texActualTotalStoreReportsMaterial,ih]
    rw [texActualTotalStoreReportIntervalMaterial,texActualTotalStoreReportIntervalMaterial,
      texActualTotalStoreExpectedEvenMaterial,texActualTotalStoreExpectedOddMaterial]
    rfl

theorem texActualTotalStoreWordTerminalReportIntervalMaterial {k:Nat}(blank:Fin 3)(commands:Nat→StoreTuple k)(n:Nat):
    texActualTotalStoreReportsMaterial blank commands n++
      [texActualVirtualPreReport (texActualTotalStoreStageMaterial blank commands n)]=
      texActualTotalStoreReportIntervalMaterial (texActualTotalStoreExpectedReportMaterial blank commands) (2*n+1) 0 := by
  rw [texActualTotalStoreReportIntervalAppendMaterial,texActualTotalStoreWordReportIntervalMaterial]
  simp only [Nat.zero_add,texActualTotalStoreReportIntervalMaterial,texActualTotalStoreExpectedEvenMaterial]

end TwoTapes.Physical.Preparation
