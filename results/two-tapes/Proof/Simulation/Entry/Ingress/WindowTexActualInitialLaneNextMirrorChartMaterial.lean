module
public import WindowTexActualInitialLaneWAndSignGuideCustodyMaterial
public import WindowTexActualEpochMirrorHighDeposit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The true next mirror conjunction from actual independent
D-left/high and W guide updates. A current sign write lies in
the genuine W corridor away from its physical left and mirror,
so it cannot create a false mirror. Only the actual last-lane
clear erases the unique marker. No fresh marker is inferred
from a state, pose, logical data, or a stale guide. -/
theorem texActualInitialLaneNextMirrorChartMaterial {b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (before final : Int→Fin (TexEpochRecordGuideSize r*b))
    (Dp W mirror sign : Int) (L : Nat) (Lp : 0<L) (negative lastLane : Bool)
    (adjacent : W=Dp+Int.ofNat (4*L+1))
    (signLo : W<sign) (signHi : sign<mirror)
    (oldUnique : ∀ z,Dp≤z → z≤mirror → texEpochMirrorHighMarker G hg (before z)=decide (z=mirror))
    (oldWLeft : ∀ z,W≤z → z<mirror → texEpochRecordLeftRead hg (before z)=decide (z=W))
    (dLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (final (Dp+Int.ofNat i))=decide (i=0))
    (dHigh : ∀ i≤4*L,texEpochLaneGuideRead G hg (final (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (wLeft : ∀ z,W≤z → z≤mirror → texEpochRecordLeftRead hg (final z)=
      (if z=mirror∧lastLane=true then false else texEpochRecordLeftRead hg (before z)))
    (wExtra : ∀ z,W≤z → z≤mirror → texEpochLaneGuideRead G hg (final z) (Fin.last k)=
      (if z=sign then negative else if z=mirror∧lastLane=true then false else texEpochLaneGuideRead G hg (before z) (Fin.last k))) :
    ∀ z,Dp≤z → z≤mirror → texEpochMirrorHighMarker G hg (final z)=
      (if lastLane then false else decide (z=mirror)) := by
  intro z hlo hhi
  by_cases inD : z≤Dp+Int.ofNat (4*L)
  · let i:=(z-Dp).toNat
    have cast : (i:Int)=z-Dp := Int.toNat_of_nonneg (by omega)
    have iCap : i≤4*L := by
      apply Int.ofNat_le.mp
      change z≤Dp+((4*L:Nat):Int) at inD
      rw [cast]
      omega
    have addr : z=Dp+Int.ofNat i := by change z=Dp+(i:Int); rw [cast]; omega
    have dBefore : Dp+Int.ofNat (4*L)<W := by rw [adjacent]; exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) Dp
    have noMirror : z≠mirror := ne_of_lt ((inD.trans_lt dBefore).trans (signLo.trans signHi))
    unfold texEpochMirrorHighMarker
    rw [addr,dLeft i iCap,dHigh i iCap]
    by_cases zero : i=0
    · have notEnd : i≠4*L := by omega
      rw [decide_eq_false notEnd,Bool.and_false]
      have away : Dp+Int.ofNat i≠mirror := by rw [←addr]; exact noMirror
      rw [decide_eq_false away]
      cases lastLane <;> rfl
    · rw [decide_eq_false zero]
      have away : Dp+Int.ofNat i≠mirror := by rw [←addr]; exact noMirror
      rw [decide_eq_false away]
      cases lastLane <;> rfl
  · have wLo : W≤z := by
      rw [adjacent]
      have above : Dp+Int.ofNat (4*L)<z := lt_of_not_ge inD
      simp only [Int.ofNat_eq_natCast,Int.natCast_add] at above ⊢
      omega
    unfold texEpochMirrorHighMarker
    rw [wLeft z wLo hhi,wExtra z wLo hhi]
    by_cases atSign : z=sign
    · have away : z≠mirror := by rw [atSign]; exact ne_of_lt signHi
      have notW : z≠W := by rw [atSign]; exact ne_of_gt signLo
      have oldL : texEpochRecordLeftRead hg (before z)=false :=
        (oldWLeft z wLo (by rw [atSign]; exact signHi)).trans (decide_eq_false notW)
      have noClear : ¬(z=mirror∧lastLane=true) := fun h=>away h.1
      rw [ite_eq_right noClear,ite_eq_left atSign,oldL,decide_eq_false away]
      cases lastLane <;> rfl
    · by_cases atMirror : z=mirror
      · have oldM := oldUnique z hlo hhi
        unfold texEpochMirrorHighMarker at oldM
        rw [decide_eq_true atMirror] at oldM
        rw [ite_eq_right atSign]
        cases lastLane with
        | false=>
          have noClear : ¬(z=mirror∧false=true) := fun h=>Bool.noConfusion h.2
          rw [ite_eq_right noClear,ite_eq_right noClear,decide_eq_true atMirror]
          exact oldM
        | true=>
          have yesClear : z=mirror∧true=true := ⟨atMirror,rfl⟩
          rw [ite_eq_left yesClear,ite_eq_left yesClear]
          rfl
      · have oldM := oldUnique z hlo hhi
        unfold texEpochMirrorHighMarker at oldM
        rw [decide_eq_false atMirror] at oldM
        have noClear : ¬(z=mirror∧lastLane=true) := fun h=>atMirror h.1
        rw [ite_eq_right atSign,ite_eq_right noClear,ite_eq_right noClear,decide_eq_false atMirror]
        cases lastLane <;> exact oldM

end TwoTapes.Physical.Preparation
