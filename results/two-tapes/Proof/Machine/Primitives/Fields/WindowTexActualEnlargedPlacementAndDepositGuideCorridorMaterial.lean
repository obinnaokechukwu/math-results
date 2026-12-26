module
public import WindowTexActualR6EnlargedCleanGuidedStartupIndexedChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact full W corridor below mirror-high. The genuinely
authored W interval and the separately authored physical
deposit are joined by their real common address B0; no
unstated guide clearance on the short deposit is inferred
from the marker conjunction. -/
theorem texActualEnlargedPlacementAndDepositGuideCorridorMaterial {b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g)
    (tape : Int→Fin (TexEpochRecordGuideSize g*b)) (W B0 mirror : Int) (m : Nat)
    (mp : 0<m) (room : W+Int.ofNat (6*m)<B0) (layout : B0+Int.ofNat (m-1)=mirror)
    (localW : ∀ z,W≤z→z<B0→
      texEpochRecordLeftRead hg (tape z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg (tape z) l=decide (l=Fin.last k ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg (tape z)=false)
    (deposit : ∀ i<m,let z:=B0+Int.ofNat i
      texEpochRecordLeftRead hg (tape z)=decide (i+1=m) ∧
      (∀ l,texEpochLaneGuideRead D hg (tape z) l=(decide (l=Fin.last k)&&decide (i+1=m))) ∧
      texEpochMirrorHighMarker D hg (tape z)=decide (i+1=m)) :
    (∀ z,W≤z→z<mirror→
      texEpochRecordLeftRead hg (tape z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg (tape z) l=decide (l=Fin.last k ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg (tape z)=false) ∧
    (texEpochRecordLeftRead hg (tape mirror)=true ∧
      (∀ l,texEpochLaneGuideRead D hg (tape mirror) l=decide (l=Fin.last k)) ∧
      texEpochMirrorHighMarker D hg (tape mirror)=true) := by
  have Wbelow : W<B0 := by
    have nonneg : 0≤Int.ofNat (6*m) := Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  refine ⟨?_,?_⟩
  · intro z lo hi
    by_cases below : z<B0
    · exact localW z lo below
    · let i:=(z-B0).toNat
      have cast : Int.ofNat i=z-B0 := Int.toNat_of_nonneg (by omega)
      have addr : z=B0+Int.ofNat i := by rw [cast]; omega
      have weak : i<m-1 := by
        have h : B0+Int.ofNat i<B0+Int.ofNat (m-1) := by rw [←addr,layout]; exact hi
        exact Int.ofNat_lt.mp (Int.lt_of_add_lt_add_left h)
      have inside : i<m := by omega
      have notLast : i+1≠m := by omega
      have notLeft : z≠W := by omega
      have notHigh : z≠W+Int.ofNat (6*m) := by omega
      have fields:=deposit i inside
      change texEpochRecordLeftRead hg (tape (B0+Int.ofNat i))=decide (i+1=m) ∧
        (∀ l,texEpochLaneGuideRead D hg (tape (B0+Int.ofNat i)) l=(decide (l=Fin.last k)&&decide (i+1=m))) ∧
        texEpochMirrorHighMarker D hg (tape (B0+Int.ofNat i))=decide (i+1=m) at fields
      rw [←addr] at fields
      refine ⟨fields.1.trans (by simp [notLast,notLeft]),?_,fields.2.2.trans (decide_eq_false notLast)⟩
      intro l
      apply (fields.2.1 l).trans
      have notBoth : ¬(l=Fin.last k ∧ z=W+Int.ofNat (6*m)) := fun H=>notHigh H.2
      rw [decide_eq_false notLast,Bool.and_false,decide_eq_false notBoth]
  · have last : m-1+1=m := by omega
    have fields:=deposit (m-1) (by omega)
    change texEpochRecordLeftRead hg (tape (B0+Int.ofNat (m-1)))=decide (m-1+1=m) ∧
      (∀ l,texEpochLaneGuideRead D hg (tape (B0+Int.ofNat (m-1))) l=(decide (l=Fin.last k)&&decide (m-1+1=m))) ∧
      texEpochMirrorHighMarker D hg (tape (B0+Int.ofNat (m-1)))=decide (m-1+1=m) at fields
    rw [layout,decide_eq_true last] at fields
    exact ⟨fields.1,fun l=>(fields.2.1 l).trans (Bool.and_true _),fields.2.2⟩

end TwoTapes.Physical.Preparation
