module
public import WindowTexActualFirstReturnSelectedCue79RawExteriorMaterial
public import WindowTexActualSelectedCleanStartupFirstIngressThenResetParentCustodyMirrorMaterial
public import WindowTexActualSelectedFirstOrderMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual same-parent old clean chart, newly charged cue
author, and actual order bank B echo together yield the precise
fresh mirror chart for the signed seek. No old station marker
or uniqueness is supplied after the cue author. -/
theorem texActualFirstOrderFreshMirrorChartMaterial {b k h : Nat}
    (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (Bparent Dp Bc : Int) (L q0 : Nat)
    (parent : Int→Fin (TexEpochRecordGuideSize h*b))
    (cue order : Int→Fin (TexEpochRecordGuideSize h*b))
    (left : Bparent≤Dp) (room : Dp+Int.ofNat (4*L)<Bc-2)
    (qBound : q0≤4*L)
    (clean : ∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker G hg (parent z)=false)
    (extra : ∀ i<4*L+1,texEpochLaneGuideRead G hg (cue (Dp+Int.ofNat i)) (Fin.last k)=false)
    (mirror : texEpochMirrorHighMarker G hg (cue (Bc-2))=true)
    (held : ∀ z,z≠Bc-2 → (∀ i<4*L+1,z≠Dp+Int.ofNat i) → cue z=parent z)
    (orderEcho : order=cue) :
    let start:=Dp+Int.ofNat q0
    let span:=(Bc-2-start).toNat
    start+Int.ofNat span=Bc-2 ∧
    ∀ i≤span,texEpochMirrorHighMarker G hg (order (start+Int.ofNat i))=decide (i=span) := by
  intro start span
  have startLo : Dp≤start := by
    change Dp≤Dp+Int.ofNat q0
    simp only [Int.ofNat_eq_natCast]
    omega
  have startHi : start≤Bc-2 := by
    change Dp+Int.ofNat q0≤Bc-2
    simp only [Int.ofNat_eq_natCast] at room ⊢
    omega
  have spanCast : Int.ofNat span=Bc-2-start := Int.toNat_of_nonneg (by omega)
  have endEq : start+Int.ofNat span=Bc-2 := by omega
  have endNat : start+(span : Int)=Bc-2 := by simpa only [Int.ofNat_eq_natCast] using endEq
  refine ⟨endEq,?_⟩
  intro i hi
  let z:=start+Int.ofNat i
  have low : Bparent≤z := by
    change Bparent≤start+Int.ofNat i
    simp only [Int.ofNat_eq_natCast]
    omega
  have high : z≤Bc-2 := by
    change start+Int.ofNat i≤Bc-2
    simp only [Int.ofNat_eq_natCast]
    omega
  change texEpochMirrorHighMarker G hg (order z)=decide (i=span)
  rw [orderEcho]
  by_cases eq : i=span
  · have atEnd : z=Bc-2 := by
      change start+Int.ofNat i=Bc-2
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [atEnd,mirror,decide_eq_true eq]
  · have away : z≠Bc-2 := by
      change start+Int.ofNat i≠Bc-2
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [decide_eq_false eq]
    by_cases inside : ∃ j<4*L+1,z=Dp+Int.ofNat j
    · obtain ⟨j,hj,hz⟩:=inside
      rw [hz]
      unfold texEpochMirrorHighMarker
      rw [extra j hj]
      exact Bool.and_false _
    · have exterior : ∀ j<4*L+1,z≠Dp+Int.ofNat j := fun j hj hz=>inside ⟨j,hj,hz⟩
      rw [held z away exterior]
      exact clean z low high

end TwoTapes.Physical.Preparation
