module
public import WindowTexActualVirtualRunBlockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Geometry of the actual original stationary copyback. The
displacement is bounded by the very m completed logical steps,
not a separately assumed mark location. The returned index q
lies in the written subinterval, and the saved entry is 2L. -/
theorem texActualFirstReturnedLaneCoordinatesMaterial {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (cursor L m : Nat) (fit : m≤L)
    (entry out : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g))
    (actual : texActualVirtualRun source m cursor entry=some (out,reports))
    (lane : Fin k) :
    let p:=2*L
    let q:=(Int.ofNat p+out.head lane-entry.head lane).toNat
    let left:=p-2*m
    let used:=if q<p then p-q else q-p
    Int.ofNat q=Int.ofNat p+out.head lane-entry.head lane ∧
    q≤4*L ∧ left≤q ∧ q≤p+2*m ∧ used≤m ∧
    (∀ i≤4*L,left≤i → i≤p+2*m →
      let j:=i-left
      j≤4*m ∧
      (entry.head lane+Int.ofNat j-Int.ofNat (2*m)=out.head lane ↔ i=q)) ∧
    (∀ i≤4*L,¬(left≤i ∧ i≤p+2*m)→i≠p ∧ i≠q) := by
  intro p q left used
  have envelope:=(texActualVirtualRunLengthAndHeadEnvelope source m cursor entry out reports actual).2 lane
  have headLo : entry.head lane-Int.ofNat m≤out.head lane := envelope.1
  have headHi : out.head lane≤entry.head lane+Int.ofNat m := envelope.2
  have pEq : p=2*L := rfl
  have leftEq : left=p-2*m := rfl
  have mFit : 2*m≤p := by omega
  have cast : Int.ofNat q=Int.ofNat p+out.head lane-entry.head lane := by
    unfold q
    apply Int.toNat_of_nonneg
    simp only [Int.ofNat_eq_natCast] at headLo ⊢
    omega
  have castLo : Int.ofNat (p-m)≤Int.ofNat q := by
    simp only [Int.ofNat_eq_natCast,Int.natCast_sub (show m≤p by omega)] at cast headLo ⊢
    omega
  have castHi : Int.ofNat q≤Int.ofNat (p+m) := by
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at cast headHi ⊢
    omega
  have lo : p-m≤q := Int.ofNat_le.mp castLo
  have hi : q≤p+m := Int.ofNat_le.mp castHi
  have qCap : q≤4*L := by omega
  have qLeft : left≤q := by omega
  have qRight : q≤p+2*m := by omega
  have usedCap : used≤m := by
    unfold used
    split <;> omega
  refine ⟨cast,qCap,qLeft,qRight,usedCap,?_,?_⟩
  · intro i hiI loI hiJ j
    have ij : j+left=i := Nat.sub_add_cancel loI
    have leftSum : left+2*m=p := Nat.sub_add_cancel mFit
    have jCap : j≤4*m := by omega
    refine ⟨jCap,?_⟩
    have addCast:=congrArg Int.ofNat ij
    have leftCast:=congrArg Int.ofNat leftSum
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at addCast leftCast cast ⊢
    constructor
    · intro same
      have ci : Int.ofNat i=Int.ofNat q := by
        simp only [Int.ofNat_eq_natCast]
        omega
      exact Int.ofNat_inj.mp ci
    · intro same
      have cc:=congrArg Int.ofNat same
      simp only [Int.ofNat_eq_natCast] at cc
      omega
  · intro i _ outside
    exact ⟨fun eq=>outside ⟨by omega,by omega⟩,fun eq=>outside ⟨by omega,by omega⟩⟩

end TwoTapes.Physical.Preparation
