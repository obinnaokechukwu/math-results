module
public import WindowTexActualSignedFitExitMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- During an actual contiguous virtual block, data outside the
unit-speed head envelope of each entering tape stay exactly the
same. This is an actual locality proof, not an assumed incoming
glyph equality. -/
theorem texActualVirtualRunOutsideHeadEnvelopeData {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (n start : Nat) (entry finish : TexActualVirtualRecordMaterial k g)
    (rows : List (Fin k→Fin g)) (actual : texActualVirtualRun source n start entry=some (finish,rows))
    (j : Fin k) (z : Int) (outside : z<entry.head j-(n:Int) ∨ entry.head j+(n:Int)<z) :
    finish.data j z=entry.data j z := by
  induction n generalizing start entry finish rows with
  | zero =>
    have same : (entry,([] : List (Fin k→Fin g)))=(finish,rows) := Option.some.inj actual
    have cfg : entry=finish := congrArg Prod.fst same
    subst finish
    rfl
  | succ n ih =>
    cases available : source start with
    | none => simp [texActualVirtualRun,available] at actual
    | some cmd =>
      let next:=texActualVirtualRound entry cmd
      cases suffix : texActualVirtualRun source n (start+1) next with
      | none => simp [texActualVirtualRun,available,next,suffix] at actual
      | some pair =>
        obtain ⟨last,tail⟩:=pair
        have same : (last,texActualVirtualPreReport entry::tail)=(finish,rows) := by
          apply Option.some.inj
          simpa only [texActualVirtualRun,available,next,suffix,Option.map_some] using actual
        have cfg : last=finish := congrArg Prod.fst same
        have rs : texActualVirtualPreReport entry::tail=rows := congrArg Prod.snd same
        subst finish
        subst rows
        have one : entry.head j-1≤next.head j ∧ next.head j≤entry.head j+1 :=
          texActualVirtualRoundHeadUnitSpeed entry cmd j
        have awayHead : z≠entry.head j := by
          have nn : 0≤((n+1:Nat):Int) := Int.natCast_nonneg _
          rcases outside with lo|hi <;> omega
        have awayNext : z<next.head j-(n:Int) ∨ next.head j+(n:Int)<z := by
          rcases outside with lo|hi
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        exact (ih (start+1) next last tail suffix awayNext).trans
          (texActualVirtualRoundOtherCell entry cmd j z awayHead)

/-- A saved incoming glyph outside the old 6m+1 signed W window
is not modified by the actual m-round child starting within the
old predicted radius. Thus a physically saved glyph of the
entering virtual record is also the genuine exiting glyph. -/
theorem texActualVirtualRunOldWindowSavedSuffixData {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (m start t : Nat) (entry finish : TexActualVirtualRecordMaterial k g)
    (rows : List (Fin k→Fin g)) (actual : texActualVirtualRun source m start entry=some (finish,rows))
    (center : Fin k→Int) (reverse : Fin k→Bool) (j : Fin k)
    (fit : center j-(m:Int)≤entry.head j ∧ entry.head j≤center j+(m:Int)) :
    finish.data j (texActualSignedWindowColumnMaterial center reverse m (6*m+1+t) j)=
      entry.data j (texActualSignedWindowColumnMaterial center reverse m (6*m+1+t) j) := by
  apply texActualVirtualRunOutsideHeadEnvelopeData source m start entry finish rows actual j
  unfold texActualSignedWindowColumnMaterial
  cases sign : reverse j
  · change center j+((6*m+1+t:Nat):Int)-((3*m:Nat):Int)<entry.head j-(m:Int) ∨
      entry.head j+(m:Int)<center j+((6*m+1+t:Nat):Int)-((3*m:Nat):Int)
    exact Or.inr (by omega)
  · change center j+((3*m:Nat):Int)-((6*m+1+t:Nat):Int)<entry.head j-(m:Int) ∨
      entry.head j+(m:Int)<center j+((3*m:Nat):Int)-((6*m+1+t:Nat):Int)
    exact Or.inl (by omega)

end TwoTapes.Physical.Preparation
