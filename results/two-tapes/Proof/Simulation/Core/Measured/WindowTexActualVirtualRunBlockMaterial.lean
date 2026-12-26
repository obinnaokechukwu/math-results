module
public import WindowTexActualVirtualRecordAndRoundMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual chronological virtual run emits one pre-report for each
of its supplied commands and moves every head by at most the number
of commands. No report from a later virtual state is substituted. -/
theorem texActualVirtualRunLengthAndHeadEnvelope {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (n start : Nat) (entry finish : TexActualVirtualRecordMaterial k g)
    (rows : List (Fin k→Fin g))
    (actual : texActualVirtualRun source n start entry=some (finish,rows)) :
    rows.length=n ∧ ∀ j,entry.head j-Int.ofNat n≤finish.head j ∧ finish.head j≤entry.head j+Int.ofNat n := by
  induction n generalizing start entry finish rows with
  | zero =>
    have same : (entry,([] : List (Fin k→Fin g)))=(finish,rows) := Option.some.inj actual
    have cfg : entry=finish := congrArg Prod.fst same
    have rs : ([] : List (Fin k→Fin g))=rows := congrArg Prod.snd same
    subst finish
    subst rows
    refine ⟨rfl,?_⟩
    intro j
    simp
  | succ n ih =>
    cases available : source start with
    | none => simp [texActualVirtualRun,available] at actual
    | some cmd =>
      let next := texActualVirtualRound entry cmd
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
        have rest:=ih (start+1) next last tail suffix
        refine ⟨by simp only [List.length_cons,rest.1],?_⟩
        intro j
        have one:=texActualVirtualRoundHeadUnitSpeed entry cmd j
        have tailBound:=rest.2 j
        change entry.head j-Int.ofNat (n+1)≤last.head j ∧ last.head j≤entry.head j+Int.ofNat (n+1)
        have hCast : Int.ofNat (n+1)=Int.ofNat n+1 := rfl
        rw [hCast]
        change entry.head j-1≤next.head j ∧ next.head j≤entry.head j+1 at one
        omega

/-- Two actual consecutive command intervals combine on the same
source and the exact intermediate virtual record. The date of the
second child is its real first date, not a new stream or re-run. -/
theorem texActualVirtualRunJoin {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (m n start : Nat) (entry mid finish : TexActualVirtualRecordMaterial k g)
    (left right : List (Fin k→Fin g))
    (first : texActualVirtualRun source m start entry=some (mid,left))
    (second : texActualVirtualRun source n (start+m) mid=some (finish,right)) :
    texActualVirtualRun source (m+n) start entry=some (finish,left++right) := by
  induction m generalizing start entry mid left with
  | zero =>
    have same : (entry,([] : List (Fin k→Fin g)))=(mid,left) := Option.some.inj first
    have cfg : entry=mid := congrArg Prod.fst same
    have rs : ([] : List (Fin k→Fin g))=left := congrArg Prod.snd same
    subst mid
    subst left
    simpa only [Nat.zero_add,Nat.add_zero,List.nil_append] using second
  | succ m ih =>
    cases available : source start with
    | none => simp [texActualVirtualRun,available] at first
    | some cmd =>
      let next:=texActualVirtualRound entry cmd
      cases suffix : texActualVirtualRun source m (start+1) next with
      | none => simp [texActualVirtualRun,available,next,suffix] at first
      | some pair =>
        obtain ⟨last,tail⟩:=pair
        have same : (last,texActualVirtualPreReport entry::tail)=(mid,left) := by
          apply Option.some.inj
          simpa only [texActualVirtualRun,available,next,suffix,Option.map_some] using first
        have cfg : last=mid := congrArg Prod.fst same
        have rs : texActualVirtualPreReport entry::tail=left := congrArg Prod.snd same
        subst mid
        subst left
        have date : start+(m+1)=start+1+m := by omega
        have second' : texActualVirtualRun source n (start+1+m) last=some (finish,right) := by
          rw [←date]
          exact second
        have joined:=ih (start+1) next last tail suffix second'
        rw [show m+1+n=m+n+1 by omega]
        exact texActualVirtualRunSucc source (m+n) start entry finish cmd (tail++right) available joined

/-- A real L-round virtual exit has one represented position in its
original interval [-2L,2L]. This uses its actual signed displacement
bound, not a claim that the result was recentered. -/
theorem texActualVirtualRunExitCoordinate {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (L start : Nat) (entry finish : TexActualVirtualRecordMaterial k g)
    (rows : List (Fin k→Fin g))
    (actual : texActualVirtualRun source L start entry=some (finish,rows)) (j : Fin k) :
    ∃ i : Fin (4*L+1),texActualFixedRecordCoordinate entry L i.val j=finish.head j := by
  have bound := (texActualVirtualRunLengthAndHeadEnvelope source L start entry finish rows actual).2 j
  have hlo : entry.head j-(L : Int)≤finish.head j := bound.1
  have hhi : finish.head j≤entry.head j+(L : Int) := bound.2
  have nonneg : 0≤(L : Int) := Int.natCast_nonneg _
  let x : Int:=finish.head j-entry.head j+2*(L : Int)
  have hx : 0≤x := by dsimp [x]; omega
  let i : Nat:=x.toNat
  have cast : (i : Int)=x := Int.toNat_of_nonneg hx
  have upper : (i : Int)≤((4*L : Nat) : Int) := by
    rw [Int.natCast_mul,cast]
    dsimp [x]
    omega
  have inside : i<4*L+1 := Nat.lt_succ_of_le (Int.ofNat_le.mp upper)
  refine ⟨⟨i,inside⟩,?_⟩
  change entry.head j+(i : Int)-((2*L : Nat) : Int)=finish.head j
  rw [Int.natCast_mul,cast]
  dsimp [x]
  omega

end TwoTapes.Physical.Preparation
