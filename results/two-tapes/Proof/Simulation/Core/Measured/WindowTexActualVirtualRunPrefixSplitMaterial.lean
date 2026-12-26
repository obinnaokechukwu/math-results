module
public import WindowTexActualVirtualRunBlockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Split the actual existing chronological virtual run at its actual
intermediate record. No new trajectory or later source is elected. -/
theorem texActualVirtualRunSplitMaterial {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (m n start : Nat) (entry finish : TexActualVirtualRecordMaterial k g)
    (rows : List (Fin k→Fin g))
    (actual : texActualVirtualRun source (m+n) start entry=some (finish,rows)) :
    ∃ mid left right,
      texActualVirtualRun source m start entry=some (mid,left) ∧
      texActualVirtualRun source n (start+m) mid=some (finish,right) ∧
      rows=left++right :=by
  induction m generalizing start entry rows with
  | zero =>
    exact ⟨entry,[],rows,rfl,by simpa only [Nat.zero_add,Nat.add_zero] using actual,rfl⟩
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega] at actual
    cases available : source start with
    | none => simp [texActualVirtualRun,available] at actual
    | some cmd =>
      let next:=texActualVirtualRound entry cmd
      cases suffix : texActualVirtualRun source (m+n) (start+1) next with
      | none => simp [texActualVirtualRun,available,next,suffix] at actual
      | some pair =>
        obtain ⟨last,tail⟩:=pair
        have same : (last,texActualVirtualPreReport entry::tail)=(finish,rows):=
          Option.some.inj (by simpa only [texActualVirtualRun,available,next,suffix,Option.map_some] using actual)
        have endEq : last=finish:=congrArg Prod.fst same
        have rowEq : texActualVirtualPreReport entry::tail=rows:=congrArg Prod.snd same
        subst last
        obtain ⟨mid,left,right,pre,post,joined⟩:=ih (start+1) next tail suffix
        refine ⟨mid,texActualVirtualPreReport entry::left,right,
          texActualVirtualRunSucc source m start entry mid cmd left available pre,?_,?_⟩
        · rw [show start+(m+1)=start+1+m by omega]
          exact post
        · rw [←rowEq,joined,List.cons_append]

/-- On a genuinely equal length-n source interval the virtual run
is literally the same, with identical reports and record. -/
theorem texActualVirtualRunSameSourcePrefixMaterial {k g : Nat}
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (n start : Nat) (entry : TexActualVirtualRecordMaterial k g)
    (same : ∀ i<n,extended (start+i)=short (start+i)) :
    texActualVirtualRun extended n start entry=texActualVirtualRun short n start entry :=by
  induction n generalizing start entry with
  | zero => rfl
  | succ n ih =>
    have h : extended start=short start:=by simpa only [Nat.add_zero] using same 0 (by omega)
    cases available : extended start with
    | none =>
      have other : short start=none:=h.symm.trans available
      simp only [texActualVirtualRun,available,other]
    | some cmd =>
      have other : short start=some cmd:=h.symm.trans available
      have tailSame : ∀ i<n,extended (start+1+i)=short (start+1+i):=by
        intro i hi
        rw [show start+1+i=start+(i+1) by omega]
        exact same (i+1) (by omega)
      simp only [texActualVirtualRun,available,other]
      rw [ih (start+1) (texActualVirtualRound entry cmd) tailSame]

end TwoTapes.Physical.Preparation
