module
public import WindowTexPreparedLiftSixBank

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A protected field projection survives every actual lifted bank step
when the literal replacement preserves it. This is independent of the
raw ruler semantics; no access to a cell grants permission to write its
protected component. -/
theorem texPreparedLiftSixBankPreservesProtectedViews {a b r p pa pb : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (raw : Table 6 (ConsumedPackedA a) b)
    (c : Configuration 6 (TexPreparedChildA r a) (TexPreparedChildB p b))
    (viewA : Fin (TexPreparedChildA r a) → Fin pa)
    (viewB : Fin (TexPreparedChildB p b) → Fin pb)
    (holdA : ∀ w v, viewA (texPreparedChildReplaceRawA hA hr w v)=viewA w)
    (holdB : ∀ w v, viewB (texPreparedChildReplaceRawB hb hp hbody hret w v)=viewB w) :
    let R := run (texPreparedLiftSixBank hA hr hb hp hbody hret raw) c
    ∀ t z, viewA ((R t).tapeA z)=viewA (c.tapeA z) ∧
      viewB ((R t).tapeB z)=viewB (c.tapeB z) := by
  intro R t
  induction t with
  | zero => intro z; exact ⟨rfl,rfl⟩
  | succ t ih =>
    intro z
    let x := R t
    let wa := x.tapeA x.headA
    let wb := x.tapeB x.headB
    let ra := texPreparedChildRawA hA hr wa
    let rb := texPreparedChildRawB hb hp hbody hret wb
    let row := raw x.state ra rb
    let aWord := if row.writeA=ra then wa else texPreparedChildReplaceRawA hA hr wa row.writeA
    let bWord := if row.writeB=rb then wb else texPreparedChildReplaceRawB hb hp hbody hret wb row.writeB
    change viewA (overwrite x.tapeA x.headA aWord z)=viewA (c.tapeA z) ∧
      viewB (overwrite x.tapeB x.headB bWord z)=viewB (c.tapeB z)
    have fieldA : viewA aWord=viewA wa := by
      by_cases echo : row.writeA=ra
      · exact congrArg viewA (ite_eq_left echo)
      · exact (congrArg viewA (ite_eq_right echo)).trans (holdA wa row.writeA)
    have fieldB : viewB bWord=viewB wb := by
      by_cases echo : row.writeB=rb
      · exact congrArg viewB (ite_eq_left echo)
      · exact (congrArg viewB (ite_eq_right echo)).trans (holdB wb row.writeB)
    constructor
    · by_cases atHead : z=x.headA
      · subst z
        exact (show viewA (overwrite x.tapeA x.headA aWord x.headA)=viewA wa by
          simpa [overwrite] using fieldA).trans (ih x.headA).1
      · exact (show viewA (overwrite x.tapeA x.headA aWord z)=viewA (x.tapeA z) by
          simp [overwrite,atHead]).trans (ih z).1
    · by_cases atHead : z=x.headB
      · subst z
        exact (show viewB (overwrite x.tapeB x.headB bWord x.headB)=viewB wb by
          simpa [overwrite] using fieldB).trans (ih x.headB).2
      · exact (show viewB (overwrite x.tapeB x.headB bWord z)=viewB (x.tapeB z) by
          simp [overwrite,atHead]).trans (ih z).2

end TwoTapes.Physical.Preparation
