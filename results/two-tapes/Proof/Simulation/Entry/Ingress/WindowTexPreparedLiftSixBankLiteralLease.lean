module
public import WindowTexPreparedLiftSixBank

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texEchoCellHeldOfRawHeld {a b : Nat}
    (decode : Fin a → Fin b) (replace : Fin a → Fin b → Fin a)
    (replacement : ∀ w v, decode (replace w v)=v)
    (cell : Nat → Fin a) (n : Nat)
    (updates : ∀ t<n, ∃ v, cell (t+1)=if v=decode (cell t) then cell t else replace (cell t) v)
    (rawHeld : ∀ t≤n, decode (cell t)=decode (cell 0)) :
    ∀ t≤n, cell t=cell 0 := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro cap
    have lt : t<n := Nat.lt_of_succ_le cap
    obtain ⟨v,row⟩ := updates t lt
    have sameRaw : decode (cell (t+1))=decode (cell t) :=
      (rawHeld (t+1) cap).trans (rawHeld t lt.le).symm
    have stepHeld : cell (t+1)=cell t := by
      by_cases h : v=decode (cell t)
      · exact row.trans (ite_eq_left h)
      · have wrote : cell (t+1)=replace (cell t) v := row.trans (ite_eq_right h)
        exact (h ((replacement (cell t) v).symm.trans
          ((congrArg decode wrote).symm.trans sameRaw))).elim
    exact stepHeld.trans (ih lt.le)

/-- An explicitly unchanged raw cell throughout the paid bank prefix
is unchanged as an entire physical cell. This endpoint conclusion
uses the actual conditional echo row and prefix-wide raw equality,
not injectivity of the raw projection or endpoint metadata alone. -/
theorem texPreparedLiftSixBankRawHeldPhysicalHeld {a b r p : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (raw : Table 6 (ConsumedPackedA a) b)
    (seed : Configuration 6 (TexPreparedChildA r a) (TexPreparedChildB p b))
    (n : Nat) (z : Int) :
    let lift := texPreparedLiftSixBank hA hr hb hp hbody hret raw
    let project := texPreparedProjectSixBank hA hr hb hp hbody hret
    let r0 := run raw (project seed)
    let R := run lift seed
    ((∀ t≤n, (r0 t).tapeA z=(r0 0).tapeA z) → ∀ t≤n, (R t).tapeA z=seed.tapeA z) ∧
    ((∀ t≤n, (r0 t).tapeB z=(r0 0).tapeB z) → ∀ t≤n, (R t).tapeB z=seed.tapeB z) := by
  intro lift project r0 R
  let decA := texPreparedChildRawA hA hr
  let decB := texPreparedChildRawB hb hp hbody hret
  let writeA := texPreparedChildReplaceRawA hA hr
  let writeB := texPreparedChildReplaceRawB hb hp hbody hret
  have commutes (t : Nat) : project (R t)=r0 t :=
    texPreparedLiftSixBankProjection hA hr hb hp hbody hret raw seed t
  have projectedA (t : Nat) : decA ((R t).tapeA z)=(r0 t).tapeA z :=
    congrArg (fun x : Configuration 6 (ConsumedPackedA a) b => x.tapeA z) (commutes t)
  have projectedB (t : Nat) : decB ((R t).tapeB z)=(r0 t).tapeB z :=
    congrArg (fun x : Configuration 6 (ConsumedPackedA a) b => x.tapeB z) (commutes t)
  constructor
  · intro rawHeld
    have updates (t : Nat) (_cap : t<n) :
        ∃ v, (R (t+1)).tapeA z=
          if v=decA ((R t).tapeA z) then (R t).tapeA z else writeA ((R t).tapeA z) v := by
      let x := R t
      let row := raw x.state (decA (x.tapeA x.headA)) (decB (x.tapeB x.headB))
      by_cases atHead : z=x.headA
      · refine ⟨row.writeA,?_⟩
        change overwrite x.tapeA x.headA
          (if row.writeA=decA (x.tapeA x.headA) then x.tapeA x.headA else
            writeA (x.tapeA x.headA) row.writeA) z=_
        simp [overwrite,atHead]
        rfl
      · refine ⟨decA (x.tapeA z),?_⟩
        change overwrite x.tapeA x.headA _ z=
          (if decA (x.tapeA z)=decA (x.tapeA z) then x.tapeA z else writeA (x.tapeA z) (decA (x.tapeA z)))
        simp [overwrite,atHead]
    exact texEchoCellHeldOfRawHeld decA writeA
      (fun w v => (texPreparedChildReplaceRawAFields hA hr w v).1)
      (fun t => (R t).tapeA z) n updates
      (fun t cap => (projectedA t).trans ((rawHeld t cap).trans (projectedA 0).symm))
  · intro rawHeld
    have updates (t : Nat) (_cap : t<n) :
        ∃ v, (R (t+1)).tapeB z=
          if v=decB ((R t).tapeB z) then (R t).tapeB z else writeB ((R t).tapeB z) v := by
      let x := R t
      let row := raw x.state (decA (x.tapeA x.headA)) (decB (x.tapeB x.headB))
      by_cases atHead : z=x.headB
      · refine ⟨row.writeB,?_⟩
        change overwrite x.tapeB x.headB
          (if row.writeB=decB (x.tapeB x.headB) then x.tapeB x.headB else
            writeB (x.tapeB x.headB) row.writeB) z=_
        simp [overwrite,atHead]
        rfl
      · refine ⟨decB (x.tapeB z),?_⟩
        change overwrite x.tapeB x.headB _ z=
          (if decB (x.tapeB z)=decB (x.tapeB z) then x.tapeB z else writeB (x.tapeB z) (decB (x.tapeB z)))
        simp [overwrite,atHead]
    exact texEchoCellHeldOfRawHeld decB writeB
      (fun w v => (texPreparedChildReplaceRawBBankFields hb hp hbody hret w v).1)
      (fun t => (R t).tapeB z) n updates
      (fun t cap => (projectedB t).trans ((rawHeld t cap).trans (projectedB 0).symm))

end TwoTapes.Physical.Preparation
