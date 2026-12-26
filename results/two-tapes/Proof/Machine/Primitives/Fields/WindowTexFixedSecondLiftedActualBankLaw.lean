module
public import WindowTexFixedSecondBankHeldPhysical

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Independent shelf bits are held at every physical address by
an original lifted bank. -/
theorem texFixedSecondLiftBankHoldsReservedB {n a b x y : Nat} {α : Type}
    (P : TexFixedSecondBankLanes a b x y) (raw : Table n x y)
    (see : Fin b → α) (held : ∀ w v, see (P.putB w v)=see w)
    (seed : Configuration n a b) (t : Nat) (z : Int) :
    see ((run (texFixedSecondLiftBank P raw) seed t).tapeB z)=see (seed.tapeB z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let c := run (texFixedSecondLiftBank P raw) seed t
    let r := raw c.state (P.readA (c.tapeA c.headA)) (P.readB (c.tapeB c.headB))
    have one : see ((step (texFixedSecondLiftBank P raw) c).tapeB z)=see (c.tapeB z) := by
      change see (overwrite c.tapeB c.headB
        (if r.writeB=P.readB (c.tapeB c.headB) then c.tapeB c.headB
          else P.putB (c.tapeB c.headB) r.writeB) z)=see (c.tapeB z)
      by_cases hit : z=c.headB
      · rw [overwrite,ite_eq_left hit,hit]
        split
        · rfl
        · exact held _ _
      · rw [overwrite,ite_eq_right hit]
    exact one.trans ih

/-- Transport the original physical bank law by the checked per-row
two-lane lift. Full-word write confinement uses the exact all-prefix
echo theorem, not injectivity of either projection. -/
theorem texFixedSecondLiftBankLaw {a b x y pa pb oldB : Nat} {α : Type}
    {U : UnaryCountCodec a b pa pb} {raw : UnaryCountCodec x y pa oldB}
    (P : TexFixedSecondBankLanes a b x y) (V : UnaryCountRulerView raw)
    (W : UnaryCountRulerView U)
    (viewA : ∀ w, W.lowA w=V.lowA (P.readA w) ∧ W.highA w=V.highA (P.readA w))
    (viewB : ∀ w, W.lowB w=V.lowB (P.readB w) ∧ W.highB w=V.highB (P.readB w))
    (viewKeepA : ∀ w, U.keepA w=raw.keepA (P.readA w))
    (seeB : Fin b → α) (putHolds : ∀ w v, seeB (P.putB w v)=seeB w)
    (viewKeepB : ∀ w v, raw.keepB (P.readB w)=raw.keepB (P.readB v) →
      seeB w=seeB v → U.keepB w=U.keepB v)
    (viewConsumed : ∀ w, U.consumed w=raw.consumed (P.readB w))
    (ab ba : Table 6 x y) (law : unaryCountLocalBankLaw V ab ba) :
    unaryCountLocalBankLaw W (texFixedSecondLiftBank P ab) (texFixedSecondLiftBank P ba) := by
  intro onA h c positive entry chart ownsA ownsB scratchA scratchB grantA grantB write
  let bank := if onA then ab else ba
  let lift := texFixedSecondLiftBank P bank
  let project : Configuration 6 a b → Configuration 6 x y := texFixedSecondBankProject P
  let u := project c
  let Q := run bank u
  let R := run lift c
  let n := unaryCountDoubleTicks h
  have morph : (if onA then texFixedSecondLiftBank P ab else texFixedSecondLiftBank P ba)=lift := by
    cases onA <;> rfl
  dsimp only
  rw [morph]
  have chartIff (side : Bool) (m : Nat) (v : Configuration 6 a b) :
      unaryCountRulerPresent W side m c.headA c.headB v.tapeA v.tapeB ↔
      unaryCountRulerPresent V side m c.headA c.headB (project v).tapeA (project v).tapeB := by
    cases side with
    | false =>
      change (∀ i<m, W.lowB _ = _ ∧ W.highB _ = _) ↔
        (∀ i<m, V.lowB (P.readB _) = _ ∧ V.highB (P.readB _) = _)
      simp only [(viewB _).1,(viewB _).2]
    | true =>
      change (∀ i<m, W.lowA _ = _ ∧ W.highA _ = _) ↔
        (∀ i<m, V.lowA (P.readA _) = _ ∧ V.highA (P.readA _) = _)
      simp only [(viewA _).1,(viewA _).2]
  have chartRaw : unaryCountRulerPresent V onA h u.headA u.headB u.tapeA u.tapeB :=
    (chartIff onA h c).mp chart
  obtain ⟨early,frames,done,atA,atB,lastChart⟩ :=
    law onA h u positive entry chartRaw ownsA ownsB scratchA scratchB grantA grantB write
  have coupled (t : Nat) : project (R t)=Q t := texFixedSecondBankProjectRun P bank c t
  have state (t : Nat) : (R t).state=(Q t).state :=
    congrArg (fun v : Configuration 6 x y => v.state) (coupled t)
  have headA (t : Nat) : (R t).headA=(Q t).headA :=
    congrArg (fun v : Configuration 6 x y => v.headA) (coupled t)
  have headB (t : Nat) : (R t).headB=(Q t).headB :=
    congrArg (fun v : Configuration 6 x y => v.headB) (coupled t)
  refine ⟨fun t cap hits => early t cap ((state t).symm.trans hits),?_,
    (state n).trans done,(headA n).trans atA,(headB n).trans atB,?_⟩
  · intro t cap
    obtain ⟨⟨i,hi,ha⟩,⟨j,hj,hb⟩,rawA,rawB,rawC,_,_⟩ := frames t cap
    refine ⟨⟨i,hi,(headA t).trans ha⟩,⟨j,hj,(headB t).trans hb⟩,?_,?_,?_,?_,?_⟩
    · intro z
      rw [viewKeepA,viewKeepA]
      change raw.keepA ((project (R t)).tapeA z)=raw.keepA (u.tapeA z)
      rw [coupled]
      exact rawA z
    · intro z
      apply viewKeepB
      · change raw.keepB ((project (R t)).tapeB z)=raw.keepB (u.tapeB z)
        rw [coupled]
        exact rawB z
      · exact texFixedSecondLiftBankHoldsReservedB P bank seeB putHolds c t z
    · intro z
      rw [viewConsumed,viewConsumed]
      change raw.consumed ((project (R t)).tapeB z)=raw.consumed (u.tapeB z)
      rw [coupled]
      exact rawC z
    · intro z changed
      by_contra noGrant
      have rawHeld (i : Nat) (bound : i≤n) : (Q i).tapeA z=(Q 0).tapeA z := by
        by_contra hneq
        exact noGrant ((frames i bound).2.2.2.2.2.1 z hneq)
      exact changed ((texFixedSecondLiftBankHoldsIfRawPrefixHolds P bank c z n).1 rawHeld t cap)
    · intro z changed
      by_contra noGrant
      have rawHeld (i : Nat) (bound : i≤n) : (Q i).tapeB z=(Q 0).tapeB z := by
        by_contra hneq
        exact noGrant ((frames i bound).2.2.2.2.2.2 z hneq)
      exact changed ((texFixedSecondLiftBankHoldsIfRawPrefixHolds P bank c z n).2 rawHeld t cap)
  · apply (chartIff (!onA) (2*h) (R n)).mpr
    rw [coupled]
    exact lastChart

end TwoTapes.Physical.Preparation
