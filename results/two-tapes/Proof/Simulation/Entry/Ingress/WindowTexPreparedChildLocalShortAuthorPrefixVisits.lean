module
public import WindowUnaryLiteralShortCopyInstall
public import WindowUnaryCountLiteralBoot

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual 2s short author has exactly the literal consumed boot
motion on the same raw words. The installed suffix replay preserves
that exact run up to its first picker; every visited B address is
a real header address and A is parked. -/
theorem texPreparedChildLocalShortAuthorPrefixVisits {a b pa pb : Nat}
    {U : UnaryCountCodec a b pa pb} (F : LiteralShortCopyFields (p:=4) U)
    (old : Configuration 29 a b) (tail : Table 73 a b) (s : Nat) (positive : 0<s)
    (header : unaryCountHeader U old.tapeB old.headB s)
    (ownsA ownsB : Int→Prop) (parked : ownsA old.headA)
    (lease : ∀ i<s, ownsB (unaryCountAddress old.headB i)) :
    let seed : Configuration 21 a b:=⟨0,old.tapeA,old.tapeB,old.headA,old.headB⟩
    let R:=run (literalShortCopyInstall (literalShortCopyTable F) tail) (literalShortCopyEmbed seed)
    ∀ t≤2*s,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro seed R
  let source:=run (literalShortCopyTable F) seed
  let V:=literalShortCopyCodec F
  have actualHeader : unaryCountHeader V seed.tapeB seed.headB s := header
  obtain ⟨bootTrace,_,_,_,_,_,_⟩ :=
    unaryCountLiteralBoot V literalShortCopyDormant literalShortCopyDormant s seed positive rfl actualHeader
  obtain ⟨early,_,_,_,_,_,_,_,_⟩ :=
    literalShortCopyAtFirstPicker F s seed positive rfl header
  intro t ht
  have replay : R t=literalShortCopyEmbed (source t) :=
    literalShortCopyInstalledReplay (literalShortCopyTable F) tail seed (2*s) early t ht
  obtain ⟨_,atA,⟨i,hi,atB⟩,_,_⟩:=bootTrace t ht
  have eqA : (source t).headA=seed.headA := atA
  have eqB : (source t).headB=unaryCountAddress seed.headB i := atB
  rw [replay]
  change ownsA (source t).headA ∧ ownsB (source t).headB
  rw [eqA,eqB]
  exact ⟨parked,lease i hi⟩

end TwoTapes.Physical.Preparation
