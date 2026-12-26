module
public import WindowUnaryLiteralShortCopyInstall

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual paid short author from the stationary q29 seed. The
already installed physical alphabet and suffix are never extended
on tape. This proves the original 2s schedule, not a supplied q50. -/
theorem texPreparedChildLocalShortAuthorAtQ50 {a b pa pb : Nat}
    {U : UnaryCountCodec a b pa pb} (F : LiteralShortCopyFields (p:=4) U)
    (old : Configuration 29 a b) (tail : Table 73 a b) (s : Nat) (positive : 0<s)
    (header : unaryCountHeader U old.tapeB old.headB s)
    (progress : unaryCountProgress U old.tapeB old.headB s s)
    (shelfLease : Int → Prop)
    (grants : ∀ i<s, shelfLease (unaryCountAddress old.headB i)) :
    let seed : Configuration 21 a b := ⟨0,old.tapeA,old.tapeB,old.headA,old.headB⟩
    let suffix := literalShortCopyInstall (literalShortCopyTable F) tail
    let R := run suffix (literalShortCopyEmbed seed)
    let y := R (2*s)
    (∀ t<2*s, (R t).state.val<4) ∧
    y.state=(21 : Fin 73) ∧ y.headA=old.headA ∧ y.headB=old.headB ∧ y.tapeA=old.tapeA ∧
    (∀ i<s, let z := unaryCountAddress old.headB i
      shelfLease z ∧ F.live (y.tapeB z)=true ∧ F.first (y.tapeB z)=decide (i=0) ∧
      F.last (y.tapeB z)=decide (i+1=s)) ∧
    (∀ z, U.keepB (y.tapeB z)=U.keepB (old.tapeB z) ∧
      U.consumed (y.tapeB z)=U.consumed (old.tapeB z) ∧ F.keep (y.tapeB z)=F.keep (old.tapeB z)) ∧
    unaryCountHeader U y.tapeB old.headB s ∧ unaryCountProgress U y.tapeB old.headB s s ∧
    (∀ z, y.tapeB z≠old.tapeB z → ∃ i<s, z=unaryCountAddress old.headB i ∧ shelfLease z) := by
  intro seed _suffix R y
  let source := run (literalShortCopyTable F) seed
  obtain ⟨early,atPick,atA,atB,keepA,_,shelf,kept,exterior⟩ :=
    literalShortCopyAtFirstPicker F s seed positive rfl header
  have replay (t : Nat) (ht : t≤2*s) : R t=literalShortCopyEmbed (source t) :=
    literalShortCopyInstalledReplay (literalShortCopyTable F) tail seed (2*s) early t ht
  have bound (t : Nat) (ht : t<2*s) : (R t).state.val<4 := by
    rw [replay t (Nat.le_of_lt ht)]
    let q := (source t).state
    have live : q.val<4 := early t ht
    have no : ¬(q=4 ∨ q=5) := by
      intro h
      rcases h with h | h
      · have eq := congrArg (fun j : Fin 21 => j.val) h
        change q.val=4 at eq
        omega
      · have eq := congrArg (fun j : Fin 21 => j.val) h
        change q.val=5 at eq
        omega
    change (literalShortCopyMode q).val<4
    unfold literalShortCopyMode
    rw [ite_eq_right no]
    exact live
  have arrived : y=literalShortCopyEmbed (source (2*s)) := replay _ (Nat.le_refl _)
  rw [arrived]
  refine ⟨bound,?_,atA,atB,keepA,?_,kept,?_,?_,?_⟩
  · change literalShortCopyMode (source (2*s)).state=21
    have state : (source (2*s)).state=unaryCountPick (unaryCountSeedOnA s) := atPick
    rw [state]
    cases onA : unaryCountSeedOnA s
    · simp [unaryCountPick,literalShortCopyMode]
    · simp [unaryCountPick,literalShortCopyMode]
  · intro i hi
    exact ⟨grants i hi,shelf i hi⟩
  · intro i hi
    change U.token (U.keepB ((source (2*s)).tapeB (unaryCountAddress old.headB i)))=true ∧
      U.first (U.keepB ((source (2*s)).tapeB (unaryCountAddress old.headB i)))=decide (i=0) ∧
      U.last (U.keepB ((source (2*s)).tapeB (unaryCountAddress old.headB i)))=decide (i+1=s)
    rw [(kept (unaryCountAddress old.headB i)).1]
    exact header i hi
  · intro i hi
    exact (kept (unaryCountAddress old.headB i)).2.1.trans (progress i hi)
  · intro z changed
    by_contra none
    have outside (i : Nat) (hi : i<s) : z≠unaryCountAddress old.headB i := by
      intro same
      exact none ⟨i,hi,same,same.symm ▸ grants i hi⟩
    exact changed (exterior z outside)

end TwoTapes.Physical.Preparation
