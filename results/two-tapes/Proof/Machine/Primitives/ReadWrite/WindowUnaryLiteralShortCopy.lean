module
public import WindowUnaryCountLiteralBootPhysicalImage

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Raw independent short fields and one literal field write, not an
assumption that the initialized extent already exists. -/
structure LiteralShortCopyFields {a b pa pb p : Nat} (U : UnaryCountCodec a b pa pb) where
  live : Fin b → Bool
  first : Fin b → Bool
  last : Fin b → Bool
  keep : Fin b → Fin p
  put : Fin b → Bool → Bool → Bool → Fin b
  wroteLive : ∀ y a f l, live (put y a f l)=a
  wroteFirst : ∀ y a f l, first (put y a f l)=f
  wroteLast : ∀ y a f l, last (put y a f l)=l
  holdsHeader : ∀ y a f l, U.keepB (put y a f l)=U.keepB y
  holdsCount : ∀ y a f l, U.consumed (put y a f l)=U.consumed y
  holdsKeep : ∀ y a f l, keep (put y a f l)=keep y

/-- The checked clear pass for the complemented short-live bit stamps
the independent short field. Its seed writes become identity; the
result is a length-s unary copy of the original, not a second use of
the original consumed-count field. -/
def literalShortCopyCodec {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) : UnaryCountCodec a b a pb where
  keepA := id
  keepB := U.keepB
  token := U.token
  first := U.first
  last := U.last
  consumed y := !(S.live y)
  putCount y v := S.put y (!v) (U.first (U.keepB y)) (U.last (U.keepB y))
  countRead y v := by rw [S.wroteLive]; cases v <;> rfl
  countKeep y v := S.holdsHeader y _ _ _
  singleA := id
  singleB := id
  seedKeepA _ := rfl
  seedKeepB _ := rfl
  seedCount _ := rfl

/-- No bank row is reached during the two measured passes. This is a
separate finite short-author implementation of the original manuscript
algorithm; it asserts no equality with missing historical ShortInit. -/
def literalShortCopyDormant {a b : Nat} : Table 6 a b :=
  fun q x y => ⟨q,x,y,.stay,.stay⟩

def literalShortCopyTable {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) : Table 21 a b :=
  unaryCountTable (literalShortCopyCodec S) literalShortCopyDormant literalShortCopyDormant

theorem literalShortCopyAtFirstPicker {a b pa pb p : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := p) U) (s : Nat) (c : Configuration 21 a b)
    (positive : 0<s) (entry : c.state=0) (header : unaryCountHeader U c.tapeB c.headB s) :
    let R := run (literalShortCopyTable S) c
    let x := R (2*s)
    (∀ t<2*s, (R t).state.val<4) ∧
    x.state=unaryCountPick (unaryCountSeedOnA s) ∧ x.headA=c.headA ∧ x.headB=c.headB ∧
    x.tapeA=c.tapeA ∧ x.tapeB=(R s).tapeB ∧
    (∀ i<s, let z := unaryCountAddress c.headB i
      S.live (x.tapeB z)=true ∧ S.first (x.tapeB z)=decide (i=0) ∧
      S.last (x.tapeB z)=decide (i+1=s)) ∧
    (∀ z, U.keepB (x.tapeB z)=U.keepB (c.tapeB z) ∧
      U.consumed (x.tapeB z)=U.consumed (c.tapeB z) ∧ S.keep (x.tapeB z)=S.keep (c.tapeB z)) ∧
    (∀ z, (∀ i<s, z≠unaryCountAddress c.headB i) → x.tapeB z=c.tapeB z) := by
  intro R x
  let U' := literalShortCopyCodec S
  have actualHeader : unaryCountHeader U' c.tapeB c.headB s := header
  have chart := unaryCountLiteralClear U' literalShortCopyDormant literalShortCopyDormant s c positive entry actualHeader
  obtain ⟨_,_,_,aClear,_,ink,exterior⟩ := chart s (Nat.le_refl _)
  obtain ⟨early,image⟩ :=
    unaryCountLiteralBootPhysicalImage U' literalShortCopyDormant literalShortCopyDormant s c positive entry actualHeader
  have release : x=⟨unaryCountPick (unaryCountSeedOnA s),(R s).tapeA,(R s).tapeB,c.headA,c.headB⟩ := by
    have eq := image
    by_cases side : unaryCountSeedOnA s=true
    · rw [ite_eq_left side,ite_eq_left side] at eq
      exact eq.trans (by
        have hold : overwrite (R s).tapeA c.headA ((R s).tapeA c.headA)=(R s).tapeA := by
          funext z
          by_cases h : z=c.headA <;> simp [overwrite,h]
        change (⟨_,overwrite (R s).tapeA c.headA ((R s).tapeA c.headA),_,_,_⟩ : Configuration 21 a b)=_
        rw [hold]
        rfl)
    · rw [ite_eq_right side,ite_eq_right side] at eq
      exact eq.trans (by
        have hold : overwrite (R s).tapeB c.headB ((R s).tapeB c.headB)=(R s).tapeB := by
          funext z
          by_cases h : z=c.headB <;> simp [overwrite,h]
        change (⟨_,_,overwrite (R s).tapeB c.headB ((R s).tapeB c.headB),_,_⟩ : Configuration 21 a b)=_
        rw [hold]
        rfl)
  have outA : x.tapeA=c.tapeA :=
    (congrArg (fun y : Configuration 21 a b => y.tapeA) release).trans aClear
  have atState := congrArg (fun y : Configuration 21 a b => y.state) release
  have atA := congrArg (fun y : Configuration 21 a b => y.headA) release
  have atB := congrArg (fun y : Configuration 21 a b => y.headB) release
  have outB := congrArg (fun y : Configuration 21 a b => y.tapeB) release
  have bEq : x.tapeB=(R s).tapeB := outB
  refine ⟨early,atState,atA,atB,outA,bEq,?_,?_,?_⟩
  · intro i hi
    let z := unaryCountAddress c.headB i
    have row : (R s).tapeB z=S.put (c.tapeB z) true
        (U.first (U.keepB (c.tapeB z))) (U.last (U.keepB (c.tapeB z))) := ink i hi
    have marks := header i hi
    change S.live (x.tapeB z)=true ∧ S.first (x.tapeB z)=decide (i=0) ∧
      S.last (x.tapeB z)=decide (i+1=s)
    rw [bEq,row,S.wroteLive,S.wroteFirst,S.wroteLast]
    exact ⟨rfl,marks.2.1,marks.2.2⟩
  · intro z
    rw [bEq]
    classical
    by_cases stored : ∃ i<s, z=unaryCountAddress c.headB i
    · obtain ⟨i,hi,eq⟩ := stored
      rw [eq]
      let w := unaryCountAddress c.headB i
      have exactWrite : (R s).tapeB w=S.put (c.tapeB w) true
          (U.first (U.keepB (c.tapeB w))) (U.last (U.keepB (c.tapeB w))) := ink i hi
      rw [exactWrite]
      exact ⟨S.holdsHeader _ _ _ _,S.holdsCount _ _ _ _,S.holdsKeep _ _ _ _⟩
    · have kept : (R s).tapeB z=c.tapeB z :=
        exterior z (fun i hi same => stored ⟨i,hi,same⟩)
      rw [kept]
      exact ⟨rfl,rfl,rfl⟩
  · intro z off
    rw [bEq]
    exact exterior z off

end TwoTapes.Physical.Preparation
