module
public import WindowTexNestedChildEntranceFromActualDeposit
public import WindowTexActualPositiveFirstReturnAuthorGraft

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed child decoder over the parent-side return channel. The
separate return digit is neither a header flag nor counter scratch. -/
def texReturnProtectedCountCodec {a b pa pb : Nat} (hb : 0<b)
    (U : UnaryCountCodec a b pa pb) : UnaryCountCodec a (UnitRulerB b) pa pb where
  keepA := U.keepA
  keepB w := U.keepB (unitRulerOld hb w)
  token := U.token
  first := U.first
  last := U.last
  consumed w := U.consumed (unitRulerOld hb w)
  putCount w v := unitRulerPack hb (U.putCount (unitRulerOld hb w) v) (unitRulerBits w)
  countRead _w v := (congrArg U.consumed (unitRulerPackFields hb _ _).1).trans (U.countRead _ v)
  countKeep w v := (congrArg U.keepB (unitRulerPackFields hb (U.putCount (unitRulerOld hb w) v) _).1).trans (U.countKeep _ v)
  singleA := U.singleA
  singleB w := unitRulerPack hb (U.singleB (unitRulerOld hb w)) (unitRulerBits w)
  seedKeepA := U.seedKeepA
  seedKeepB w := (congrArg U.keepB (unitRulerPackFields hb (U.singleB (unitRulerOld hb w)) _).1).trans (U.seedKeepB _)
  seedCount w := (congrArg U.consumed (unitRulerPackFields hb (U.singleB (unitRulerOld hb w)) _).1).trans (U.seedCount _)

theorem texReturnProtectedCountWritesKeepInstruction {a b pa pb : Nat} (hb : 0<b)
    (U : UnaryCountCodec a b pa pb) (w : Fin (UnitRulerB b)) (v : Bool) :
    let C := texReturnProtectedCountCodec hb U
    unitRulerBits (C.putCount w v)=unitRulerBits w ∧ unitRulerBits (C.singleB w)=unitRulerBits w :=
  ⟨(unitRulerPackFields hb (U.putCount (unitRulerOld hb w) v) _).2,
    (unitRulerPackFields hb (U.singleB (unitRulerOld hb w)) _).2⟩

/-- Once the exact paid return writer preserves each genuine B body,
the original installed child's header, every centered record and its
virtual head marks are retained by the protected child-view decoder. -/
theorem texChildI1SurvivesParentReturnAuthor
    {q q' a a0 b pa pb k gamma : Nat} (hb : 0<b) (U : UnaryCountCodec a0 b pa pb)
    (V : TexStationaryRecordView pb k gamma)
    (before : Configuration q a b) (after : Configuration q' a (UnitRulerB b))
    (Afirst Bc : Int) (e m : Nat) (symbols : Fin k → Int → Fin gamma)
    (heads : Fin k → Int) (ownsB : Int → Prop)
    (child : TexStationaryParentI1 U V before Afirst Bc e m symbols heads ownsB)
    (headA : after.headA=before.headA) (headB : after.headB=Bc)
    (body : ∀ z, unitRulerOld hb (after.tapeB z)=before.tapeB z) :
    TexStationaryParentI1 (texReturnProtectedCountCodec hb U) V after
      Afirst Bc e m symbols heads ownsB := by
  refine ⟨headA.trans child.poseA,headB,?_,child.own,?_⟩
  · intro i hi
    let z := unaryCountAddress Bc i
    change U.token (U.keepB (unitRulerOld hb (after.tapeB z)))=true ∧
      U.first (U.keepB (unitRulerOld hb (after.tapeB z)))=decide (i=0) ∧
      U.last (U.keepB (unitRulerOld hb (after.tapeB z)))=decide (i+1=e)
    rw [body]
    exact child.header i hi
  · intro i hi j
    let z := unaryCountAddress (unaryCountAddress Bc e) i
    change V.symbol (U.keepB (unitRulerOld hb (after.tapeB z))) j=
      symbols j (heads j+Int.ofNat i-Int.ofNat (2*m)) ∧
      V.marked (U.keepB (unitRulerOld hb (after.tapeB z))) j=decide (i=2*m)
    rw [body]
    exact child.columns i hi j

/-- Consume the two paid actual author rows, not a supplied
post-author configuration. The child is now a genuine I1 entrance
whenever the original initialized prefix realizes its deposited I1. -/
theorem texActualChildI1AndReturnFromPaidFirstDirect
    {q a a0 b pa pb k gamma : Nat} (hb : 0<b) (T : Table q a b)
    (seed : Configuration q a b) (tags : Int → Fin 4)
    (cut : Nat) (gate : Fin q) (past : ∀ t<cut, (run T seed t).state≠gate)
    (hit : (run T seed cut).state=gate)
    (U : UnaryCountCodec a0 b pa pb) (V : TexStationaryRecordView pb k gamma)
    (Afirst Bc : Int) (e m : Nat) (symbols : Fin k → Int → Fin gamma) (heads : Fin k → Int)
    (ownsA ownsB writeReturn : Int → Prop)
    (child : TexStationaryParentI1 U V (run T seed cut) Afirst Bc e m symbols heads ownsB)
    (headAuth : ownsA (run T seed cut).headA) (childAuth : ownsB Bc)
    (retAuth : ownsB (Bc-1)) (writeAuth : writeReturn (Bc-1)) :
    let lifted := packedBFieldLiftTable T hb
    let wideSeed := packedBFieldSeed hb tags seed
    let R := run (phaseSpliceTable lifted (texParentFirstDirectAuthor hb) gate (0 : Fin 3))
      (phaseSpliceOldCfg 3 wideSeed)
    let out := R (cut+2)
    (∀ t<cut+2, (R t).state≠phaseSpliceNewMode q (2 : Fin 3)) ∧
    out.state=phaseSpliceNewMode q (2 : Fin 3) ∧
    TexStationaryParentI1 (texReturnProtectedCountCodec hb U) V out
      Afirst Bc e m symbols heads ownsB ∧
    unitRulerBits (out.tapeB (Bc-1))=texFirstDirectReturnCode := by
  intro _lifted _wideSeed _R _out
  obtain ⟨_,early,done,headA,headB,_,body,_,code⟩ :=
    texActualPositiveFirstReturnAuthorGraft hb T seed tags cut gate Bc hit past child.poseB
      ownsA ownsB writeReturn headAuth childAuth retAuth writeAuth
  exact ⟨early,done,texChildI1SurvivesParentReturnAuthor hb U V (run T seed cut) _ Afirst Bc
    e m symbols heads ownsB child headA headB body,code⟩

end TwoTapes.Physical.Preparation
