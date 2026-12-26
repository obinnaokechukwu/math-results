module
public import WindowTexRefinedActualBpRightCorner
public import WindowTexRefinedActualReverseExpandedBpClearMeasured
public import WindowTexActualMeasuredPhaseAppendMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualBpPrefixWidthPos (n : Nat) : 0<4*(n+2)+16 :=
  Nat.lt_of_lt_of_le (by decide : 0<16) (Nat.le_add_left 16 (4*(n+2)))

/-- Actual corner stamp and bounded reverse clear, on one finite
prefix table. These are the original paid corner and reverse
geometry, and the terminal is the literal header landing h+s.
All raw header cells before h+s and the outside words are held.
The true physical guide chart is exported only for h+s<z≤Bc−1;
the actual header row will author the h+s cell. -/
theorem texActualBpCornerReversePrefixMeasuredMaterial {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (n L m s : Nat) (mp : 0<m) (fit : m≤L)
    (longLo longHi shortLo shortHi : Fin a → Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (entry : c.state=0) (h Bc : Int)
    (layout : Bc=h+Int.ofNat s+Int.ofNat (4*L+1+(n+2)*m))
    (atCorner : c.headB=Bc-1)
    (long : ∀ i<L,let w:=c.tapeA (c.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m))
    (ownsA ownsB writeGuide : Int → Prop)
    (leaseA : ∀ i<L,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ z,h≤z → z≤Bc-1 → ownsB z ∧ writeGuide z) :
    let q := 4*(n+2)+16
    let corner := texRefinedActualBpRightCornerTable (a:=a) hg h0 hc hb hp hB hbody hret
    let raw := texRefinedActualReverseExpandedPlacement (b:=TexFixedArithFullB p b) n longLo longHi shortLo shortHi
    let reverse := texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret
      (texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw)
    let J := phaseSpliceTable corner reverse (1:Fin 2) (⟨0,texActualBpPrefixWidthPos n⟩:Fin q)
    let jseed := phaseSpliceOldCfg q c
    let d := (n+2)*(m+m)+4*(L+L)
    let _width := ((n+2)*m-1)+4*L
    let stop := phaseSpliceNewMode 2 (⟨q-1,Nat.sub_lt (texActualBpPrefixWidthPos n) (by decide : 0<1)⟩ : Fin q)
    let R:=run J jseed
    let paid:=1+d
    let out:=R paid
    let read:=texRefinedActualFullBpRead hg h0 hc hb hp hB hbody hret
    out.state=stop ∧ (∀ t<paid,(R t).state≠stop) ∧
    out.headA=c.headA ∧ out.headB=h+Int.ofNat s ∧ out.tapeA=c.tapeA ∧
    (∀ z,h+Int.ofNat s<z → z≤Bc-1 → read (out.tapeB z)=(if z=Bc-1 then 1 else 0)) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (out.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,z<h+Int.ofNat s ∨ Bc-1<z → out.tapeB z=c.tapeB z) ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro q corner raw reverse J jseed d width stop R paid out read
  have Lpos : 0<L := by omega
  have prod : 1≤(n+2)*m := Nat.succ_le_of_lt (Nat.mul_pos (by omega) mp)
  have offNat : 4*L+1+(n+2)*m=width+2 := by dsimp [width]; omega
  have offInt : Int.ofNat (4*L+1+(n+2)*m)=(width:Int)+2 :=
    (congrArg Int.ofNat offNat).trans (Int.natCast_add width 2)
  have layoutI : Bc=h+(s:Int)+(width:Int)+2 := by
    rw [layout,offInt]
    exact (Int.add_assoc (h+(s:Int)) (width:Int) 2).symm
  have sNonneg : 0≤(s:Int) := Int.natCast_nonneg s
  have widthNonneg : 0≤(width:Int) := Int.natCast_nonneg width
  have cornerLow : h≤Bc-1 := by omega
  have cornerPrev : h≤Bc-2 := by omega
  obtain ⟨cornerDone,cornerA,cornerB,cornerTapeA,cornerTag,cornerOutside,cornerOuter,cornerOwned⟩ :=
    texRefinedActualBpRightCornerMeasured hg h0 hc hb hp hB hbody hret c Bc entry atCorner ownsA ownsB writeGuide
      (by simpa using leaseA 0 Lpos) (leaseB (Bc-1) cornerLow le_rfl) ((leaseB (Bc-2) cornerPrev (by omega)).1)
  let c1 := run corner c 1
  let revInput := phaseSpliceView (0:Fin 2) c1
  have revLong (i : Nat) (hi : i<L) : let w:=revInput.tapeA (revInput.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L) := by
    change longLo (c1.tapeA (c1.headA+Int.ofNat i))=_ ∧ longHi (c1.tapeA (c1.headA+Int.ofNat i))=_
    rw [cornerTapeA,cornerA]
    exact long i hi
  have revShort (i : Nat) (hi : i<m) : let w:=revInput.tapeA (revInput.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m) := by
    change shortLo (c1.tapeA (c1.headA+Int.ofNat i))=_ ∧ shortHi (c1.tapeA (c1.headA+Int.ofNat i))=_
    rw [cornerTapeA,cornerA]
    exact short i hi
  have endEq : Bc-2-(width:Int)=h+(s:Int) := by omega
  have revHead : revInput.headB=Bc-2 := cornerB
  have revEnd : revInput.headB-Int.ofNat width=h+Int.ofNat s := by
    rw [revHead]
    exact endEq
  have revA (i : Nat) (hi : i<L) : ownsA (revInput.headA+Int.ofNat i) := by
    change ownsA (c1.headA+Int.ofNat i)
    rw [cornerA]
    exact leaseA i hi
  have revB (i : Nat) (hi : i≤width) :
      ownsB (revInput.headB-Int.ofNat i) ∧ writeGuide (revInput.headB-Int.ofNat i) := by
    change ownsB (c1.headB-Int.ofNat i) ∧ writeGuide (c1.headB-Int.ofNat i)
    rw [cornerB]
    have iBound : (i:Int)≤(width:Int) := Int.ofNat_le.mpr hi
    have iNonneg : 0≤(i:Int) := Int.natCast_nonneg i
    apply leaseB
    · change h≤Bc-2-(i:Int)
      omega
    · change Bc-2-(i:Int)≤Bc-1
      omega
  obtain ⟨revDone,revEarly,revAtA,revAtB,revTapeA,revVisits,revTag,revOuter,revOwned,revWrites,revExterior⟩ :=
    texRefinedActualReverseExpandedBpClearMeasured hg h0 hc hb hp hB hbody hret n L m
      longLo longHi shortLo shortHi revInput rfl mp fit revLong revShort ownsA ownsB writeGuide revA
      (fun i hi=>(revB i hi).1) (fun i hi=>(revB i hi).2)
  let revSeed : Configuration q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b) :=
    ⟨⟨0,texActualBpPrefixWidthPos n⟩,revInput.tapeA,revInput.tapeB,revInput.headA,revInput.headB⟩
  let revOut := run reverse revSeed d
  have dPos : 0<d := by dsimp [d]; omega
  have earlyCorner (t : Nat) (ht : t<1) : (run corner c t).state≠1 := by
    have eq : t=0 := by omega
    subst t
    change c.state≠1
    rw [entry]
    decide
  have cornerVisits : ∀ t≤1,ownsA (run corner c t).headA ∧ ownsB (run corner c t).headB := by
    intro t cap
    have cases : t=0 ∨ t=1 := by omega
    rcases cases with e|e
    · subst t
      exact ⟨cornerOwned.1,cornerOwned.2.1⟩
    · subst t
      exact ⟨cornerOwned.2.2.2.1,cornerOwned.2.2.2.2⟩
  obtain ⟨first,finished,mode,visits⟩:=texActualMeasuredPhaseAppendMaterial corner reverse c
    1 d dPos (1:Fin 2) (⟨0,texActualBpPrefixWidthPos n⟩:Fin q) (⟨q-1,Nat.sub_lt (texActualBpPrefixWidthPos n) (by decide : 0<1)⟩:Fin q)
    cornerDone earlyCorner ownsA ownsB cornerVisits revEarly revDone revOwned
  have final : out=phaseSpliceNewCfg 2 revOut := finished
  refine ⟨mode,first,?_,?_,?_,?_,?_,?_,visits⟩
  · rw [final]
    exact revAtA.trans cornerA
  · rw [final]
    change revOut.headB=h+Int.ofNat s
    exact revAtB.trans revEnd
  · rw [final]
    exact revTapeA.trans cornerTapeA
  · intro z low high
    rw [final]
    change read (revOut.tapeB z)=(if z=Bc-1 then 1 else 0)
    by_cases right : z=Bc-1
    · rw [right,revExterior _ (Or.inr (by change c1.headB<Bc-1; rw [cornerB]; omega))]
      exact cornerTag.trans (by simp)
    · let i:=(Bc-2-z).toNat
      have cast : (i:Int)=Bc-2-z := Int.toNat_of_nonneg (by omega)
      have lowI : h+(s:Int)<z := low
      have bound : i<width := Int.ofNat_lt.mp (by omega)
      have eq : c1.headB-Int.ofNat i=z := by
        rw [cornerB]
        change Bc-2-(i:Int)=z
        omega
      have tag:=revTag i bound
      change read (revOut.tapeB (c1.headB-Int.ofNat i))=0 at tag
      rw [eq] at tag
      exact tag.trans (by simp [right])
  · intro z
    rw [final]
    exact (revOuter d z).trans (cornerOuter z)
  · intro z off
    rw [final]
    change revOut.tapeB z=c.tapeB z
    rw [revExterior z (by rcases off with l|r; exact Or.inl (by rw [revEnd]; exact l); exact Or.inr (by rw [revHead]; omega))]
    exact cornerOutside z (by
      rcases off with l|r
      · have lI : z<h+(s:Int) := l
        omega
      · omega)

end TwoTapes.Physical.Preparation
