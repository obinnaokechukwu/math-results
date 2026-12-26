module
public import WindowTexActualSelectedStrictChildInputFromReachedColumnsMaterial
public import WindowTexActualSelectedFirstStageFrameLeaseMaterial
public import WindowTexActualSelectedArithmeticReverseMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.Schedule TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- All actual initial startup physical ancillary leases from
the original enriched recursive frame's real half-open A/B
rectangles. Physical blocks are n=k+10, independent of logical
lanes; SB=n+15. Scratch A and navigation use writesA; scratch B,
count, stripe, shelf, reverse arithmetic and guide authors use
writesB. The exact actual addresses are within the parent
rectangle. Nothing about the virtual future or a child run is
assumed. -/
theorem texActualEnlargedRecursiveStartupGrantsFromFrameInputMaterial {q a b k g pa pb : Nat}
    (zero entry : Fin q) (high : Fin a→Bool) (token first last : Fin b→Bool)
    (U : UnaryCountCodec a b pa pb) (V : TexStationaryRecordView pb k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart row s K : Nat) (positive : 0<s) (room : 8≤K)
    (A1 Bparent : Int) (c : Configuration q a b)
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let blocks:=k+10
    let SB:=blocks+15
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let Bp:=c.headB+Int.ofNat s
    let rawB0:=Bp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let rawBc:=Bp+Int.ofNat (4*L+1+(blocks+2)*m)
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bparent c logical ordinal cursor ownsA ownsB writesA writesB →
    (∀ i<L,ownsA (unaryCountAddress c.headA i)∧writesA (unaryCountAddress c.headA i)) ∧
    (∀ i<L,ownsB (unaryCountAddress c.headB i)∧writesB (unaryCountAddress c.headB i)) ∧
    (∀ i<s,writesB (unaryCountAddress c.headB i)) ∧
    (∀ i<L,writesB (unaryCountAddress c.headB i)) ∧
    (∀ i<s,writesB (unaryCountAddress c.headB i)) ∧
    (∀ i<s,writesB (unaryCountAddress c.headB i)) ∧
    (∀ i≤4*L+1+((blocks+1)*m-1),ownsB (Bp+Int.ofNat i)) ∧
    (∀ i<m,ownsB (rawB0+Int.ofNat i)∧writesB (rawB0+Int.ofNat i)) ∧
    (∀ i<u,writesB (texSelectedArithReverseAddress (rawBc-2) i)) ∧
    (∀ i<K*L,ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i)) ∧
    (s+4*L+1+(blocks+2)*m≤SB*L) ∧
    (∀ z,Bparent≤z → z≤rawBc-1 → writesB z) :=by
  intro blocks SB L e m u Bp rawB0 rawBc input
  have poseA : c.headA=A1:=input.2.1.poseA
  have poseB : c.headB=Bparent:=input.2.1.poseB
  have aRect : ∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z:=input.2.2.2.2.2.2.2.1
  have bRect : ∀ z,Bparent≤z → z<Bparent+Int.ofNat (SB*L) → ownsB z∧writesB z:=input.2.2.2.2.2.2.2.2
  have Lpos : 0<L:=Nat.two_pow_pos _
  have mp : 0<m:=Nat.two_pow_pos _
  have sBound : s≤L:=unaryCountSizeBound s
  have uBound : u≤s:=(texActualSelectedArithmeticScale s positive).2.1
  have scale:=texActualPhysicalShortScaleMatchesScheduleMaterial s
  obtain ⟨_,_,width,_⟩:=texActualStrictChildScaleAndDateMaterial s row 0 epochStart positive
  have widthEq : L=arity s*m:=by
    change 2^s=arity s*2^e
    rw [show e=s-decrement s from scale.2.1]
    exact width.symm
  have arityTwo : 2≤arity s:=by
    have pos : 1≤decrement s:=decrement_at_least (by omega) (by omega)
    change 2^1≤2^decrement s
    exact Nat.pow_le_pow_right (by decide : 0<2) pos
  have layout : rawBc=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m):=by
    change c.headB+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)=_
    rw [poseB]
  have rawB0Eq : rawB0=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1)):=by
    change c.headB+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))=_
    rw [poseB]
  obtain ⟨_,_,_,bHi,_,_,_⟩:=texOriginalActualNestedFrameSpace A1 Bparent rawBc A1
    s L m (arity s) 0 K blocks mp arityTwo widthEq sBound (by omega) room layout (by simp)
  have bHi' : rawBc+Int.ofNat (SB*m)≤Bparent+Int.ofNat (SB*L):=bHi
  have childRoom : 0<SB*m:=Nat.mul_pos (by dsimp [SB]; omega) mp
  have rawBcUpper : rawBc<Bparent+Int.ofNat (SB*L):=by
    have h : (0:Int)<Int.ofNat (SB*m):=Int.ofNat_lt.mpr childRoom
    omega
  have bFitCast : Int.ofNat (s+4*L+1+(blocks+2)*m)≤Int.ofNat (SB*L):=by
    have h:=rawBcUpper.le
    rw [layout] at h
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at h ⊢
    omega
  have bFit : s+4*L+1+(blocks+2)*m≤SB*L:=Int.ofNat_le.mp bFitCast
  have stage:=texActualSelectedFirstStageFrameLeaseMaterial s blocks K SB positive room A1 Bparent ownsA ownsB writesA writesB bFit aRect bRect
  have edge : rawB0+Int.ofNat (m-1)=rawBc-2:=by
    rw [rawB0Eq,layout]
    exact stage.2.2.1
  have baseK : L≤K*L:=by
    have h:=Nat.mul_le_mul_right L (show 1≤K by omega)
    simpa only [Nat.one_mul] using h
  have baseSB : L≤SB*L:=by
    have h:=Nat.mul_le_mul_right L (show 1≤SB by dsimp [SB]; omega)
    simpa only [Nat.one_mul] using h
  have aNav (i : Nat) (hi : i<K*L) : ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i):=by
    rw [poseA]
    have h:=Int.ofNat_lt.mpr hi
    have nn : 0≤Int.ofNat i:=Int.natCast_nonneg _
    have lo : A1≤A1+Int.ofNat i:=by simp only [Int.ofNat_eq_natCast] at nn ⊢; omega
    have upper : A1+Int.ofNat i<A1+Int.ofNat (K*L):=by
      simp only [Int.ofNat_eq_natCast] at h ⊢
      omega
    exact aRect _ lo upper
  have aUnary (i : Nat) (hi : i<L) : ownsA (unaryCountAddress c.headA i)∧writesA (unaryCountAddress c.headA i):=
    aNav i (hi.trans_le baseK)
  have bUnary (i : Nat) (hi : i<L) : ownsB (unaryCountAddress c.headB i)∧writesB (unaryCountAddress c.headB i):=by
    change ownsB (c.headB+Int.ofNat i)∧writesB (c.headB+Int.ofNat i)
    rw [poseB]
    have h:=Int.ofNat_lt.mpr (hi.trans_le baseSB)
    have nn : 0≤Int.ofNat i:=Int.natCast_nonneg _
    have lo : Bparent≤Bparent+Int.ofNat i:=by simp only [Int.ofNat_eq_natCast] at nn ⊢; omega
    have upper : Bparent+Int.ofNat i<Bparent+Int.ofNat (SB*L):=by
      simp only [Int.ofNat_eq_natCast] at h ⊢
      omega
    exact bRect _ lo upper
  have bPlace (i : Nat) (hi : i≤4*L+1+((blocks+1)*m-1)) : ownsB (Bp+Int.ofNat i):=by
    have cast:=Int.ofNat_le.mpr hi
    have atMost : Bp+Int.ofNat i≤rawB0:=by
      change Bp+Int.ofNat i≤Bp+Int.ofNat (4*L+1+((blocks+1)*m-1))
      simp only [Int.ofNat_eq_natCast] at cast ⊢
      omega
    have nn : 0≤Int.ofNat (m-1):=Int.natCast_nonneg _
    have lo : Bparent≤Bp+Int.ofNat i:=by
      change Bparent≤c.headB+Int.ofNat s+Int.ofNat i
      rw [poseB]
      have sn : 0≤Int.ofNat s:=Int.natCast_nonneg _
      have inon : 0≤Int.ofNat i:=Int.natCast_nonneg _
      omega
    exact (bRect _ lo (by omega)).1
  have shortGrant (i : Nat) (hi : i<m) : ownsB (rawB0+Int.ofNat i)∧writesB (rawB0+Int.ofNat i):=by
    have cast:=Int.ofNat_le.mpr (show i≤m-1 by omega)
    have lo : Bparent≤rawB0+Int.ofNat i:=by
      rw [rawB0Eq]
      have sn : 0≤Int.ofNat s:=Int.natCast_nonneg _
      have inon : 0≤Int.ofNat i:=Int.natCast_nonneg _
      have bnon : 0≤Int.ofNat (4*L+1+((blocks+1)*m-1)):=Int.natCast_nonneg _
      omega
    have upper : rawB0+Int.ofNat i<Bparent+Int.ofNat (SB*L):=by
      simp only [Int.ofNat_eq_natCast] at cast edge rawBcUpper ⊢
      omega
    exact bRect _ lo upper
  have arithGrant (i : Nat) (hi : i<u) : writesB (texSelectedArithReverseAddress (rawBc-2) i):=by
    unfold texSelectedArithReverseAddress
    have bound:=Int.ofNat_le.mpr (hi.le.trans uBound)
    have tail : 2≤4*L+1+(blocks+2)*m:=by omega
    have tailCast:=Int.ofNat_le.mpr tail
    have lower : Bparent+Int.ofNat s+2≤rawBc:=by
      rw [layout]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add] at tailCast ⊢
      omega
    have nn : 0≤Int.ofNat i:=Int.natCast_nonneg _
    have lo : Bparent≤rawBc-2-Int.ofNat i:=by
      simp only [Int.ofNat_eq_natCast] at bound lower ⊢
      omega
    have upper : rawBc-2-Int.ofNat i<Bparent+Int.ofNat (SB*L):=by
      simp only [Int.ofNat_eq_natCast] at nn rawBcUpper ⊢
      omega
    exact (bRect _ lo upper).2
  exact ⟨aUnary,bUnary,fun i hi=>(bUnary i (hi.trans_le sBound)).2,fun i hi=>(bUnary i hi).2,
    fun i hi=>(bUnary i (hi.trans_le sBound)).2,fun i hi=>(bUnary i (hi.trans_le sBound)).2,
    bPlace,shortGrant,arithGrant,aNav,bFit,fun z lo hi=>(bRect z lo (by omega)).2⟩

end TwoTapes.Physical.Preparation
