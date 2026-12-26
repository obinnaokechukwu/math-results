module
public import WindowTexActualSelectedStrictChildInputFromReachedColumnsMaterial
public import WindowTexActualRecursiveI4ExplicitDataMaterial
public import WindowTexOriginalActualNestedFrameSpace
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual first-child post-return reset visits the parent's last
two cells and the strict child entry. Those cells, the first full
allocated A slot and the parent's short B ruler are within the
physical rectangle already provided by the original parent's I1.
The selected nav-authoring grant is restricted from the actual
startup grant; it is not a new tape or a hypothetical later visit. -/
theorem texActualFirstParentResetGrantsMaterial
    {q a b k g pa pb : Nat}
    (zero entry : Fin q) (high : Fin a→Bool) (token first last : Fin b→Bool)
    (U : UnaryCountCodec a b pa pb) (V : TexStationaryRecordView pb k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart row s K : Nat) (positive : 0<s) (room : 8≤K)
    (A1 Bparent : Int) (c : Configuration q a b)
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (ownsA ownsB writesA writesB navA : Int→Prop) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let SB:=k+15
    let B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bparent c logical ordinal cursor ownsA ownsB writesA writesB →
    (∀ i<K*L,ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    (∀ i≤2,ownsB (Bc-Int.ofNat i)) ∧
    (∀ i<K*m,ownsA (A1+Int.ofNat i) ∧ navA (A1+Int.ofNat i)) ∧
    ∀ i<m,ownsB (B0+Int.ofNat i) := by
  intro L e m SB B0 Bc input nav
  have mp : 0<m := Nat.two_pow_pos e
  have scale:=texActualPhysicalShortScaleMatchesScheduleMaterial s
  obtain ⟨_,_,width,_⟩:=texActualStrictChildScaleAndDateMaterial s row 0 epochStart positive
  have widthEq : L=arity s*m := by
    change 2^s=arity s*2^e
    rw [show e=s-decrement s from scale.2.1]
    exact width.symm
  have arityTwo : 2≤arity s := by
    have pos : 1≤decrement s := decrement_at_least (by omega) (by omega)
    change 2^1≤2^decrement s
    exact Nat.pow_le_pow_right (by decide : 0<2) pos
  have two : 2*m≤L := by
    rw [widthEq]
    exact Nat.mul_le_mul_right _ arityTwo
  have aRoom : K*m≤K*L := Nat.mul_le_mul_left K (by omega)
  have bRoom : 0<SB*m := Nat.mul_pos (by dsimp [SB]; omega) mp
  obtain ⟨_,_,bLo,bHi,_,_,_⟩:=texOriginalActualNestedFrameSpace A1 Bparent Bc A1
    s L m (arity s) 0 K k mp arityTwo widthEq (unaryCountSizeBound s)
    (by omega) room rfl (by simp)
  have box : ∀ z,Bparent≤z → z<Bparent+Int.ofNat (SB*L) → ownsB z∧writesB z :=
    input.2.2.2.2.2.2.2.2
  have heads : c.headA=A1 :=input.2.1.poseA
  have pose : Bc=B0+Int.ofNat (m+1) := by
    let n:=(k+1)*m
    have nPos : 0<n :=Nat.mul_pos (Nat.succ_pos k) mp
    have width' : (k+2)*m=n+m := by
      change ((k+1)+1)*m=(k+1)*m+m
      rw [Nat.add_mul,Nat.one_mul]
    have natEq : 4*L+1+(k+2)*m=(4*L+1+((k+1)*m-1))+(m+1) := by
      rw [width']
      change 4*L+1+(n+m)=(4*L+1+(n-1))+(m+1)
      omega
    change Bparent+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)=
      Bparent+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))+Int.ofNat (m+1)
    rw [natEq]
    have sumCast : Int.ofNat ((4*L+1+((k+1)*m-1))+(m+1))=
        Int.ofNat (4*L+1+((k+1)*m-1))+Int.ofNat (m+1) :=(Int.ofNat_add_ofNat _ _).symm
    rw [sumCast,←Int.add_assoc]
  have b0lo : Bparent≤B0 := by
    change Bparent≤Bparent+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))
    simp only [Int.ofNat_eq_natCast]
    omega
  have bHi' : Bc+(↑(SB*m) : Int)≤Bparent+(↑(SB*L) : Int) := by
    simpa only [Int.ofNat_eq_natCast] using bHi
  have bUpper : Bc<Bparent+Int.ofNat (SB*L) := by
    simp only [Int.ofNat_eq_natCast]
    omega
  have pose' : Bc=B0+(↑(m+1) : Int) := by
    simpa only [Int.ofNat_eq_natCast] using pose
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have lo : Bparent≤Bc-Int.ofNat i := by
      simp only [Int.ofNat_eq_natCast]
      omega
    have up : Bc-Int.ofNat i<Bparent+Int.ofNat (SB*L) := by
      simp only [Int.ofNat_eq_natCast] at bUpper ⊢
      omega
    exact (box _ lo up).1
  · intro i hi
    have actual:=nav i (lt_of_lt_of_le hi aRoom)
    rw [heads] at actual
    exact actual
  · intro i hi
    have lo : Bparent≤B0+Int.ofNat i := by
      simp only [Int.ofNat_eq_natCast]
      omega
    have up : B0+Int.ofNat i<Bparent+Int.ofNat (SB*L) := by
      simp only [Int.ofNat_eq_natCast] at bUpper ⊢
      omega
    exact (box _ lo up).1

end TwoTapes.Physical.Preparation
