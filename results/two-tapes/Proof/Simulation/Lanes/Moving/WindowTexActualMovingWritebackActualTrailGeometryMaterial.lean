module
public import WindowTexActualFirstMovingWindowStationaryCoordinatesMaterial
public import WindowTexActualMovingWritebackWholeStationaryChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual original trailing cue from the first returned
stationary record locates the initial signed W coordinate. Every
later successful emission and the final whole W interval stay in
the original parent station. The true slot count bounds n, the
physical reserve remains independent of logical k. -/
theorem texActualMovingWritebackActualTrailGeometryMaterial {k g:Nat}
    (parent initial:TexActualVirtualRecordMaterial k g) (D0:Int)
    (L m slots n:Nat) (_mp:0<m) (fit:2*m≤L) (width:L=slots*m)
    (live:1+n<slots)
    (q:Fin k→Nat) (used:Fin k→Nat)
    (qCast:∀ l,Int.ofNat (q l)=Int.ofNat (2*L)+initial.head l-parent.head l)
    (headBound:∀ l,parent.head l-Int.ofNat m≤initial.head l∧initial.head l≤parent.head l+Int.ofNat m)
    (usedCap:∀ l,used l≤m):
    let reverse:=fun l=>texActualInitialLaneReverseMaterial L (q l)
    let trail:=fun l=>texActualInitialLaneTrailingAtMaterial D0 m L (q l)
    (∀ l,parent.head l+(trail l-D0)-Int.ofNat (2*L)=texActualSignedWindowColumnMaterial initial.head reverse m 0 l) ∧
    ∀ l d,d≤texOriginalActualEmittedCount (fun _=>used l) n+6*m →
      D0≤texWindowTemplateBAddress (reverse l) (trail l) d ∧
      texWindowTemplateBAddress (reverse l) (trail l) d≤D0+Int.ofNat (4*L) :=by
  intro reverse trail
  have base (l:Fin k):parent.head l+(trail l-D0)-Int.ofNat (2*L)=texActualSignedWindowColumnMaterial initial.head reverse m 0 l:=by
    obtain ⟨i,_hi,atI,col⟩:=texActualFirstMovingWindowStationaryCoordinatesMaterial parent initial l D0 L m (q l) fit
      (qCast l) (headBound l) 0 (Nat.zero_le _)
    have origin:trail l=D0+Int.ofNat i:=by
      simpa [texWindowTemplateBAddress,reverse,trail] using atI
    unfold texActualFixedRecordCoordinate at col
    change parent.head l+Int.ofNat i-Int.ofNat (2*L)=texActualSignedWindowColumnMaterial initial.head reverse m 0 l at col
    rw [origin,←col]
    omega
  refine ⟨base,?_⟩
  intro l d cap
  rw [texActualMovingRepeatedEmittedCountMaterial] at cap
  have nBound:n+2≤slots:=by omega
  have prod: (n+2)*m≤slots*m:=Nat.mul_le_mul_right _ nBound
  rw [←width,Nat.add_mul] at prod
  have used:n*used l≤n*m:=Nat.mul_le_mul_left _ (usedCap l)
  have dBound:d≤n*m+6*m:=by omega
  have qEq:=qCast l
  have qHead:=headBound l
  have baseL:=base l
  have zBound:Int.ofNat d≤Int.ofNat (n*m+6*m):=Int.ofNat_le.mpr dBound
  unfold texWindowTemplateBAddress texActualSignedWindowColumnMaterial at *
  cases turn:reverse l with
  | false =>
    simp only [turn,Bool.false_eq_true,ite_false,Int.ofNat_eq_natCast,Int.natCast_mul,Int.natCast_add,Int.natCast_zero] at baseL qEq qHead zBound ⊢
    omega
  | true =>
    simp only [turn,ite_true,Int.ofNat_eq_natCast,Int.natCast_mul,Int.natCast_add,Int.natCast_zero] at baseL qEq qHead zBound ⊢
    omega

end TwoTapes.Physical.Preparation
