module
public import WindowTexActualMovingStationaryOutsideCoveredMaterial
public import WindowTexActualMovingPostWritebackFromWallMaterialFromLowChart
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

theorem texActualMovingRepeatedEmittedCountMaterial (v n:Nat):
    texOriginalActualEmittedCount (fun _=>v) n=n*v:=by
  induction n with
  | zero => simp [texOriginalActualEmittedCount]
  | succ n ih => simp only [texOriginalActualEmittedCount,ih,Nat.succ_mul]

theorem texActualMovingWritebackAddressAddMaterial (reverse:Bool) (start:Int) (i j:Nat):
    texWindowTemplateBAddress reverse (texWindowTemplateBAddress reverse start i) j=
      texWindowTemplateBAddress reverse start (i+j):=by
  unfold texWindowTemplateBAddress
  cases reverse <;> simp <;> omega

/-- The actual initial trailing cue fixes the signed physical
coordinate system. Arbitrary runtime emission/retained addresses
then correspond to their genuine original virtual coordinates,
with no recentering of the parent record. -/
theorem texActualMovingStationaryAddressCoordinateMaterial {k g:Nat}
    (parent:TexActualVirtualRecordMaterial k g) (origin:Fin k → Int) (reverse:Fin k → Bool)
    (trail:Fin k → Int) (D0:Int) (L m:Nat)
    (base:∀ l,parent.head l+(trail l-D0)-Int.ofNat (2*L)=texActualSignedWindowColumnMaterial origin reverse m 0 l)
    (l:Fin k) (i d:Nat):
    texWindowTemplateBAddress (reverse l) (trail l) d=D0+Int.ofNat i ↔
      texActualFixedRecordCoordinate parent L i l=texActualSignedWindowColumnMaterial origin reverse m d l:=by
  have start:=base l
  unfold texActualFixedRecordCoordinate texWindowTemplateBAddress texActualSignedWindowColumnMaterial at *
  cases turn:reverse l with
  | false =>
    simp only [turn,Bool.false_eq_true,ite_false,Int.ofNat_eq_natCast,Int.natCast_mul,Int.natCast_zero] at start ⊢
    omega
  | true =>
    simp only [turn,ite_true,Int.ofNat_eq_natCast,Int.natCast_mul,Int.natCast_zero] at start ⊢
    omega

/-- After the one real measured all-moving writeback, each parent
stationary column is recovered from one of three exhaustive
physical sources: emitted prior slots, the retained live W record,
or the unchanged lane exterior. Actual source-locality established
the earlier emitted glyphs and stationary exterior throughout the
moving loop; no future stationary chart is assumed. -/
theorem texActualMovingWritebackWholeStationaryChartMaterial {A B k g:Nat}
    (datum:Fin A → Fin k → Fin g×Bool) (read:Fin B → Fin k → Fin g×Bool)
    (A1 D0 W ALo:Int) (L K m n:Nat)
    (parent v:TexActualVirtualRecordMaterial k g)
    (origin:Fin k → Int) (reverse:Fin k → Bool) (used:Fin k → Nat) (trail:Fin k → Int)
    (beforeA:Int → Fin A) (beforeB afterB:Int → Fin B)
    (base:∀ l,parent.head l+(trail l-D0)-Int.ofNat (2*L)=texActualSignedWindowColumnMaterial origin reverse m 0 l)
    (stationRoom:D0+Int.ofNat (4*L)<ALo)
    (usedCap:∀ l,used l≤m)
    (headRange:∀ l,let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat (2*m)≤v.head l∧v.head l≤center l+Int.ofNat (2*m))
    (retired:TexActualMovingRetiredPayloadMaterial datum A1 K m n origin reverse used v beforeA)
    (outside:TexActualMovingStationaryOutsideCoveredMaterial read D0 L m n parent origin reverse used v beforeB)
    (window:∀ l i,i≤6*m → read (beforeB (W+Int.ofNat i)) l=
      (v.data l (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l),
        decide (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l=v.head l)))
    (emitted:∀ l:Fin k,∀ i<n,∀ t<used l,
      read (afterB (texWindowTemplateBAddress (reverse l) (trail l)
        (texOriginalActualEmittedCount (fun _=>used l) i+t))) l=
        ((datum (beforeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) l).1,false))
    (remaining:∀ l:Fin k,∀ i≤6*m,
      read (afterB (texWindowTemplateBAddress (reverse l)
        (texWindowTemplateBAddress (reverse l) (trail l) (texOriginalActualEmittedCount (fun _=>used l) n)) i)) l=
        read (beforeB (W+Int.ofNat i)) l)
    (exterior:∀ l:Fin k,∀ z,z<ALo→
      (∀ d≤texOriginalActualEmittedCount (fun _=>used l) n+6*m,z≠texWindowTemplateBAddress (reverse l) (trail l) d)→
      read (afterB z) l=read (beforeB z) l) :
    ∀ i≤4*L,∀ l:Fin k,let z:=texActualFixedRecordCoordinate parent L i l
      read (afterB (D0+Int.ofNat i)) l=(v.data l z,decide (z=v.head l)) :=by
  intro i hi l z
  let count:=fun _ : Nat=>used l
  have countEq(j:Nat):texOriginalActualEmittedCount count j=j*used l:=texActualMovingRepeatedEmittedCountMaterial (used l) j
  by_cases covered:TexActualMovingCoveredCoordinateMaterial origin reverse used n m l z
  · obtain ⟨d,cap,coord⟩:=covered
    have addr:texWindowTemplateBAddress (reverse l) (trail l) d=D0+Int.ofNat i:=
      (texActualMovingStationaryAddressCoordinateMaterial parent origin reverse trail D0 L m base l i d).2 coord
    by_cases old:d<n*used l
    · have prior:d<texOriginalActualEmittedCount count n:=by rw [countEq]; exact old
      obtain ⟨j,hj,t,ht,pos⟩:=texOriginalActualEmittedCountCover count n d prior
      have tCap:t<m:=ht.trans_le (usedCap l)
      have val:=emitted l j hj t ht
      have actualAddr:texWindowTemplateBAddress (reverse l) (trail l) (texOriginalActualEmittedCount count j+t)=D0+Int.ofNat i:=by
        rw [←pos]; exact addr
      rw [actualAddr] at val
      have data:=(retired j hj l t tCap).2 ht
      have dEq:d=j*used l+t:=by rw [pos,countEq]
      rw [←dEq,←coord] at data
      have noMark:z≠v.head l:=by
        have h:=headRange l
        have lt:Int.ofNat d<Int.ofNat (n*used l):=Int.ofNat_lt.mpr old
        rw [coord]
        unfold texActualSignedWindowColumnMaterial
        dsimp only [texActualMovingCenterAtMaterial,texActualSignedShiftedCenterMaterial] at h
        cases turn:reverse l with
        | false =>
          simp only [turn,Bool.false_eq_true,ite_false,Int.ofNat_eq_natCast,Int.natCast_mul] at h lt ⊢
          omega
        | true =>
          simp only [turn,ite_true,Int.ofNat_eq_natCast,Int.natCast_mul] at h lt ⊢
          omega
      rw [val,data,decide_eq_false noMark]
    · let t:=d-n*used l
      have tCap:t≤6*m:=by dsimp only [t]; omega
      have dEq:n*used l+t=d:=by dsimp only [t]; omega
      have rem:=remaining l t tCap
      rw [texActualMovingWritebackAddressAddMaterial,show texOriginalActualEmittedCount (fun _=>used l) n=n*used l from countEq n,dEq,addr] at rem
      rw [rem,window l t tCap,texActualMovingCenterAtColumnMaterial,dEq,←coord]
  · have station:D0+Int.ofNat i<ALo:=
      (Int.add_le_add_left (Int.ofNat_le.mpr hi) D0).trans_lt stationRoom
    have off(d:Nat)(cap:d≤texOriginalActualEmittedCount count n+6*m):
        D0+Int.ofNat i≠texWindowTemplateBAddress (reverse l) (trail l) d:=by
      intro eq
      rw [countEq] at cap
      exact covered ⟨d,cap,(texActualMovingStationaryAddressCoordinateMaterial parent origin reverse trail D0 L m base l i d).1 eq.symm⟩
    rw [exterior l _ station off]
    exact outside i hi l covered

end TwoTapes.Physical.Preparation
