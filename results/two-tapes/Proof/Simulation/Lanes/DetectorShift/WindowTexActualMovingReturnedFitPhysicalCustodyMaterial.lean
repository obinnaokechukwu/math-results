module
public import WindowTexActualSelectedEnlargedMovingReturnAtReachedMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualMirrorRawShortShelfHeaderFactorMaterial
public import WindowTexActualMovingReturnRawInletAddressBoundsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All independent local fit/shift charts are transported from the
one return inlet using actual measured physical return exterior and
left/wall/raw observer equalities. In particular saved glyphs and
the Bp digit at the caller aren't inferred from logical W data. -/
theorem texActualMovingReturnedFitPhysicalCustodyMaterial {p b h k g:Nat}
    (hg:0<h) (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (D:(Fin (k+1)→Bool)≃Fin h) (E:Fin p≃(Fin k→Fin g×Bool))
    (W Bc:Int) (m:Nat) (_mp:0<m)
    (room:W+Int.ofNat (8*m)<Bc)
    (before out:Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (glyph:Fin k→Nat→Fin g×Bool) :
    let H:=W+Int.ofNat (6*m)
    let saved:=W+Int.ofNat (7*m+1)
    let gr:=texEpochRecordGuidePos hg
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let word:=fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld gr w) l
    (∀ i≤6*m,texEpochRecordLeftRead hg (before (W+Int.ofNat i))=decide (i=0)) →
    (∀ z,H≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (before z) (Fin.last k)=decide (z=H)) →
    (∀ i≤m+1,texEpochRecordLeftRead hg (before (H+Int.ofNat i))=decide (i=m+1)) →
    (∀ l i,i<m→word (before (saved+Int.ofNat i)) l=glyph l i) →
    (∀ z,W≤z→z≤Bc-1→guide (before z)=decide (z=Bc-1)) →
    (∀ z,z<Bc∧(z<W∨H<z)→ out z=before z) →
    (∀ z,z<Bc→texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (out z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (before z))) →
    (∀ z,texEpochRecordLeftRead hg (out z)=texEpochRecordLeftRead hg (before z)) →
    (∀ i≤6*m,texEpochLaneGuideRead D hg (out (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) →
    (∀ i≤6*m,texEpochRecordLeftRead hg (out (W+Int.ofNat i))=decide (i=0)) ∧
    (∀ z,W≤z→z≤H→texEpochRecordLeftRead hg (out z)=decide (z=W)) ∧
    (∀ i≤m+1,texEpochRecordLeftRead hg (out (H+Int.ofNat i))=decide (i=m+1)) ∧
    (∀ l i,i<m→word (out (saved+Int.ofNat i)) l=glyph l i) ∧
    (∀ z,W≤z→z≤Bc-1→guide (out z)=decide (z=Bc-1)) ∧
    (∀ z,W≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (out z) (Fin.last k)=decide (z=H)) :=by
  intro H saved gr guide word left reserved savedLeft savedGlyph right exterior raw leftHeld wall
  have leftOut (i:Nat)(hi:i≤6*m):texEpochRecordLeftRead hg (out (W+Int.ofNat i))=decide (i=0):=
    (leftHeld _).trans (left i hi)
  have offset (z:Int)(lo:W≤z)(hi:z≤H):∃ i≤6*m,z=W+Int.ofNat i:=by
    let i:=(z-W).toNat
    have nn:0≤z-W:=by omega
    have cc:Int.ofNat i=z-W:=Int.toNat_of_nonneg nn
    have cap:Int.ofNat i≤Int.ofNat (6*m):=by rw [cc]; dsimp only [H] at hi; omega
    exact ⟨i,Int.ofNat_le.mp cap,by omega⟩
  refine ⟨leftOut,?_,fun i hi=>(leftHeld _).trans (savedLeft i hi),?_,?_,?_⟩
  · intro z lo hi
    obtain ⟨i,cap,eq⟩:=offset z lo hi
    rw [eq]
    have h:(W+Int.ofNat i=W)↔i=0:=by
      constructor
      · intro equal
        exact Int.ofNat_inj.mp (Int.add_left_cancel (equal.trans (Int.add_zero W).symm))
      · intro equal
        subst i
        simp
    exact (leftOut i cap).trans (decide_eq_decide.mpr h.symm)
  · intro l i hi
    have after:H<saved+Int.ofNat i:=by
      dsimp only [H,saved]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]
      omega
    have bound:saved+Int.ofNat i≤W+Int.ofNat (8*m):=by
      dsimp only [saved]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]
      omega
    rw [exterior _ ⟨bound.trans_lt room,Or.inr after⟩]
    exact savedGlyph l i hi
  · intro z lo hi
    have fact:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr
      (out z) (before z) (raw z (by omega))
    exact (congrArg (fun v:Fin 2=>decide (v=(1:Fin 2))) fact.2.2.2).trans (right z lo hi)
  · intro z lo hi
    by_cases first:z≤H
    · obtain ⟨i,cap,eq⟩:=offset z lo first
      rw [eq]
      have h:(W+Int.ofNat i=H)↔i=6*m:=by
        dsimp only [H]
        constructor
        · intro equal
          exact Int.ofNat_inj.mp (Int.add_left_cancel equal)
        · intro equal
          rw [equal]
      exact (wall i cap).trans (decide_eq_decide.mpr h.symm)
    · rw [exterior z ⟨hi.trans_lt room,Or.inr (by omega)⟩]
      exact reserved z (by omega) hi

end TwoTapes.Physical.Preparation
