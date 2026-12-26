module
public import WindowTexOriginalActualSignReserveInlet
public import WindowTexRefinedActualFixedBackwardPairs
public import WindowTexActualDetectorParkedReverse
public import WindowTexActualSignedFitExitMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Fixed literal echoing left chain, the reflected current native
lane-index walk; no read of intermediate sign cells. -/
def texActualSignReserveFixedWalkLeft {a b : Nat} (j : Nat) : Table (j+2) a b :=
  fun q x y=>if h:q.val<j+1 then
    ⟨⟨q.val+1,by omega⟩,x,y,.stay,.left⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texActualSignReserveFixedWalkLeftMeasured {a b : Nat} (j : Nat)
    (c : Configuration (j+2) a b) (entry : c.state=0)
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA) (lease : ∀ i≤j+1,ownsB (c.headB-Int.ofNat i)) :
    ReadOnlyBankRun (texActualSignReserveFixedWalkLeft j) c (j+1) (Fin.last (j+1)) c.headA
      (c.headB-Int.ofNat (j+1)) ownsA ownsB := by
  let T := texActualSignReserveFixedWalkLeft (a:=a) (b:=b) j
  let R := run T c
  have echo {d : Nat} (tape : Int→Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have actual (t : Nat) (ht : t≤j+1) : R t=⟨⟨t,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat t⟩ := by
    induction t with
    | zero =>
      change c=⟨0,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat 0⟩
      rw [show c.headB-Int.ofNat 0=c.headB from Int.sub_zero _,←entry]
    | succ t ih =>
      change step T (R t)=_
      rw [ih (by omega)]
      unfold step
      dsimp only [T,texActualSignReserveFixedWalkLeft]
      rw [dite_eq_left (by omega),echo,echo]
      simp only [Motion.delta,Int.add_zero]
      have inc : c.headB-Int.ofNat t+(-1)=c.headB-Int.ofNat (t+1) := by
        change c.headB-(t:Int)-1=c.headB-((t+1:Nat):Int)
        omega
      rw [inc]
  refine ⟨?_,?_,?_⟩
  · intro t ht bad
    change (R t).state=Fin.last (j+1) at bad
    rw [actual t (by omega)] at bad
    have v := congrArg Fin.val bad
    change t=j+1 at v
    omega
  · exact actual _ le_rfl
  · intro t ht
    change ownsA (R t).headA ∧ ownsB (R t).headB
    rw [actual t ht]
    exact ⟨park,lease t ht⟩

/-- Actual sign reserve to W-high inverse: the fixed left lane walk
then two reflected advancing short-ruler pairs. This does not seek
the nonlogical high bit through the sign reserve, where another
lane can have that same bit set. Every physical tick is real and
every A/B word is echoed. -/
theorem texActualMovingSignReturnsToWHighMaterial {a b : Nat}
    (lo hi : Fin a→Bool) (c : Configuration 2 a b) (_entry : c.state=0)
    (W : Int) (m j : Nat) (mp : 0<m) (atSign : c.headB=W+Int.ofNat (8*m+1+j))
    (guide : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (aLease : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ z,W+Int.ofNat (6*m)≤z→z≤c.headB→ ownsB z) :
    let walk := texActualSignReserveFixedWalkLeft (a:=a) (b:=b) j
    let pair := signedRulerSweepPair (b:=b) lo hi .left .stay true false
    let two := phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
    let T := phaseSpliceTable walk two (Fin.last (j+1)) (0:Fin 8)
    let seed : Configuration ((j+2)+8) a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    ReadOnlyBankRun T seed (j+1+(m+m+(m+m))) (phaseSpliceNewMode (j+2) (phaseSpliceNewMode 4 (3:Fin 4)))
      c.headA (W+Int.ofNat (6*m)) ownsA ownsB := by
  intro walk pair two T seed
  let z : Configuration (j+2) a b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
  have park : ownsA c.headA := by simpa using aLease 0 mp
  have walked := texActualSignReserveFixedWalkLeftMeasured j z rfl ownsA ownsB park
    (fun i hiI=>by
      change ownsB (c.headB-Int.ofNat i)
      apply bLease
      · rw [atSign]
        change W+((6*m:Nat):Int)≤W+((8*m+1+j:Nat):Int)-(i:Int)
        omega
      · change c.headB-(i:Int)≤c.headB
        omega)
  let x : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB-Int.ofNat (j+1)⟩
  have one := texRefinedActualFixedBackwardShortPair lo hi true x m mp rfl guide ownsA ownsB aLease
    (fun i hiI=>by
      change i≤m at hiI
      change ownsB (c.headB-Int.ofNat (j+1)-Int.ofNat i)
      apply bLease
      · rw [atSign]
        change W+((6*m:Nat):Int)≤W+((8*m+1+j:Nat):Int)-((j+1:Nat):Int)-(i:Int)
        omega
      · change c.headB-((j+1:Nat):Int)-(i:Int)≤c.headB
        omega)
  let y : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,x.headB-Int.ofNat m⟩
  have second := texRefinedActualFixedBackwardShortPair lo hi true y m mp rfl guide ownsA ownsB aLease
    (fun i hiI=>by
      change i≤m at hiI
      change ownsB (c.headB-Int.ofNat (j+1)-Int.ofNat m-Int.ofNat i)
      apply bLease
      · rw [atSign]
        change W+((6*m:Nat):Int)≤W+((8*m+1+j:Nat):Int)-((j+1:Nat):Int)-(m:Int)-(i:Int)
        omega
      · change c.headB-((j+1:Nat):Int)-(m:Int)-(i:Int)≤c.headB
        omega)
  have finalPose : x.headB-Int.ofNat m-Int.ofNat m=W+Int.ofNat (6*m) := by
    change c.headB-Int.ofNat (j+1)-Int.ofNat m-Int.ofNat m=_
    rw [atSign]
    change W+((8*m+1+j:Nat):Int)-((j+1:Nat):Int)-(m:Int)-(m:Int)=W+((6*m:Nat):Int)
    omega
  have both := readOnlyBankAppend pair pair (phaseSpliceOldCfg 2 x) (m+m) (m+m) (3:Fin 4) (0:Fin 4) (3:Fin 4)
    c.headA (x.headB-Int.ofNat m) c.headA (x.headB-Int.ofNat m-Int.ofNat m)
    ownsA ownsB one second (by omega)
  rw [finalPose] at both
  have full := readOnlyBankAppend walk two z (j+1) (m+m+(m+m)) (Fin.last (j+1))
    (0:Fin 8) (phaseSpliceNewMode 4 (3:Fin 4)) c.headA (c.headB-Int.ofNat (j+1))
    c.headA (W+Int.ofNat (6*m)) ownsA ownsB walked both (by omega)
  exact full

/-- Current signed W head mark determines the actual physical seek
inside W. The logical mark uniqueness follows from the actual
signed coordinate chart, not an externally supplied stop index. -/
theorem texActualMovingWHeadSeekMaterial {a b k g : Nat}
    (readData : Fin b→Fin k→Fin g) (readMark : Fin b→Fin k→Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (W : Int)
    (m h : Nat) (center : Fin k→Int) (reverse : Fin k→Bool) (lane : Fin k)
    (v : TexActualVirtualRecordMaterial k g) (hCap : h≤6*m)
    (atWall : c.headB=W+Int.ofNat (6*m))
    (headValue : texActualSignedWindowColumnMaterial center reverse m h lane=v.head lane)
    (chart : TexActualSignedWindowChartMaterial W m center reverse readData readMark c v)
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤6*m,ownsB (W+Int.ofNat i)) :
    ReadOnlyBankRun (taggedSeekTable .b .reverse (fun _ : Fin a=>false) (fun w=>readMark w lane))
      c (6*m-h+1) (1:Fin 2) c.headA (W+Int.ofNat h) ownsA ownsB := by
  let target:=W+Int.ofNat h
  have targetLe : target≤c.headB := by
    rw [atWall]
    change W+(h:Int)≤W+((6*m:Nat):Int)
    omega
  have unique (i : Nat) : texActualSignedWindowColumnMaterial center reverse m i lane=v.head lane ↔ i=h := by
    constructor
    · intro eq
      have same:=eq.trans headValue.symm
      unfold texActualSignedWindowColumnMaterial at same
      cases sign : reverse lane <;> simp [sign] at same <;> omega
    · intro eq
      rw [eq]
      exact headValue
  have atColumn (z : Int) (lo : target≤z) (hi : z≤c.headB) :
      ∃ i≤6*m,z=W+Int.ofNat i := by
    let i:=(z-W).toNat
    have nn : 0≤z-W := by change W+(h:Int)≤z at lo; omega
    have cast : (i:Int)=z-W := Int.toNat_of_nonneg nn
    have cap : i≤6*m := by
      rw [atWall] at hi
      change z≤W+((6*m:Nat):Int) at hi
      omega
    exact ⟨i,cap,by change z=W+(i:Int); omega⟩
  have marked (z : Int) (lo : target≤z) (hi : z≤c.headB) : readMark (c.tapeB z) lane=decide (z=target) := by
    obtain ⟨i,ib,rfl⟩:=atColumn z lo hi
    have q: (W+Int.ofNat i=target)↔i=h := by
      change (W+(i:Int)=W+(h:Int))↔i=h
      constructor
      · intro e; omega
      · intro e; rw [e]
    exact (chart i ib lane).2.trans (decide_eq_decide.mpr ((unique i).trans q.symm))
  have run := texActualDetectorParkedBReverse (fun w=>readMark w lane) c entry target targetLe marked ownsA ownsB park
    (fun z lo hi=>by obtain ⟨i,ib,rfl⟩:=atColumn z lo hi; exact lease i ib)
  have time : (c.headB-target).toNat+1=6*m-h+1 := by
    rw [atWall]
    change (W+((6*m:Nat):Int)-(W+(h:Int))).toNat+1=6*m-h+1
    omega
  rw [time] at run
  exact run

end TwoTapes.Physical.Preparation
