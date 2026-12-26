module
public import WindowTexActualPlacementMeasuredPairBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal new local candidate: four genuine long sweep pairs,
one real stationary-A separator and the short pairs ending at the
last owned cell. This does not identify the missing historical
placement table; the handoffs below are the actual terminal modes
proved for these new primitive compositions. -/
def texActualExpandedPlacementPrimitiveBank {a b : Nat} (n : Nat)
    (longLo longHi shortLo shortHi : Fin a → Bool) : Table (18+4*(n+1)) a b :=
  let long : Table 16 a b := texActualPlacementAdvancingPairsCandidate longLo longHi 3
  let separator : Table 2 a b := signedRulerDriveTable (fun _ : Fin a=>true) .stay .right true
  let prior : Table 18 a b := phaseSpliceTable long separator (15 : Fin 16) (0 : Fin 2)
  phaseSpliceTable prior (texActualPlacementShortPairsCandidate shortLo shortHi n)
    (17 : Fin 18) ⟨0,by omega⟩

/-- The actual primitive bank above reaches its first terminal at
exactly the original placement clock and exact B0. All three
measured ingredients are proved on their actual local tape runs,
and joined at the real first terminals. No final run is a premise. -/
theorem texActualExpandedPlacementPrimitiveBankRun {a b : Nat}
    (n L m : Nat) (mp : 0<m) (fits : m≤L)
    (longLo longHi shortLo shortHi : Fin a → Bool)
    (ta : Int → Fin a) (tb : Int → Fin b) (A B : Int)
    (longGuide : ∀ i<L,let x:=ta (A+Int.ofNat i)
      longLo x=decide (i=0) ∧ longHi x=decide (i+1=L))
    (shortGuide : ∀ i<m,let x:=ta (A+Int.ofNat i)
      shortLo x=decide (i=0) ∧ shortHi x=decide (i+1=m))
    (ownsA ownsB : Int → Prop)
    (aGrant : ∀ i<L, ownsA (A+Int.ofNat i))
    (bGrant : ∀ i≤4*L+1+((n+1)*m-1), ownsB (B+Int.ofNat i)) :
    TexActualPlacementMeasuredEcho
      (texActualExpandedPlacementPrimitiveBank n longLo longHi shortLo shortHi)
      ⟨⟨0,by omega⟩,ta,tb,A,B⟩ ⟨18+4*(n+1)-1,by omega⟩
      (4*(L+L)+1+(n+1)*(m+m))
      (B+Int.ofNat (4*L+1+((n+1)*m-1))) ownsA ownsB := by
  let long : Table 16 a b := texActualPlacementAdvancingPairsCandidate longLo longHi 3
  let separator : Table 2 a b := signedRulerDriveTable (fun _ : Fin a=>true) .stay .right true
  let prior : Table 18 a b := phaseSpliceTable long separator (15 : Fin 16) (0 : Fin 2)
  let bank : Table (4*(n+1)) a b := texActualPlacementShortPairsCandidate shortLo shortHi n
  let seed : Configuration 16 a b := ⟨0,ta,tb,A,B⟩
  let longEnd := B+Int.ofNat (4*L)
  let sepEnd := longEnd+1
  have lp : 0<L := Nat.lt_of_lt_of_le mp fits
  have longLease (i : Nat) (hi : i≤4*L) : ownsB (B+Int.ofNat i) :=
    bGrant i (by omega)
  have first : TexActualPlacementMeasuredEcho long seed 15 (4*(L+L)) longEnd ownsA ownsB :=
    texActualPlacementAdvancingPairsCandidateRun longLo longHi ta tb A L lp longGuide
      ownsA ownsB aGrant 3 B longLease
  have aHome : ownsA A := by
    have h := aGrant 0 lp
    change ownsA (A+0) at h
    simpa only [Int.add_zero] using h
  have sepLease (i : Nat) (hi : i≤1) : ownsB (longEnd+Int.ofNat i) := by
    have addr : longEnd+Int.ofNat i=B+Int.ofNat (4*L+i) := by
      change B+Int.ofNat (4*L)+Int.ofNat i=B+Int.ofNat (4*L+i)
      calc
        _ = B+(Int.ofNat (4*L)+Int.ofNat i) := Int.add_assoc _ _ _
        _ = _ := congrArg (fun z : Int=>B+z) (Int.natCast_add (4*L) i).symm
    rw [addr]
    exact bGrant _ (by omega)
  have second : TexActualPlacementMeasuredEcho separator ⟨0,ta,tb,A,longEnd⟩ 1 1 sepEnd ownsA ownsB :=
    texActualPlacementMeasuredSeparatorRun ta tb A longEnd ownsA ownsB aHome sepLease
  have priorRun : TexActualPlacementMeasuredEcho prior (phaseSpliceOldCfg 2 seed)
      (17 : Fin 18) (4*(L+L)+1) sepEnd ownsA ownsB :=
    texActualPlacementMeasuredEchoAppend long separator (15 : Fin 16) (0 : Fin 2) (1 : Fin 2)
      seed (4*(L+L)) 1 (by decide) longEnd sepEnd ownsA ownsB first second
  have shortALease (i : Nat) (hi : i<m) : ownsA (A+Int.ofNat i) := aGrant i (Nat.lt_of_lt_of_le hi fits)
  have sepEndEq : sepEnd=B+Int.ofNat (4*L+1) := by
    change B+Int.ofNat (4*L)+Int.ofNat 1=B+Int.ofNat (4*L+1)
    calc
      _ = B+(Int.ofNat (4*L)+Int.ofNat 1) := Int.add_assoc _ _ _
      _ = _ := congrArg (fun z : Int=>B+z) (Int.natCast_add (4*L) 1).symm
  have shortLease (i : Nat) (hi : i≤(n+1)*m-1) : ownsB (sepEnd+Int.ofNat i) := by
    have addr : sepEnd+Int.ofNat i=B+Int.ofNat (4*L+1+i) := by
      rw [sepEndEq]
      calc
        _ = B+(Int.ofNat (4*L+1)+Int.ofNat i) := Int.add_assoc _ _ _
        _ = _ := congrArg (fun z : Int=>B+z) (Int.natCast_add (4*L+1) i).symm
    rw [addr]
    exact bGrant _ (by omega)
  have third : TexActualPlacementMeasuredEcho bank
      ⟨⟨0,by omega⟩,ta,tb,A,sepEnd⟩ ⟨4*(n+1)-1,by omega⟩
      ((n+1)*(m+m)) (sepEnd+Int.ofNat ((n+1)*m-1)) ownsA ownsB :=
    texActualPlacementShortPairsCandidateRun shortLo shortHi ta tb A sepEnd m mp shortGuide
      ownsA ownsB shortALease n shortLease
  have paid : 0<(n+1)*(m+m) := Nat.mul_pos (by omega) (by omega)
  have joined := texActualPlacementMeasuredEchoAppend prior bank (17 : Fin 18)
    (⟨0,by omega⟩ : Fin (4*(n+1))) (⟨4*(n+1)-1,by omega⟩ : Fin (4*(n+1)))
    (phaseSpliceOldCfg 2 seed) (4*(L+L)+1) ((n+1)*(m+m)) paid sepEnd
    (sepEnd+Int.ofNat ((n+1)*m-1)) ownsA ownsB priorRun third
  have modeEq : phaseSpliceNewMode 18 (⟨4*(n+1)-1,by omega⟩ : Fin (4*(n+1)))=
      (⟨18+4*(n+1)-1,by omega⟩ : Fin (18+4*(n+1))) := by
    apply Fin.ext
    change 18+(4*(n+1)-1)=18+4*(n+1)-1
    omega
  have endEq : sepEnd+Int.ofNat ((n+1)*m-1)=B+Int.ofNat (4*L+1+((n+1)*m-1)) := by
    rw [sepEndEq]
    calc
      _ = B+(Int.ofNat (4*L+1)+Int.ofNat ((n+1)*m-1)) := Int.add_assoc _ _ _
      _ = _ := congrArg (fun z : Int=>B+z) (Int.natCast_add (4*L+1) ((n+1)*m-1)).symm
  change TexActualPlacementMeasuredEcho (phaseSpliceTable prior bank (17 : Fin 18) ⟨0,by omega⟩)
    (phaseSpliceOldCfg (4*(n+1)) (phaseSpliceOldCfg 2 seed))
    (⟨18+4*(n+1)-1,by omega⟩ : Fin (18+4*(n+1)))
    (4*(L+L)+1+(n+1)*(m+m))
    (B+Int.ofNat (4*L+1+((n+1)*m-1))) ownsA ownsB
  rw [←modeEq,←endEq]
  exact joined

/-- Attach the literal primitive candidate to the actual old run at
its reached first header. This is one same spliced table and seed;
the pre-cut trace, first placement terminal, exact B0 and paid
lease follow from the real measured local bank, not from a supplied
placement execution. Historical table identity is not asserted. -/
theorem texActualExpandedPlacementPrimitiveBankAfterReachedHeader {q a b : Nat}
    (old : Table q a b) (gate : Fin q) (c : Configuration q a b)
    (cut n L m : Nat) (mp : 0<m) (fits : m≤L)
    (hit : (run old c cut).state=gate)
    (first : ∀ t<cut,(run old c t).state≠gate)
    (longLo longHi shortLo shortHi : Fin a → Bool)
    (longGuide : ∀ i<L,let w:=(run old c cut).tapeA ((run old c cut).headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L))
    (shortGuide : ∀ i<m,let w:=(run old c cut).tapeA ((run old c cut).headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m))
    (ownsA ownsB : Int → Prop)
    (aGrant : ∀ i<L, ownsA ((run old c cut).headA+Int.ofNat i))
    (bGrant : ∀ i≤4*L+1+((n+1)*m-1), ownsB ((run old c cut).headB+Int.ofNat i)) :
    let psize := 18+4*(n+1)
    let bank := texActualExpandedPlacementPrimitiveBank n longLo longHi shortLo shortHi
    let S := phaseSpliceTable old bank gate ⟨0,by omega⟩
    let R := run S (phaseSpliceOldCfg psize c)
    let x := run old c cut
    let placement := 4*(L+L)+1+(n+1)*(m+m)
    let stop := phaseSpliceNewMode q (⟨psize-1,by dsimp [psize]; omega⟩ : Fin psize)
    (∀ t≤cut, R t=phaseSpliceOldCfg psize (run old c t)) ∧
    (∀ t<cut+placement, (R t).state≠stop) ∧
    R (cut+placement)=⟨stop,x.tapeA,x.tapeB,x.headA,x.headB+Int.ofNat (4*L+1+((n+1)*m-1))⟩ ∧
    (∀ i≤placement, ownsA (R (cut+i)).headA ∧ ownsB (R (cut+i)).headB) := by
  intro psize bank S R x placement stop
  let launch : Fin psize := ⟨0,by dsimp [psize]; omega⟩
  let localSeed : Configuration psize a b := ⟨launch,x.tapeA,x.tapeB,x.headA,x.headB⟩
  have measured : TexActualPlacementMeasuredEcho bank localSeed (⟨psize-1,by dsimp [psize]; omega⟩ : Fin psize)
      placement (x.headB+Int.ofNat (4*L+1+((n+1)*m-1))) ownsA ownsB :=
    texActualExpandedPlacementPrimitiveBankRun n L m mp fits longLo longHi shortLo shortHi
      x.tapeA x.tapeB x.headA x.headB longGuide shortGuide ownsA ownsB aGrant bGrant
  obtain ⟨early,land,visits⟩ := measured
  have seedEq : phaseSpliceView launch (run old c cut)=localSeed := rfl
  have joined := runPhaseSpliceAtFirst old bank gate launch c cut hit first
  have before (t : Nat) (ht : t≤cut) : R t=phaseSpliceOldCfg psize (run old c t) :=
    joined.1 t ht
  have after (j : Nat) (hj : 0<j) : R (cut+j)=phaseSpliceNewCfg q (run bank localSeed j) := by
    have eq := joined.2 (j-1)
    rw [show j-1+1=j by omega,seedEq] at eq
    exact eq
  have paid : 0<placement := by dsimp [placement]; omega
  refine ⟨before,?_,?_,?_⟩
  · intro t ht bad
    by_cases pre : t≤cut
    · rw [before t pre] at bad
      have v := congrArg (fun w : Fin (q+psize)=>w.val) bad
      change (run old c t).state.val=q+(psize-1) at v
      have bound := (run old c t).state.isLt
      omega
    · let j := t-cut
      have pos : 0<j := by dsimp [j]; omega
      have bound : j<placement := by dsimp [j]; omega
      have clock : cut+j=t := by dsimp [j]; omega
      rw [←clock,after j pos] at bad
      have v := congrArg (fun w : Fin (q+psize)=>w.val) bad
      change q+(run bank localSeed j).state.val=q+(psize-1) at v
      exact (early j bound) (Fin.ext (Nat.add_left_cancel v))
  · rw [after placement paid]
    exact congrArg (phaseSpliceNewCfg q) land
  · intro i hi
    cases i with
    | zero =>
      change ownsA (R cut).headA ∧ ownsB (R cut).headB
      rw [before cut (Nat.le_refl _)]
      change ownsA x.headA ∧ ownsB x.headB
      have a := aGrant 0 (Nat.lt_of_lt_of_le mp fits)
      have b := bGrant 0 (Nat.zero_le _)
      change ownsA (x.headA+0) at a
      change ownsB (x.headB+0) at b
      exact ⟨by simpa only [Int.add_zero] using a,by simpa only [Int.add_zero] using b⟩
    | succ j =>
      rw [after (j+1) (Nat.zero_lt_succ _)]
      exact visits (j+1) hi

end TwoTapes.Physical.Preparation
