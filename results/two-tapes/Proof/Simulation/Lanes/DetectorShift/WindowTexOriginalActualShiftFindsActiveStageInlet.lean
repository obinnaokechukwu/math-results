module
public import WindowTexActualSuccessShiftPrimitiveRows
public import WindowTexCyclicMeasuredParkedBSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualShiftChildRightSeek {a b : Nat} (guide : Fin b→Bool) : Table 2 a b :=
  fun q x y=>if q=0 then ⟨if guide y then 1 else 0,x,y,.stay,if guide y then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Actual outgoing prefix has reached W+a and A short high.
After its retained-start cue is stamped, seek the true parent
right guide Bc−1 (not a local sign or saved-left flag), pay one
B-left to the original measured short high Bc−2, then one A-right
to the disjoint active stage near. All tape words and cues echo.
The expanded parent-local B span makes the cost O(m), independent
of L or the current slot ordinal. -/
theorem texOriginalActualShiftFindsActiveStageInlet {a b : Nat}
    (guide : Fin b→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (Aj W Bc : Int) (m used n : Nat) (mp : 0<m) (fit : used≤m) (nPos : 0<n)
    (atA : c.headA=Aj+Int.ofNat (m-1)) (atB : c.headB=W+Int.ofNat used)
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (chart : ∀ z,c.headB≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB : Int→Prop)
    (ownA : ownsA c.headA) (nearA : ownsA (Aj+Int.ofNat m))
    (lease : ∀ z,c.headB≤z→z≤Bc-1 → ownsB z) :
    let seek := texOriginalActualShiftChildRightSeek (a:=a) guide
    let back := texActualSuccessShiftLeaveBLeft (a:=a) (b:=b)
    let cross := texActualSuccessShiftLeaveARight (a:=a) (b:=b)
    let pair := phaseSpliceTable seek back (1:Fin 2) (0:Fin 2)
    let T := phaseSpliceTable pair cross (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    let d := ((Bc-1)-c.headB).toNat+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) (d+1+1)
      (phaseSpliceNewMode 4 (1:Fin 2)) (Aj+Int.ofNat m) (Bc-2) ownsA ownsB ∧ d+1+1≤(n+4)*m := by
  intro seek back cross pair T d
  have nCap : 3*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
  have upper : c.headB≤Bc-2 := by
    rw [atB,layout]
    have le : Int.ofNat used≤Int.ofNat m := Int.ofNat_le.mpr fit
    have cap : Int.ofNat (3*m)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr nCap
    have mInt : 0<Int.ofNat m := Int.ofNat_lt.mpr mp
    change (used:Int)≤(m:Int) at le
    change ((3*m:Nat):Int)≤(((n+2)*m:Nat):Int) at cap
    change 0<(m:Int) at mInt
    change W+(used:Int)≤W+(((n+2)*m:Nat):Int)-2
    omega
  have cast : Int.ofNat ((Bc-1)-c.headB).toNat=(Bc-1)-c.headB := Int.toNat_of_nonneg (by omega)
  have addr (i : Nat) : signedRulerAddress c.headB .right i=c.headB+Int.ofNat i := by simp [signedRulerAddress,Motion.delta]
  have points (i : Nat) (hi : i<d) : c.headB≤signedRulerAddress c.headB .right i ∧ signedRulerAddress c.headB .right i≤Bc-1 := by
    rw [addr]
    have cap : Int.ofNat i≤Int.ofNat ((Bc-1)-c.headB).toNat := Int.ofNat_le.mpr (by dsimp [d] at hi; omega)
    rw [cast] at cap
    have nn : 0≤Int.ofNat i := Int.natCast_nonneg _
    omega
  have mark (i : Nat) (hi : i<d) : guide (c.tapeB (signedRulerAddress c.headB .right i))=decide (i+1=d) := by
    rw [chart _ (points i hi).1 (points i hi).2]
    apply decide_eq_decide.mpr
    rw [addr]
    dsimp [d]
    omega
  have row (x : Fin a) (y : Fin b) : seek 0 x y=
      ⟨if guide y then 1 else 0,x,y,.stay,if guide y then .stay else .right⟩ := rfl
  obtain ⟨early,hit,bHead,held⟩ := texMeasuredParkedBSeek seek (0:Fin 2) (1:Fin 2) guide .right row c d (Nat.succ_pos _) entry mark
    ownsA ownsB ownA (fun i hi=>lease _ (points i hi).1 (points i hi).2)
  have bEnd : (run seek c d).headB=Bc-1 := by
    rw [bHead,addr,show d-1=((Bc-1)-c.headB).toNat by dsimp [d],cast]
    omega
  have first : ReadOnlyBankRun seek c d 1 c.headA (Bc-1) ownsA ownsB := by
    refine ⟨fun t ht=>by rw [early t ht]; decide,?_,?_⟩
    · let v := run seek c d
      have eta : v=⟨v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ := by cases v; rfl
      change v=_
      rw [eta,hit,(held d le_rfl).2.1,(held d le_rfl).2.2.1,(held d le_rfl).1,bEnd]
    · intro t ht; exact ⟨(held t ht).2.2.2.1,(held t ht).2.2.2.2⟩
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,Bc-1⟩
  have echo {n : Nat} (tape : Int→Fin n) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have backEnd : run back x 1=⟨1,c.tapeA,c.tapeB,c.headA,Bc-2⟩ := by
    change step back x=_
    unfold step
    dsimp only [back,x,texActualSuccessShiftLeaveBLeft]
    rw [ite_eq_left rfl,echo,echo]
    simp only [Motion.delta,Int.add_zero]
    have backShift : Bc-1+(-1)=Bc-2 := by omega
    rw [backShift]
  have backRun : ReadOnlyBankRun back x 1 1 c.headA (Bc-2) ownsA ownsB := by
    refine ⟨?_,backEnd,?_⟩
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨ownA,lease (Bc-1) (by omega) le_rfl⟩
      · rw [backEnd]; exact ⟨ownA,lease (Bc-2) upper (by omega)⟩
  have both := readOnlyBankAppend seek back c d 1 (1:Fin 2) (0:Fin 2) (1:Fin 2)
    c.headA (Bc-1) c.headA (Bc-2) ownsA ownsB first backRun (by decide)
  let z : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,Bc-2⟩
  have crossEnd : run cross z 1=⟨1,c.tapeA,c.tapeB,Aj+Int.ofNat m,Bc-2⟩ := by
    change step cross z=_
    unfold step
    dsimp only [cross,z,texActualSuccessShiftLeaveARight]
    rw [ite_eq_left rfl,echo,echo,atA]
    simp only [Motion.delta,Int.add_zero]
    have crossShift : Aj+Int.ofNat (m-1)+1=Aj+Int.ofNat m := by
      change Aj+((m-1:Nat):Int)+1=Aj+(m:Int)
      omega
    rw [crossShift]
  have crossRun : ReadOnlyBankRun cross z 1 1 (Aj+Int.ofNat m) (Bc-2) ownsA ownsB := by
    refine ⟨?_,crossEnd,?_⟩
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨ownA,lease (Bc-2) upper (by omega)⟩
      · rw [crossEnd]; exact ⟨nearA,lease (Bc-2) upper (by omega)⟩
  refine ⟨readOnlyBankAppend pair cross (phaseSpliceOldCfg 2 c) (d+1) 1 (phaseSpliceNewMode 2 (1:Fin 2))
    (0:Fin 2) (1:Fin 2) c.headA (Bc-2) (Aj+Int.ofNat m) (Bc-2) ownsA ownsB both crossRun (by decide),?_⟩
  dsimp [d]
  rw [atB,layout]
  have h : ((W+Int.ofNat ((n+2)*m)-1)-(W+Int.ofNat used)).toNat≤(n+2)*m-1 := by
    apply Int.toNat_le.mpr
    change W+(((n+2)*m:Nat):Int)-1-(W+(used:Int))≤((((n+2)*m-1):Nat):Int)
    have sub : ((((n+2)*m-1):Nat):Int)=(((n+2)*m:Nat):Int)-1 := Int.ofNat_sub (by omega)
    rw [sub]
    have nonneg : 0≤(used:Int) := Int.natCast_nonneg _
    omega
  rw [show (n+4)*m=(n+2)*m+2*m by rw [←Nat.add_mul]]
  omega

end TwoTapes.Physical.Preparation
