module
public import WindowTexOriginalActualEmittedStationaryLanePut
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual one-slot emitted prefix on the fixed physical carrier.
Every short slot cell is visited; B moves in the signed stationary
direction iff an actual valid outgoing prefix digit is deposited,
including the final valid digit. Empty emissions move B not at all.
The A short-high selector is independently authored during reset
or template placement; the data validity is never a head mark. -/
def texOriginalActualEmittedOneSlotTable {p h b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (dir : Motion)
    (shortHigh : Fin (2*TexOriginalDirectDonorA p h) → Bool) :
    Table 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b) :=
  fun q x y=>if q=0 then
    let v := texEpochIncomingSlotDatum hp E x lane
    ⟨if shortHigh x then 1 else 0,x,
      if v.2 then texOriginalActualEmittedStationaryLanePut hp hd hh hr gr E lane v.1 y else y,
      if shortHigh x then .stay else .right,if v.2 then dir else .stay⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualEmittedOneSlotMeasured {p h b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (dir : Motion) (dirLive : dir≠.stay)
    (shortHigh : Fin (2*TexOriginalDirectDonorA p h) → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (m count : Nat) (mp : 0<m) (countLe : count≤m)
    (hChart : ∀ i<m,shortHigh (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m))
    (valid : ∀ i<m,(texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) lane).2=decide (i<count))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤count,ownsB (signedRulerAddress c.headB dir i))
    (_grant : ∀ i<count,writesB (signedRulerAddress c.headB dir i)) :
    let T := texOriginalActualEmittedOneSlotTable hp hd hh hr gr E lane dir shortHigh
    let R := run T c
    let A := fun i=>c.headA+Int.ofNat i
    let B := signedRulerAddress c.headB dir
    let datum := fun i=>texEpochIncomingSlotDatum hp E (c.tapeA (A i)) lane
    let put := fun i=>texOriginalActualEmittedStationaryLanePut hp hd hh hr gr E lane (datum i).1 (c.tapeB (B i))
    ∀ t≤m,
      (R t).state=(if t=m then 1 else 0) ∧ (R t).headA=A (min t (m-1)) ∧ (R t).headB=B (min t count) ∧
      (R t).tapeA=c.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<min t count,(R t).tapeB (B i)=put i) ∧
      (∀ z,(∀ i<min t count,z≠B i) → (R t).tapeB z=c.tapeB z) := by
  intro T R A B datum put t cap
  have inject (i j : Nat) (eq : B i=B j) : i=j := by
    change c.headB+dir.delta*Int.ofNat i=c.headB+dir.delta*Int.ofNat j at eq
    cases dir with
    | stay=>exact (dirLive rfl).elim
    | left=>
      change c.headB+(-1)*Int.ofNat i=c.headB+(-1)*Int.ofNat j at eq
      have same : Int.ofNat i=Int.ofNat j := by omega
      exact Int.ofNat_inj.mp same
    | right=>
      change c.headB+1*Int.ofNat i=c.headB+1*Int.ofNat j at eq
      have same : Int.ofNat i=Int.ofNat j := by omega
      exact Int.ofNat_inj.mp same
  have advance (i : Nat) : B i+dir.delta=B (i+1) := by
    change c.headB+dir.delta*Int.ofNat i+dir.delta=c.headB+dir.delta*Int.ofNat (i+1)
    have plus : Int.ofNat (i+1)=Int.ofNat i+1 := (Int.ofNat_add_ofNat i 1).symm
    rw [plus,Int.mul_add,Int.mul_one,Int.add_assoc]
  have echo {d : Nat} (tape : Int → Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  induction t with
  | zero =>
    have a0 : A 0=c.headA := Int.add_zero _
    have b0 : B 0=c.headB := by change c.headB+dir.delta*Int.ofNat 0=c.headB; simp
    refine ⟨?_,?_,?_,rfl,?_,?_,?_,fun _ _=>rfl⟩
    · change c.state=(if 0=m then 1 else 0)
      rw [entry,ite_eq_right (Nat.ne_of_lt mp)]
    · rw [Nat.zero_min,a0]
      rfl
    · rw [Nat.zero_min,b0]
      rfl
    · change ownsA c.headA
      rw [←a0]
      exact leaseA 0 mp
    · change ownsB c.headB
      rw [←b0]
      exact leaseB 0 (Nat.zero_le _)
    · intro i hi
      omega
  | succ t ih =>
    have ht : t<m := by omega
    obtain ⟨mode,ha,hb,held,_,_,written,outside⟩ := ih (by omega)
    rw [ite_eq_right (Nat.ne_of_lt ht)] at mode
    have ai : min t (m-1)=t := Nat.min_eq_left (by omega)
    rw [ai] at ha
    have live : (datum t).2=decide (t<count) := valid t ht
    have last : shortHigh ((R t).tapeA ((R t).headA))=decide (t+1=m) := by rw [held,ha]; exact hChart t ht
    let newTape := if t<count then overwrite (R t).tapeB (B t) (put t) else (R t).tapeB
    have next : R (t+1)=⟨if t+1=m then 1 else 0,c.tapeA,newTape,A (min (t+1) (m-1)),B (min (t+1) count)⟩ := by
      change step T (R t)=_
      unfold step
      dsimp only
      rw [mode,ha,held]
      unfold T texOriginalActualEmittedOneSlotTable
      rw [ite_eq_left rfl]
      have shortMark : shortHigh (c.tapeA (A t))=decide (t+1=m) := hChart t ht
      have liveMark : (texEpochIncomingSlotDatum hp E (c.tapeA (A t)) lane).2=decide (t<count) := live
      dsimp only
      rw [shortMark,liveMark]
      by_cases capHit : t+1=m
      · have aidx : min (t+1) (m-1)=t := by omega
        rw [aidx]
        simp only [capHit,decide_true,ite_true]
        by_cases deposit : t<count
        · have old : (R t).tapeB (B t)=c.tapeB (B t) := by
            apply outside
            intro i hi eq
            have eqi := inject t i eq
            omega
          have pidx : min t count=t := Nat.min_eq_left (Nat.le_of_lt deposit)
          have countEq : count=m := by omega
          rw [pidx] at hb
          rw [hb,old,Nat.min_eq_right countLe]
          simp only [deposit,decide_true,ite_true,Motion.delta,Int.add_zero,echo,newTape,put,datum]
          change (⟨1,c.tapeA,overwrite (R t).tapeB (B t) (put t),A t,B t+dir.delta⟩ :
            Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))=
            ⟨1,c.tapeA,overwrite (R t).tapeB (B t) (put t),A t,B count⟩
          rw [advance,capHit,countEq]
        · have pidx : min t count=count := Nat.min_eq_right (by omega)
          rw [pidx] at hb
          rw [hb,Nat.min_eq_right countLe]
          simp [deposit,newTape,Motion.delta,echo]
      · have aidx : min (t+1) (m-1)=t+1 := Nat.min_eq_left (by omega)
        have aStep : A t+1=A (t+1) := by
          change c.headA+Int.ofNat t+1=c.headA+Int.ofNat (t+1)
          have plus : Int.ofNat (t+1)=Int.ofNat t+1 := (Int.ofNat_add_ofNat t 1).symm
          rw [plus,Int.add_assoc]
        rw [aidx]
        simp only [capHit,decide_false,ite_false]
        by_cases deposit : t<count
        · have old : (R t).tapeB (B t)=c.tapeB (B t) := by
            apply outside
            intro i hi eq
            have eqi := inject t i eq
            omega
          have pidx : min t count=t := Nat.min_eq_left (Nat.le_of_lt deposit)
          have nextidx : min (t+1) count=t+1 := Nat.min_eq_left (by omega)
          rw [pidx] at hb
          rw [hb,old]
          simp only [deposit,decide_true,ite_true,Bool.false_eq_true,ite_false,Motion.delta,echo,newTape,nextidx,put,datum]
          change (⟨0,c.tapeA,overwrite (R t).tapeB (B t) (put t),A t+1,B t+dir.delta⟩ :
            Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))=
            ⟨0,c.tapeA,overwrite (R t).tapeB (B t) (put t),A (t+1),B (t+1)⟩
          rw [aStep,advance]
        · have pidx : min t count=count := Nat.min_eq_right (by omega)
          have nextidx : min (t+1) count=count := Nat.min_eq_right (by omega)
          rw [pidx] at hb
          rw [hb]
          simp only [deposit,decide_false,ite_eq_right Bool.false_ne_true,Motion.delta,Int.add_zero,echo,newTape,nextidx]
          rw [aStep]
          rfl
    rw [next]
    have aBound : min (t+1) (m-1)<m := (Nat.min_le_right _ _).trans_lt (Nat.sub_lt mp (by decide))
    refine ⟨rfl,rfl,rfl,rfl,leaseA _ aBound,leaseB _ (Nat.min_le_right _ _),?_,?_⟩
    · intro i hi
      change newTape (B i)=put i
      dsimp [newTape]
      by_cases deposit : t<count
      · rw [ite_eq_left deposit]
        by_cases now : i=t
        · subst i
          simp [overwrite]
        · have ne : B i≠B t := fun eq=>now (inject i t eq)
          rw [overwrite,ite_eq_right ne]
          exact written i (by omega)
      · rw [ite_eq_right deposit]
        exact written i (by omega)
    · intro z disjoint
      change newTape z=c.tapeB z
      dsimp [newTape]
      by_cases deposit : t<count
      · rw [ite_eq_left deposit]
        have away : z≠B t := disjoint t (by omega)
        rw [overwrite,ite_eq_right away]
        exact outside z (fun i hi=>disjoint i (by omega))
      · rw [ite_eq_right deposit]
        exact outside z (fun i hi=>disjoint i (by omega))

end TwoTapes.Physical.Preparation
