module
public import WindowTexOriginalActualEmittedWriteTailMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualEmittedCount (counts : Nat→Nat) : Nat→Nat
  | 0=>0
  | n+1=>texOriginalActualEmittedCount counts n+counts n

/-- Runtime emission loop for one fixed logical lane. The only
terminal is the actual independently authored first-nonemitted flag.
Each prior slot, including an empty emitted prefix, executes the
same measured writer and tail, with the signed B head advancing
exactly by that slot's actual valid prefix length. -/
theorem texOriginalActualEmittedRuntimeMeasured {p h b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (dir : Motion) (dirLive : dir≠.stay)
    (low shortHigh stop : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (c : Configuration 8 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (A1 : Int) (slots start n K m : Nat) (mp : 0<m) (kp : 0<K)
    (stopLive : start+n<slots)
    (atA : c.headA=A1+Int.ofNat (start*(K*m)))
    (chart : TexActualMovingPostParentLowChartMaterial A1 slots K m low c)
    (counts : Nat→Nat)
    (countLe : ∀ i<n,counts i≤m)
    (flag : ∀ i≤n,stop (c.tapeA (A1+Int.ofNat ((start+i)*(K*m))))=decide (i=n))
    (hChart : ∀ i<n,∀ t<m,shortHigh (c.tapeA (A1+Int.ofNat ((start+i)*(K*m))+Int.ofNat t))=decide (t+1=m))
    (valid : ∀ i<n,∀ t<m,(texEpochIncomingSlotDatum hp E
      (c.tapeA (A1+Int.ofNat ((start+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts i))
    (ownsA ownsB writesB : Int→Prop)
    (lease : ∀ i<slots,∀ t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (leaseB : ∀ d≤texOriginalActualEmittedCount counts n,ownsB (signedRulerAddress c.headB dir d))
    (grant : ∀ d<texOriginalActualEmittedCount counts n,writesB (signedRulerAddress c.headB dir d)) :
    let cycle := texOriginalActualEmittedWriteTailTable hp hd hh hr gr E lane dir low shortHigh
    let T := texOriginalActualEmittedGateTable cycle texOriginalActualEmittedWriteTailDone stop
    let R := run T c
    let stride := K*m+3
    let paid := n*stride+1
    let y := R paid
    let B := signedRulerAddress c.headB dir
    let C := texOriginalActualEmittedCount counts
    (∀ t<paid,(R t).state≠1) ∧ y.state=1 ∧ y.headA=A1+Int.ofNat ((start+n)*(K*m)) ∧
    y.headB=B (C n) ∧ y.tapeA=c.tapeA ∧
    (∀ i<n,∀ t<counts i,y.tapeB (B (C i+t))=texOriginalActualEmittedStationaryLanePut hp hd hh hr gr E lane
      (texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((start+i)*(K*m))+Int.ofNat t)) lane).1
      (c.tapeB (B (C i+t)))) ∧
    (∀ z,(∀ d<C n,z≠B d)→y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro cycle T R stride paid y B C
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
  have Bzero : B 0=c.headB := by change c.headB+dir.delta*Int.ofNat 0=c.headB; simp
  have coords (i t : Nat) : signedRulerAddress (B i) dir t=B (i+t) := by
    change c.headB+dir.delta*Int.ofNat i+dir.delta*Int.ofNat t=c.headB+dir.delta*Int.ofNat (i+t)
    have cast : Int.ofNat (i+t)=Int.ofNat i+Int.ofNat t := (Int.ofNat_add_ofNat _ _).symm
    rw [cast,Int.mul_add,Int.add_assoc]
  have cstep (i : Nat) : C (i+1)=C i+counts i := rfl
  have mono (i j : Nat) (le : i≤j) : C i≤C j := by
    induction j with
    | zero=>
      have eq : i=0 := by omega
      rw [eq]
    | succ j ih =>
      by_cases eq : i=j+1
      · rw [eq]
      · rw [cstep]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
  have width : 0<K*m := Nat.mul_pos kp mp
  have ownSlot (i : Nat) (hi : i<slots) : ownsA (A1+Int.ofNat (i*(K*m))) := by
    simpa only [Nat.add_zero] using lease i hi 0 width
  have compose (s t : Nat) : R (s+t)=run T (R s) t := by
    induction t with
    | zero=>rfl
    | succ t ih=>
      change step T (R (s+t))=step T (run T (R s) t)
      rw [ih]
  have prefixes (j : Nat) (hj : j≤n) :
      let x := R (j*stride)
      x.state=0 ∧ x.headA=A1+Int.ofNat ((start+j)*(K*m)) ∧ x.headB=B (C j) ∧ x.tapeA=c.tapeA ∧
      (∀ i<j,∀ t<counts i,x.tapeB (B (C i+t))=texOriginalActualEmittedStationaryLanePut hp hd hh hr gr E lane
        (texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((start+i)*(K*m))+Int.ofNat t)) lane).1
        (c.tapeB (B (C i+t)))) ∧
      (∀ z,(∀ d<C j,z≠B d)→x.tapeB z=c.tapeB z) ∧
      (∀ t≤j*stride,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
      (∀ t<j*stride,(R t).state≠1) := by
    induction j with
    | zero =>
      dsimp only
      simp only [Nat.zero_mul,Nat.add_zero]
      refine ⟨entry,atA,Bzero.symm,rfl,?_,fun _ _=>rfl,?_,?_⟩
      · intro i hi
        omega
      · intro t ht
        have eq : t=0 := by omega
        subst t
        exact ⟨atA.symm ▸ ownSlot start (by omega),Bzero ▸ leaseB 0 (Nat.zero_le _)⟩
      · intro t ht; omega
    | succ j ih =>
      obtain ⟨mode,ah,bh,held,prev,exterior,visits,first⟩ := ih (by omega)
      let x := R (j*stride)
      let localView := phaseSpliceView (0:Fin 2) x
      have currA : localView.headA=A1+Int.ofNat ((start+j)*(K*m)) := ah
      have currChart : TexActualMovingPostParentLowChartMaterial A1 slots K m low localView := by
        intro i hi t ht
        rw [show localView.tapeA=c.tapeA from held]
        exact chart i hi t ht
      have highNow (t : Nat) (ht : t<m) : shortHigh (localView.tapeA (localView.headA+Int.ofNat t))=decide (t+1=m) := by
        rw [currA,show localView.tapeA=c.tapeA from held]
        exact hChart j (by omega) t ht
      have validNow (t : Nat) (ht : t<m) :
          (texEpochIncomingSlotDatum hp E (localView.tapeA (localView.headA+Int.ofNat t)) lane).2=decide (t<counts j) := by
        rw [currA,show localView.tapeA=c.tapeA from held]
        exact valid j (by omega) t ht
      have bLocal (t : Nat) : signedRulerAddress localView.headB dir t=B (C j+t) := by
        change signedRulerAddress x.headB dir t=_
        rw [bh]
        exact coords _ _
      have bound := mono (j+1) n hj
      rw [cstep] at bound
      have ownB (t : Nat) (ht : t≤counts j) : ownsB (signedRulerAddress localView.headB dir t) := by
        rw [bLocal]
        have below : C j+t≤C n:=(Nat.add_le_add_left ht (C j)).trans bound
        exact leaseB (C j+t) below
      have writeB (t : Nat) (ht : t<counts j) : writesB (signedRulerAddress localView.headB dir t) := by
        rw [bLocal]
        have below : C j+t<C n:=(Nat.add_lt_add_left ht (C j)).trans_le bound
        exact grant (C j+t) below
      have next := texOriginalActualEmittedWriteTailMeasured hp hd hh hr gr E lane dir dirLive low shortHigh
        localView rfl A1 slots (start+j) K m (counts j) mp kp (by omega) (countLe j (by omega)) currA currChart
        highNow validNow ownsA ownsB writesB lease ownB writeB
      let seed := phaseSpliceOldCfg 4 localView
      let z := run cycle seed (K*m+2)
      obtain ⟨early,hit,aEnd,bEnd,aHeld,written,outside,localVisits⟩ := next
      have test : stop (x.tapeA x.headA)=false := by
        rw [held,ah,flag j (by omega),decide_eq_false (by omega)]
      let gateSeed : Configuration 8 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b):=⟨0,seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩
      have xMode : x.state=0 := mode
      have eqSeed:x=gateSeed:=by
        have eta : x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩:=by cases x; rfl
        calc
          x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩:=eta
          _=gateSeed:=by rw [xMode]; rfl
      have replay(t:Nat):run T x t=run T gateSeed t:=congrArg (fun cfg=>run T cfg t) eqSeed
      obtain ⟨localPrefix,localEnd,localFirst⟩ :=
        texOriginalActualEmittedGateMountCycle cycle texOriginalActualEmittedWriteTailDone stop seed
          rfl test (K*m+2) (by omega) early hit
      have strideEq:stride=1+(K*m+2):=by dsimp [stride]; omega
      have endLocal:run T x stride=⟨0,z.tapeA,z.tapeB,z.headA,z.headB⟩:=by
        rw [replay,strideEq]
        exact localEnd
      have endCfg : R ((j+1)*stride)=⟨0,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by
        have time:(j+1)*stride=j*stride+stride:=Nat.succ_mul _ _
        rw [time,compose]
        exact endLocal
      have localAll (t : Nat) (ht : t≤stride) : ownsA (run T x t).headA ∧ ownsB (run T x t).headB := by
        by_cases zero : t=0
        · subst t
          exact ⟨ah.symm ▸ ownSlot _ (by omega),bh.symm ▸ leaseB _ (mono j n (by omega))⟩
        · by_cases last : t=stride
          · subst t
            rw [endLocal]
            exact localVisits _ le_rfl
          · have split : t=1+(t-1) := by omega
            have preExact : run T gateSeed (1+(t-1))=phaseSpliceNewCfg 2 (run cycle seed (t-1)):=localPrefix (t-1) (by dsimp [stride] at *; omega)
            rw [replay,split,preExact]
            exact localVisits _ (by dsimp [stride] at *; omega)
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [endCfg]
      · rw [endCfg]
        exact aEnd.trans (by rw [Nat.add_assoc])
      · rw [endCfg,bEnd,bLocal,cstep]
      · rw [endCfg]
        exact aHeld.trans held
      · intro i hi t ht
        rw [endCfg]
        by_cases same : i=j
        · subst i
          have current := written t ht
          rw [bLocal] at current
          change z.tapeB (B (C j+t))=_ at current
          have fresh : x.tapeB (B (C j+t))=c.tapeB (B (C j+t)) := by
            apply exterior
            intro d hd eq
            have same := inject _ _ eq
            omega
          rw [show localView.tapeA=c.tapeA from held,currA,show localView.tapeB=x.tapeB from rfl,fresh] at current
          exact current
        · have prevEnd : C i+counts i≤C j := by rw [←cstep]; exact mono (i+1) j (by omega)
          have away (v : Nat) (hv : v<counts j) : B (C i+t)≠signedRulerAddress localView.headB dir v := by
            rw [bLocal]; intro eq
            have same := inject _ _ eq
            omega
          exact (outside _ away).trans (prev i (by omega) t ht)
      · intro v hv
        rw [endCfg]
        exact (outside v (fun d hd=>by rw [bLocal]; exact hv _ (by rw [cstep]; omega))).trans
          (exterior v (fun d hd=>hv d (by rw [cstep]; omega)))
      · intro t ht
        by_cases old : t≤j*stride
        · exact visits t old
        · have time : t=j*stride+(t-j*stride) := by omega
          rw [time,compose]
          exact localAll _ (by rw [Nat.succ_mul] at ht; omega)
      · intro t ht
        by_cases old : t<j*stride
        · exact first t old
        · have time : t=j*stride+(t-j*stride) := by omega
          rw [time,compose]
          change (run T x (t-j*stride)).state≠1
          rw [replay]
          exact localFirst _ (by rw [Nat.succ_mul] at ht; dsimp [stride] at *; omega)
  obtain ⟨mode,ah,bh,held,written,outside,visits,first⟩ := prefixes n le_rfl
  let x := R (n*stride)
  have stopTrue : stop (x.tapeA x.headA)=true := by
    have hA:x.headA=A1+Int.ofNat ((start+n)*(K*m)):=ah
    have hT:x.tapeA=c.tapeA:=held
    rw [hA,hT]
    exact (flag n le_rfl).trans (decide_eq_true_eq.mpr rfl)
  have done : y=⟨1,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by
    dsimp [y,paid]
    rw [compose]
    exact texOriginalActualEmittedGateStops cycle texOriginalActualEmittedWriteTailDone stop x mode stopTrue
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases early : t<n*stride
    · exact first t early
    · have eq : t=n*stride := by dsimp [paid] at ht; omega
      rw [eq,mode]; decide
  · rw [done]
  · rw [done]; exact ah
  · rw [done]; exact bh
  · rw [done]; exact held
  · rw [done]; exact written
  · rw [done]; exact outside
  · intro t ht
    by_cases early : t≤n*stride
    · exact visits t early
    · have eq : t=paid := by dsimp [paid] at *; omega
      rw [eq,show R paid=y from rfl,done,ah,bh]
      exact ⟨ownSlot _ stopLive,leaseB _ le_rfl⟩

end TwoTapes.Physical.Preparation
