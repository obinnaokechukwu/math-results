module
public import WindowTexOriginalActualRetainedReturnsToAuthoredEdge
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualRetainedLeaveStationaryEdge {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.stay,.right⟩ else ⟨q,x,y,.stay,.stay⟩

/-- From the actual newly authored temporary stationary edge, return
A to its physically painted slot-1 origin. Then pay one B-right
crossing before looking for W-left: this explicitly avoids the
stationary left bit if the emitted interval was empty at D0.
The actual fixed local guide makes the remaining seek unique. -/
theorem texOriginalActualRetainedFindsWFromEdge {a b : Nat}
    (homeA : Fin a → Bool) (windowLeft : Fin b → Bool)
    (c : Configuration 2 a b) (entry : c.state=0)
    (A1 W : Int) (aRange : A1≤c.headA) (bRange : c.headB<W)
    (chartA : ∀ z,A1≤z → z≤c.headA → homeA (c.tapeA z)=decide (z=A1))
    (chartB : ∀ z,c.headB<z → z≤W → windowLeft (c.tapeB z)=decide (z=W))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ z,A1≤z → z≤c.headA → ownsA z)
    (leaseB : ∀ z,c.headB≤z → z≤W → ownsB z) :
    let seekA := taggedSeekTable .a .reverse homeA (fun _ : Fin b=>false)
    let cross := texOriginalActualRetainedLeaveStationaryEdge (a:=a) (b:=b)
    let seekB := taggedSeekTable .b .forward (fun _ : Fin a=>false) windowLeft
    let mid := phaseSpliceTable seekA cross (1:Fin 2) (0:Fin 2)
    let T := phaseSpliceTable mid seekB (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    let pa := (c.headA-A1).toNat+1
    let pb := (W-(c.headB+1)).toNat+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)) (pa+1+pb)
      (phaseSpliceNewMode 4 (1:Fin 2)) A1 W ownsA ownsB := by
  intro seekA cross seekB mid T pa pb
  have ca : Int.ofNat (c.headA-A1).toNat=c.headA-A1 := Int.toNat_of_nonneg (by omega)
  have ac (i : Nat) : SeekSide.a.aColumn .reverse c.headA i=c.headA-Int.ofNat i := rfl
  have ap (i : Nat) (hi : i<pa) : A1≤SeekSide.a.aColumn .reverse c.headA i ∧ SeekSide.a.aColumn .reverse c.headA i≤c.headA := by
    rw [ac]
    have cap : Int.ofNat i≤Int.ofNat (c.headA-A1).toNat := Int.ofNat_le.mpr (by dsimp [pa] at hi; omega)
    rw [ca] at cap
    have nn : 0≤Int.ofNat i := Int.natCast_nonneg _
    omega
  have seesA (i : Nat) (hi : i<pa) :
      seekSees .a homeA (fun _ : Fin b=>false) (c.tapeA (SeekSide.a.aColumn .reverse c.headA i))
        (c.tapeB (SeekSide.a.bColumn .reverse c.headB i))=decide (i+1=pa) := by
    change homeA (c.tapeA (SeekSide.a.aColumn .reverse c.headA i))=_
    rw [chartA _ (ap i hi).1 (ap i hi).2]
    apply decide_eq_decide.mpr
    rw [ac]
    constructor
    · intro h
      have rawEq : Int.ofNat i=Int.ofNat (c.headA-A1).toNat := by rw [ca]; omega
      have same : i=(c.headA-A1).toNat := Int.ofNat_inj.mp rawEq
      rw [same]
    · intro h
      have same : i=(c.headA-A1).toNat := by dsimp [pa] at h; omega
      rw [same,ca]
      omega
  obtain ⟨ta,earlierA,hitA⟩ := runTaggedSeek .a .reverse homeA (fun _ : Fin b=>false) c pa (Nat.succ_pos _) entry
    seesA ownsA ownsB (fun i hi=>leaseA _ (ap i hi).1 (ap i hi).2) (fun _ _=>leaseB c.headB le_rfl (by omega))
  have atA : run seekA c pa=⟨1,c.tapeA,c.tapeB,A1,c.headB⟩ := by
    have tr := ta pa le_rfl
    have head := tr.2.1
    rw [Nat.min_eq_right (Nat.sub_le _ _),ac,show pa-1=(c.headA-A1).toNat by dsimp [pa],ca] at head
    have home : (run seekA c pa).headA=A1 := by
      change (run seekA c pa).headA=c.headA-(c.headA-A1) at head
      omega
    let z := run seekA c pa
    have eta : z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
    change z=_
    rw [eta,hitA,tr.2.2.2.1,tr.2.2.2.2.1,home,tr.2.2.1]
    rfl
  have first : ReadOnlyBankRun seekA c pa 1 A1 c.headB ownsA ownsB := by
    refine ⟨fun t ht=>by rw [earlierA t ht]; decide,atA,?_⟩
    intro t ht
    exact ⟨(ta t ht).2.2.2.2.2.1,(ta t ht).2.2.2.2.2.2⟩
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,A1,c.headB⟩
  have echo {d : Nat} (tape : Int → Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have atCross : run cross x 1=⟨1,c.tapeA,c.tapeB,A1,c.headB+1⟩ := by
    change step cross x=_
    unfold step
    dsimp only [cross,x,texOriginalActualRetainedLeaveStationaryEdge]
    rw [ite_eq_left rfl,echo,echo]
    simp only [Motion.delta,Int.add_zero]
  have crossRead : ReadOnlyBankRun cross x 1 1 A1 (c.headB+1) ownsA ownsB := by
    refine ⟨?_,atCross,?_⟩
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
      · exact ⟨leaseA A1 le_rfl aRange,leaseB c.headB le_rfl (by omega)⟩
      · rw [atCross]
        exact ⟨leaseA A1 le_rfl aRange,leaseB (c.headB+1) (by omega) (by omega)⟩
  have firstTwo := readOnlyBankAppend seekA cross c pa 1 (1:Fin 2) (0:Fin 2) (1:Fin 2) A1 c.headB A1
    (c.headB+1) ownsA ownsB first crossRead (by decide)
  let z : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,A1,c.headB+1⟩
  have cb : Int.ofNat (W-(c.headB+1)).toNat=W-(c.headB+1) := Int.toNat_of_nonneg (by omega)
  have bc (i : Nat) : SeekSide.b.bColumn .forward z.headB i=c.headB+1+Int.ofNat i := rfl
  have bp (i : Nat) (hi : i<pb) : c.headB<SeekSide.b.bColumn .forward z.headB i ∧
      SeekSide.b.bColumn .forward z.headB i≤W := by
    rw [bc]
    have cap : Int.ofNat i≤Int.ofNat (W-(c.headB+1)).toNat := Int.ofNat_le.mpr (by dsimp [pb] at hi; omega)
    rw [cb] at cap
    have nn : 0≤Int.ofNat i := Int.natCast_nonneg _
    omega
  have seesB (i : Nat) (hi : i<pb) :
      seekSees .b (fun _ : Fin a=>false) windowLeft (z.tapeA (SeekSide.b.aColumn .forward z.headA i))
        (z.tapeB (SeekSide.b.bColumn .forward z.headB i))=decide (i+1=pb) := by
    change windowLeft (c.tapeB (SeekSide.b.bColumn .forward z.headB i))=_
    rw [chartB _ (bp i hi).1 (bp i hi).2]
    apply decide_eq_decide.mpr
    rw [bc]
    constructor
    · intro h
      have rawEq : Int.ofNat i=Int.ofNat (W-(c.headB+1)).toNat := by rw [cb]; omega
      have same : i=(W-(c.headB+1)).toNat := Int.ofNat_inj.mp rawEq
      rw [same]
    · intro h
      have same : i=(W-(c.headB+1)).toNat := by dsimp [pb] at h; omega
      rw [same,cb]
      omega
  obtain ⟨tb,earlierB,hitB⟩ := runTaggedSeek .b .forward (fun _ : Fin a=>false) windowLeft z pb (Nat.succ_pos _) rfl seesB
    ownsA ownsB (fun _ _=>leaseA A1 le_rfl aRange) (fun i hi=>leaseB _ (by have h:=(bp i hi).1; omega) (bp i hi).2)
  have atB : run seekB z pb=⟨1,c.tapeA,c.tapeB,A1,W⟩ := by
    have tr := tb pb le_rfl
    have head := tr.2.2.1
    rw [Nat.min_eq_right (Nat.sub_le _ _),bc,show pb-1=(W-(c.headB+1)).toNat by dsimp [pb],cb] at head
    have home : (run seekB z pb).headB=W := by
      change (run seekB z pb).headB=c.headB+1+(W-(c.headB+1)) at head
      omega
    let y := run seekB z pb
    have eta : y=⟨y.state,y.tapeA,y.tapeB,y.headA,y.headB⟩ := by cases y; rfl
    change y=_
    rw [eta,hitB,tr.2.2.2.1,tr.2.2.2.2.1,tr.2.1,home]
    rfl
  have readB : ReadOnlyBankRun seekB z pb 1 A1 W ownsA ownsB := by
    refine ⟨fun t ht=>by rw [earlierB t ht]; decide,atB,?_⟩
    intro t ht
    exact ⟨(tb t ht).2.2.2.2.2.1,(tb t ht).2.2.2.2.2.2⟩
  exact readOnlyBankAppend mid seekB (phaseSpliceOldCfg 2 c) (pa+1) pb (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    (1:Fin 2) A1 (c.headB+1) A1 W ownsA ownsB firstTwo readB (Nat.succ_pos _)

end TwoTapes.Physical.Preparation
