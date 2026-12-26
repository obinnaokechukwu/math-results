module
public import WindowTexReturnedSlotActuallyClearsScratch
public import WindowTexOriginalWritebackActualBothHomes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Whole-slot reset after the real late return, not merely a clear
of the 4m+1 data interval. The A guide is observed until the physical
high and then original measured rewind finds the true low; B stays at
the child's returned header. -/
theorem texOriginalLateDirectActuallyClearsWholeSlotAndRewinds {a b raw : Nat}
    (low high : Fin a → Bool) (put : Fin a → Fin a) (old : Fin a → Fin raw)
    (keep : ∀ x,old (put x)=old x) (holdLow : ∀ x,low (put x)=low x)
    (c : Configuration 2 a b) (entry : c.state=0)
    (width : Nat) (pos : 0<width)
    (hiChart : ∀ i<width,high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=width))
    (loChart : ∀ i<width,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB grant : Int → Prop)
    (lease : ∀ i<width,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (park : ownsB c.headB) :
    let wipe := texReturnedSlotClearTable (b:=b) high put
    let rewind := texOriginalWritebackParkedALeftTable (b:=b) low
    let T := phaseSpliceTable wipe rewind (1 : Fin 2) (0 : Fin 2)
    let R := run T (phaseSpliceOldCfg 2 c)
    let y := R (width+width)
    (∀ t<width+width,(R t).state≠phaseSpliceNewMode 2 (1 : Fin 2)) ∧
    y.state=phaseSpliceNewMode 2 (1 : Fin 2) ∧
    y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ i<width,y.tapeA (c.headA+Int.ofNat i)=put (c.tapeA (c.headA+Int.ofNat i))) ∧
    (∀ z,old (y.tapeA z)=old (c.tapeA z)) ∧
    ∀ t≤width+width,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro wipe rewind T R y
  have raw (t : Nat) (cap : t≤width) :=
    texReturnedSlotActuallyClearsScratch high put old keep c width pos entry hiChart ownsA ownsB grant park lease t cap
  let x := run wipe c width
  obtain ⟨mode,atA,atB,tapeB,_,_,rawProtected,written,_,_⟩ := raw width (Nat.le_refl _)
  have hit : x.state=1 := mode.trans (ite_eq_left rfl)
  have prior (t : Nat) (cap : t<width) : (run wipe c t).state≠1 := by
    have zero := (raw t (Nat.le_of_lt cap)).1.trans (ite_eq_right (Nat.ne_of_lt cap))
    rw [zero]
    decide
  let v := phaseSpliceView (0 : Fin 2) x
  let bound := c.headA+Int.ofNat (width-1)
  have highPose : v.headA=bound :=
    atA.trans (congrArg (fun i : Nat=>c.headA+Int.ofNat i) (Nat.min_eq_right (Nat.sub_le _ _)))
  have below : c.headA≤v.headA := by
    rw [highPose]
    have h : 0≤Int.ofNat (width-1) := Int.natCast_nonneg _
    omega
  have locate (z : Int) (h : c.headA≤z) (k : z≤bound) : ∃ i<width,z=c.headA+Int.ofNat i := by
    let i := (z-c.headA).toNat
    have v : Int.ofNat i=z-c.headA := Int.toNat_of_nonneg (by omega)
    have le : Int.ofNat i≤Int.ofNat (width-1) := by rw [v]; change z≤c.headA+Int.ofNat (width-1) at k; omega
    exact ⟨i,(Int.ofNat_le.mp le).trans_lt (Nat.sub_lt pos (by decide)),by rw [v]; omega⟩
  have chart (z : Int) (h : c.headA≤z) (k : z≤bound) :
      low (v.tapeA z)=decide (z=c.headA) := by
    obtain ⟨i,cap,rfl⟩ := locate z h k
    change low (x.tapeA (c.headA+Int.ofNat i))=_
    have eq : (c.headA+Int.ofNat i=c.headA)=(i=0) := propext (by
      constructor
      · intro equality
        have exactEq : c.headA+Int.ofNat i=c.headA+Int.ofNat 0 := equality.trans (Int.add_zero _).symm
        exact Int.ofNat_inj.mp (Int.add_left_cancel exactEq)
      · intro zero
        subst i
        exact Int.add_zero _)
    rw [written i cap,holdLow,loChart i cap]
    exact decide_eq_decide.mpr (Iff.of_eq eq).symm
  have own (z : Int) (h : c.headA≤z) (k : z≤bound) : ownsA z := by
    obtain ⟨i,cap,rfl⟩ := locate z h k
    exact (lease i cap).1
  have measured : ReadOnlyBankRun rewind v width 1 c.headA v.headB ownsA ownsB := by
    have m := texOriginalWritebackActualParkedAHome low v rfl c.headA bound below (le_of_eq highPose)
      chart ownsA ownsB (atB.symm ▸ park) own
    have t : (v.headA-c.headA).toNat+1=width := by
      have z : v.headA-c.headA=Int.ofNat (width-1) := by
        change v.headA=c.headA+Int.ofNat (width-1) at highPose
        rw [highPose]
        omega
      rw [z,show (Int.ofNat (width-1)).toNat=width-1 from Int.toNat_natCast _]
      omega
    rw [t] at m
    exact m
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst wipe rewind (1 : Fin 2) (0 : Fin 2) c width hit prior
  have after (i : Nat) (h : 0<i) : R (width+i)=phaseSpliceNewCfg 2 (run rewind v i) := by
    have p := post (i-1)
    rw [show i-1+1=i by omega] at p
    exact p
  have final : y=⟨phaseSpliceNewMode 2 (1 : Fin 2),x.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    change R (width+width)=_
    rw [after width pos,measured.2.1]
    change (⟨phaseSpliceNewMode 2 (1 : Fin 2),x.tapeA,x.tapeB,c.headA,x.headB⟩ :
      Configuration 4 a b)=_
    rw [tapeB,atB]
  refine ⟨?_,congrArg Configuration.state final,congrArg Configuration.headA final,
    congrArg Configuration.headB final,congrArg Configuration.tapeB final,?_,?_,?_⟩
  · intro t cap eq
    by_cases before : t≤width
    · have preRun : R t=phaseSpliceOldCfg 2 (run wipe c t) := pre t before
      rw [preRun] at eq
      have v := congrArg Fin.val eq
      change (run wipe c t).state.val=2+1 at v
      have bound := (run wipe c t).state.isLt
      omega
    · let i := t-width
      have time : width+i=t := by dsimp [i]; omega
      have h := after i (by dsimp [i]; omega)
      rw [time] at h
      rw [h] at eq
      apply measured.1 i (by dsimp [i]; omega)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · intro i h
    rw [final]
    exact written i h
  · intro z
    rw [final]
    exact rawProtected z
  · intro t cap
    by_cases before : t≤width
    · have preRun : R t=phaseSpliceOldCfg 2 (run wipe c t) := pre t before
      rw [preRun]
      have h := raw t before
      exact ⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩
    · let i := t-width
      have time : width+i=t := by dsimp [i]; omega
      have h := after i (by dsimp [i]; omega)
      rw [time] at h
      rw [h]
      exact measured.2.2 i (by omega)

end TwoTapes.Physical.Preparation
