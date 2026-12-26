module
public import WindowTexOriginalWritebackHomeChart
public import WindowUnaryStationaryNestedDeposit

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalWritebackParkedBLeftTable {a b : Nat} (home : Fin b → Bool) : Table 2 a b :=
  fun q x y => if q=0 then ⟨if home y then 1 else 0,x,y,.stay,if home y then .stay else .left⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Actual measured parked rewind from the held unique corridor. No
head is assigned its home in advance. -/
theorem texOriginalWritebackActualParkedBHome {a b : Nat}
    (guide : Fin b → Bool) (c : Configuration 2 a b) (start : c.state=0)
    (home bound : Int) (left : home≤c.headB) (right : c.headB≤bound)
    (old : ∀ z,home≤z → z≤bound → guide (c.tapeB z)=decide (z=home))
    (ownsA ownsB : Int → Prop) (parked : ownsA c.headA)
    (lease : ∀ z,home≤z → z≤bound → ownsB z) :
    ReadOnlyBankRun (texOriginalWritebackParkedBLeftTable guide) c
      ((c.headB-home).toNat+1) 1 c.headA home ownsA ownsB := by
  let T := texOriginalWritebackParkedBLeftTable (a:=a) guide
  let n := (c.headB-home).toNat+1
  obtain ⟨pos,homeAt,chart,read⟩ := texOriginalWritebackHomeChart c.tapeB guide home c.headB bound left right old ownsB lease
  obtain ⟨early,hit,pose,frames⟩ := texMeasuredParkedBSeek T (0 : Fin 2) (1 : Fin 2) guide .left
    (fun x y=>by simp [T,texOriginalWritebackParkedBLeftTable]) c n pos start chart
      ownsA ownsB parked read
  refine ⟨?_,?_,?_⟩
  · intro t h
    rw [early t h]
    decide
  · have back : (run T c n).headB=home := pose.trans homeAt
    obtain ⟨atA,ta,tb,_,_⟩ := frames n (Nat.le_refl _)
    have exactCfg (w : Configuration 2 a b) : w=⟨w.state,w.tapeA,w.tapeB,w.headA,w.headB⟩ := by cases w; rfl
    calc
      run T c n=⟨(run T c n).state,(run T c n).tapeA,(run T c n).tapeB,
        (run T c n).headA,(run T c n).headB⟩ := exactCfg _
      _=⟨1,c.tapeA,c.tapeB,c.headA,home⟩ := by rw [hit,atA,ta,tb,back]
  · intro t cap
    exact (frames t cap).2.2.2

def texOriginalWritebackParkedALeftTable {a b : Nat} (home : Fin a → Bool) : Table 2 a b :=
  nestedExchangeTable (texOriginalWritebackParkedBLeftTable (a:=b) home)

theorem texOriginalWritebackActualParkedAHome {a b : Nat}
    (guide : Fin a → Bool) (c : Configuration 2 a b) (start : c.state=0)
    (home bound : Int) (left : home≤c.headA) (right : c.headA≤bound)
    (old : ∀ z,home≤z → z≤bound → guide (c.tapeA z)=decide (z=home))
    (ownsA ownsB : Int → Prop) (parked : ownsB c.headB)
    (lease : ∀ z,home≤z → z≤bound → ownsA z) :
    ReadOnlyBankRun (texOriginalWritebackParkedALeftTable guide) c
      ((c.headA-home).toNat+1) 1 home c.headB ownsA ownsB := by
  let swap := fun w : Configuration 2 a b =>
    (⟨w.state,w.tapeB,w.tapeA,w.headB,w.headA⟩ : Configuration 2 b a)
  let back := fun w : Configuration 2 b a =>
    (⟨w.state,w.tapeB,w.tapeA,w.headB,w.headA⟩ : Configuration 2 a b)
  let raw := texOriginalWritebackParkedBLeftTable (a:=b) guide
  let T := texOriginalWritebackParkedALeftTable (b:=b) guide
  have exchange (t : Nat) : run T c t=back (run raw (swap c) t) := by
    induction t with
    | zero => cases c; rfl
    | succ t ih =>
      change step T (run T c t)=back (step raw (run raw (swap c) t))
      rw [ih]
      rfl
  have measured := texOriginalWritebackActualParkedBHome guide (swap c) start home bound left right
    old ownsB ownsA parked lease
  refine ⟨?_,?_,?_⟩
  · intro t cap
    rw [exchange]
    exact measured.1 t cap
  · rw [exchange,measured.2.1]
  · intro t cap
    rw [exchange]
    have h := measured.2.2 t cap
    exact ⟨h.2,h.1⟩

/-- Physical homes after final writeback on one finite table, preserving
the newly written records. The authentic A origin and Bp marker are
both unchanged whenever the writeback modifies only the record fields. -/
theorem texOriginalWritebackActualBothHomes {a b : Nat}
    (lowA : Fin a → Bool) (lowB : Fin b → Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (A1 Bp maxA maxB : Int)
    (aRange : A1≤c.headA ∧ c.headA≤maxA) (bRange : Bp≤c.headB ∧ c.headB≤maxB)
    (aGuide : ∀ z,A1≤z → z≤maxA → lowA (c.tapeA z)=decide (z=A1))
    (bGuide : ∀ z,Bp≤z → z≤maxB → lowB (c.tapeB z)=decide (z=Bp))
    (ownsA ownsB : Int → Prop)
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z) :
    let T := phaseSpliceTable (texOriginalWritebackParkedALeftTable lowA)
      (texOriginalWritebackParkedBLeftTable lowB) (1 : Fin 2) (0 : Fin 2)
    let aTime := (c.headA-A1).toNat+1
    let bTime := (c.headB-Bp).toNat+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) (aTime+bTime) (phaseSpliceNewMode 2 (1 : Fin 2))
      A1 Bp ownsA ownsB := by
  intro _ aTime bTime
  have first := texOriginalWritebackActualParkedAHome lowA c entry A1 maxA aRange.1 aRange.2
    aGuide ownsA ownsB (bLease _ bRange.1 bRange.2) aLease
  let next : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,A1,c.headB⟩
  have second := texOriginalWritebackActualParkedBHome lowB next rfl Bp maxB bRange.1 bRange.2
    bGuide ownsA ownsB (aLease _ (Int.le_refl _) (aRange.1.trans aRange.2)) bLease
  exact readOnlyBankAppend (texOriginalWritebackParkedALeftTable lowA)
    (texOriginalWritebackParkedBLeftTable lowB) c aTime bTime 1 0 1 A1 c.headB A1 Bp
    ownsA ownsB first second (Nat.succ_pos _)

end TwoTapes.Physical.Preparation
