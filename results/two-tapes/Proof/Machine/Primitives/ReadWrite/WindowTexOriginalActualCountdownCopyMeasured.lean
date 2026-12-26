module
public import WindowTexOriginalActualCountdownLens
public import WindowTexCounterActualArbitrarySlotDecision
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual source-ordinal copy on one arithmetic stripe.
Each real scanned original F digit is written to independent
scratch G digit. Stop is the actual authenticated high bit. -/
def texOriginalActualCountdownCopyTable {a b raw scratch : Nat}
    (F : TexSlotCounterLens b raw) (G : TexSlotCounterLens b scratch) : Table 2 a b :=
  fun q x y=>if q=0 then
    ⟨if F.hi y then 1 else 0,x,G.put y (F.digit y),.stay,if F.hi y then .stay else .right⟩
  else ⟨q,x,y,.stay,.stay⟩

private def texOriginalCountdownCopyPaint {b : Nat} (put : Fin b→Fin b) (tape : Int→Fin b) (base : Int) :
    Nat→Int→Fin b
  | 0=>tape
  | t+1=>overwrite (texOriginalCountdownCopyPaint put tape base t) (base+Int.ofNat t) (put (tape (base+Int.ofNat t)))

private theorem texOriginalCountdownCopyPaintOutside {b : Nat} (put : Fin b→Fin b) (tape : Int→Fin b) (base z : Int)
    (t : Nat) (away : ∀ i<t,z≠base+Int.ofNat i) : texOriginalCountdownCopyPaint put tape base t z=tape z := by
  induction t with
  | zero=>rfl
  | succ t ih =>
    rw [texOriginalCountdownCopyPaint,overwrite,ite_eq_right (away t (Nat.lt_succ_self t))]
    exact ih (fun i hi=>away i (by omega))

private theorem texOriginalCountdownCopyPaintInside {b : Nat} (put : Fin b→Fin b) (tape : Int→Fin b) (base : Int)
    (t i : Nat) (hi : i<t) : texOriginalCountdownCopyPaint put tape base t (base+Int.ofNat i)=put (tape (base+Int.ofNat i)) := by
  induction t with
  | zero=>omega
  | succ t ih =>
    by_cases same:i=t
    · subst i; simp [texOriginalCountdownCopyPaint,overwrite]
    · have different : base+Int.ofNat i≠base+Int.ofNat t := by
        intro h
        have cast : Int.ofNat i=Int.ofNat t := by omega
        exact same (Int.ofNat_inj.mp cast)
      rw [texOriginalCountdownCopyPaint,overwrite,ite_eq_right different]
      exact ih (by omega)

/-- Actual duplicate of the genuine original slot ordinal,
u physically paid rows with every original digit held. -/
theorem texOriginalActualCountdownCopyMeasured {a b raw scratch : Nat}
    (F : TexSlotCounterLens b raw) (G : TexSlotCounterLens b scratch)
    (sameLo : ∀ w,G.lo w=F.lo w) (sameHi : ∀ w,G.hi w=F.hi w)
    (keepF : ∀ w v,F.digit (G.put w v)=F.digit w)
    (c : Configuration 2 a b) (entry : c.state=0) (u j : Nat) (up : 0<u)
    (index : texSlotCounterValue u (fun i=>F.digit (c.tapeB (c.headB+Int.ofNat i)))=j)
    (chart : ∀ i<u,let w:=c.tapeB (c.headB+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i<u,ownsB (c.headB+Int.ofNat i)∧writesB (c.headB+Int.ofNat i)) :
    let T:=texOriginalActualCountdownCopyTable F G
    let R:=run T c
    let y:=R u
    (∀ t<u,(R t).state=0) ∧ y.state=1 ∧ y.headA=c.headA ∧ y.headB=c.headB+Int.ofNat (u-1) ∧ y.tapeA=c.tapeA ∧
    (∀ i<u,G.digit (y.tapeB (c.headB+Int.ofNat i))=F.digit (c.tapeB (c.headB+Int.ofNat i))) ∧
    texSlotCounterValue u (fun i=>G.digit (y.tapeB (c.headB+Int.ofNat i)))=j ∧
    (∀ t≤u,∀ z,F.digit ((R t).tapeB z)=F.digit (c.tapeB z)) ∧
    (∀ t≤u,∀ z,G.oldWord ((R t).tapeB z)=G.oldWord (c.tapeB z)) ∧
    (∀ i<u,let w:=y.tapeB (c.headB+Int.ofNat i); G.lo w=decide (i=0)∧G.hi w=decide (i+1=u)) ∧
    (∀ t≤u,∀ z,(∀ i<u,z≠c.headB+Int.ofNat i)→(R t).tapeB z=c.tapeB z) ∧
    (∀ t≤u,ownsA (R t).headA∧ownsB (R t).headB) := by
  intro T R y
  let put:=fun w=>G.put w (F.digit w)
  let paint:=texOriginalCountdownCopyPaint put c.tapeB c.headB
  have echo:overwrite c.tapeA c.headA (c.tapeA c.headA)=c.tapeA:=by funext i; by_cases eq:i=c.headA <;> simp [overwrite,eq]
  have actual(t : Nat)(ht:t≤u):R t=⟨if t=u then 1 else 0,c.tapeA,paint t,c.headA,c.headB+Int.ofNat (min t (u-1))⟩:=by
    induction t with
    | zero=>
      rw [ite_eq_right (Nat.ne_of_lt up),Nat.zero_min]
      change R 0=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+0⟩
      rw [Int.add_zero]
      change c=_
      cases c with
      | mk st ta tb ha hb =>
        change st=0 at entry
        subst st
        rfl
    | succ t ih =>
      have lt:t<u:=by omega
      have prev:=ih lt.le
      rw [ite_eq_right (Nat.ne_of_lt lt),Nat.min_eq_left (by omega : t≤u-1)] at prev
      have fresh:paint t (c.headB+Int.ofNat t)=c.tapeB (c.headB+Int.ofNat t):=
        texOriginalCountdownCopyPaintOutside put c.tapeB c.headB _ t (fun i hi eq=>by
          have cast : Int.ofNat t=Int.ofNat i := Int.add_left_cancel eq
          exact (Nat.ne_of_lt hi) (Int.ofNat_inj.mp cast).symm)
      change step T (R t)=_
      rw [prev]
      unfold step
      dsimp only [T,texOriginalActualCountdownCopyTable]
      rw [ite_eq_left rfl,fresh,(chart t lt).2,echo]
      have painted : overwrite (paint t) (c.headB+Int.ofNat t)
          (G.put (c.tapeB (c.headB+Int.ofNat t)) (F.digit (c.tapeB (c.headB+Int.ofNat t))))=paint (t+1) := rfl
      rw [painted]
      by_cases endT:t+1=u
      · have eq:min (t+1) (u-1)=t:=by omega
        rw [eq]
        simp only [endT,decide_true,ite_true,Motion.delta,Int.add_zero]
      · have eq:min (t+1) (u-1)=t+1:=by omega
        rw [eq]
        have cast : Int.ofNat (t+1)=Int.ofNat t+1 := (Int.ofNat_add_ofNat t 1).symm
        simp only [endT,decide_false,ite_false,Motion.delta,Int.add_zero,cast,Int.add_assoc]
        rfl
  have final:=actual u le_rfl
  rw [ite_eq_left rfl,Nat.min_eq_right (Nat.sub_le _ _)] at final
  change y=_ at final
  have endMode : y.state=1 := congrArg (fun v : Configuration 2 a b=>v.state) final
  have endA : y.headA=c.headA := by rw [final]
  have endB : y.headB=c.headB+Int.ofNat (u-1) := congrArg (fun v : Configuration 2 a b=>v.headB) final
  have endTape : y.tapeA=c.tapeA := by rw [final]
  have data(i : Nat)(hi:i<u):G.digit (y.tapeB (c.headB+Int.ofNat i))=F.digit (c.tapeB (c.headB+Int.ofNat i)):=by
    rw [final]
    change G.digit (paint u (c.headB+Int.ofNat i))=_
    rw [show paint u (c.headB+Int.ofNat i)=put (c.tapeB (c.headB+Int.ofNat i)) from texOriginalCountdownCopyPaintInside put c.tapeB c.headB u i hi]
    exact G.digitPut _ _
  have observer (O : Fin b→Fin scratch) (hold : ∀ w,O (put w)=O w) (t : Nat)(ht:t≤u)(z : Int):
      O ((R t).tapeB z)=O (c.tapeB z):=by
    rw [actual t ht]
    change O (paint t z)=O (c.tapeB z)
    by_cases inside:∃ i<t,z=c.headB+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩:=inside
      rw [show paint t (c.headB+Int.ofNat i)=put (c.tapeB (c.headB+Int.ofNat i)) from texOriginalCountdownCopyPaintInside put c.tapeB c.headB t i hi,hold]
    · rw [show paint t z=c.tapeB z from texOriginalCountdownCopyPaintOutside put c.tapeB c.headB z t (fun i hi eq=>inside ⟨i,hi,eq⟩)]
  refine ⟨?_,endMode,endA,endB,endTape,data,(texSlotCounterValueCongr u _ _ data).trans index,?_,?_,?_,?_,?_⟩
  · intro t ht; rw [actual t ht.le,ite_eq_right (Nat.ne_of_lt ht)]
  · intro t ht z; rw [actual t ht]
    change F.digit (paint t z)=F.digit (c.tapeB z)
    by_cases inside:∃ i<t,z=c.headB+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩:=inside
      rw [show paint t (c.headB+Int.ofNat i)=put (c.tapeB (c.headB+Int.ofNat i)) from texOriginalCountdownCopyPaintInside put c.tapeB c.headB t i hi]
      exact keepF _ _
    · rw [show paint t z=c.tapeB z from texOriginalCountdownCopyPaintOutside put c.tapeB c.headB z t (fun i hi eq=>inside ⟨i,hi,eq⟩)]
  · exact observer G.oldWord (fun w=>G.oldPut w (F.digit w))
  · intro i hi
    rw [final]
    change G.lo (paint u (c.headB+Int.ofNat i))=decide (i=0) ∧ G.hi (paint u (c.headB+Int.ofNat i))=decide (i+1=u)
    rw [show paint u (c.headB+Int.ofNat i)=put (c.tapeB (c.headB+Int.ofNat i)) from texOriginalCountdownCopyPaintInside put c.tapeB c.headB u i hi]
    exact ⟨(G.loPut _ _).trans ((sameLo _).trans (chart i hi).1),(G.hiPut _ _).trans ((sameHi _).trans (chart i hi).2)⟩
  · intro t ht z away; rw [actual t ht]; exact texOriginalCountdownCopyPaintOutside put c.tapeB c.headB z t (fun i hi=>away i (hi.trans_le ht))
  · intro t ht; rw [actual t ht]
    exact ⟨park,(lease _ ((Nat.min_le_right _ _).trans_lt (Nat.sub_lt up (by decide)))).1⟩

end TwoTapes.Physical.Preparation
