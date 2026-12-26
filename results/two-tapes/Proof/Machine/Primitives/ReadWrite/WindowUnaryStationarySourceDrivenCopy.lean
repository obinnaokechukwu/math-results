module
public import WindowUnaryStationarySlotPayloadCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation

def stationaryTaggedSlotOld {p h : Nat} (hp : 0<p) (u : Fin (2*(p*h))) : Fin h :=
  stationarySlotOld hp (stationarySlotOld (by decide : 0<2) u)

def stationaryTaggedSlotData {p h : Nat} (hp : 0<p) (u : Fin (2*(p*h))) : Fin p :=
  stationarySlotPayload hp (stationarySlotOld (by decide : 0<2) u)

def stationaryTaggedSlotLast {p h : Nat} (u : Fin (2*(p*h))) : Fin 2 :=
  stationarySlotPayload (by decide : 0<2) u

def stationaryTaggedSlotPut {p h : Nat} (hp : 0<p)
    (u : Fin (2*(p*h))) (value : Fin p) (edge : Fin 2) : Fin (2*(p*h)) :=
  stationarySlotWord edge (stationarySlotWord value (stationaryTaggedSlotOld hp u))

theorem stationaryTaggedSlotPutFields {p h : Nat} (hp : 0<p)
    (u : Fin (2*(p*h))) (value : Fin p) (edge : Fin 2) :
    stationaryTaggedSlotOld hp (stationaryTaggedSlotPut hp u value edge)=stationaryTaggedSlotOld hp u ∧
    stationaryTaggedSlotData hp (stationaryTaggedSlotPut hp u value edge)=value ∧
    stationaryTaggedSlotLast (stationaryTaggedSlotPut hp u value edge)=edge := by
  have h₁ := stationarySlotOld_word (by decide : 0<2) edge
    (stationarySlotWord value (stationaryTaggedSlotOld hp u))
  have h₂ := stationarySlotPayload_word (by decide : 0<2) edge
    (stationarySlotWord value (stationaryTaggedSlotOld hp u))
  exact ⟨(congrArg (stationarySlotOld hp) h₁).trans (stationarySlotOld_word hp value _),
    (congrArg (stationarySlotPayload hp) h₁).trans (stationarySlotPayload_word hp value _),h₂⟩

/-- The freshly authored B high bit alone stops the copy. The A
endpoint bit is authored along with the A payload; old A tags are
neither read for control nor required as an input certificate. -/
def stationarySourceDrivenCopy {p h b : Nat} (hp : 0<p) (get : Fin b → Fin p) :
    Table 2 (2*(p*h)) (2*b) :=
  fun q x y =>
    if q=0 then
      let edge := stationarySlotPayload (by decide : 0<2) y
      let value := get (stationarySlotOld (by decide : 0<2) y)
      let w := stationaryTaggedSlotPut hp x value edge
      if edge=1 then ⟨1,w,y,.stay,.stay⟩ else ⟨0,w,y,.right,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

structure StationarySourceDrivenCopyFrame {p h b : Nat} (hp : 0<p)
    (get : Fin b → Fin p) (n t : Nat)
    (c x : Configuration 2 (2*(p*h)) (2*b)) : Prop where
  poseA : x.headA=c.headA+Int.ofNat (min t (n-1))
  poseB : x.headB=c.headB+Int.ofNat (min t (n-1))
  holdB : x.tapeB=c.tapeB
  data : ∀ i<t, stationaryTaggedSlotData hp (x.tapeA (c.headA+Int.ofNat i))=
    get (stationarySlotOld (by decide : 0<2) (c.tapeB (c.headB+Int.ofNat i)))
  edge : ∀ i<t, stationaryTaggedSlotLast (x.tapeA (c.headA+Int.ofNat i))=
    (if i+1=n then (1 : Fin 2) else 0)
  oldA : ∀ y, stationaryTaggedSlotOld hp (x.tapeA y)=stationaryTaggedSlotOld hp (c.tapeA y)
  outside : ∀ y, (∀ i<t, y≠c.headA+Int.ofNat i) → x.tapeA y=c.tapeA y

private theorem stationarySourceDrivenStep {p h b : Nat} (hp : 0<p) (get : Fin b → Fin p)
    (c x : Configuration 2 (2*(p*h)) (2*b)) (n t : Nat) (before : t<n)
    (live : x.state=0) (frame : StationarySourceDrivenCopyFrame hp get n t c x)
    (source : ∀ i<n, stationarySlotPayload (by decide : 0<2) (c.tapeB (c.headB+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0)) :
    let y := step (stationarySourceDrivenCopy hp get) x
    y.state=(if t+1=n then 1 else 0) ∧ StationarySourceDrivenCopyFrame hp get n (t+1) c y := by
  intro y
  let ap := c.headA+Int.ofNat t
  let bp := c.headB+Int.ofNat t
  have cap : t≤n-1 := by omega
  have atA : x.headA=ap := by have e := frame.poseA; rw [Nat.min_eq_left cap] at e; exact e
  have atB : x.headB=bp := by have e := frame.poseB; rw [Nat.min_eq_left cap] at e; exact e
  let v := c.tapeB bp
  have sourceWord : x.tapeB bp=v := congrFun frame.holdB bp
  let edge := stationarySlotPayload (by decide : 0<2) v
  let datum := get (stationarySlotOld (by decide : 0<2) v)
  let written := stationaryTaggedSlotPut hp (x.tapeA ap) datum edge
  have edgeWord : edge=(if t+1=n then (1 : Fin 2) else 0) := source t before
  have qRow : stationarySourceDrivenCopy hp get x.state (x.tapeA x.headA) (x.tapeB x.headB)=
      ⟨(if t+1=n then 1 else 0),written,v,
        (if t+1=n then .stay else .right),(if t+1=n then .stay else .right)⟩ := by
    unfold stationarySourceDrivenCopy
    rw [live,atA,atB,sourceWord]
    change (if edge=1 then
      (⟨1,written,v,.stay,.stay⟩ : Instruction 2 (2*(p*h)) (2*b))
        else ⟨0,written,v,.right,.right⟩)=_
    rw [edgeWord]
    by_cases last : t+1=n
    · simp [last]
    · simp [last]
  have shift (base : Int) :
      (base+Int.ofNat t)+(if t+1=n then Motion.stay else .right).delta=
      base+Int.ofNat (min (t+1) (n-1)) := by
    by_cases last : t+1=n
    · have e : n-1=t := by omega
      rw [ite_eq_left last,e,Nat.min_eq_right (Nat.le_succ t)]
      exact Int.add_zero _
    · have e : t+1≤n-1 := by omega
      rw [ite_eq_right last,Nat.min_eq_left e]
      have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_add t 1
      change (base+Int.ofNat t)+1=base+Int.ofNat (t+1)
      rw [cast,Int.add_assoc]
  let paint := overwrite x.tapeA ap written
  have bHold : overwrite x.tapeB bp v=x.tapeB := by
    funext j
    by_cases same : j=bp
    · subst j
      simp [overwrite,sourceWord]
    · simp [overwrite,same]
  have physical : y=⟨(if t+1=n then 1 else 0),paint,x.tapeB,
      c.headA+Int.ofNat (min (t+1) (n-1)),c.headB+Int.ofNat (min (t+1) (n-1))⟩ := by
    unfold y step
    dsimp only
    rw [qRow]
    dsimp only
    rw [atA,atB,bHold]
    have left := congrArg (fun aa => (⟨(if t+1=n then 1 else 0),paint,x.tapeB,aa,
      bp+(if t+1=n then Motion.stay else .right).delta⟩ : Configuration 2 (2*(p*h)) (2*b))) (shift c.headA)
    have right := congrArg (fun bb => (⟨(if t+1=n then 1 else 0),paint,x.tapeB,
      c.headA+Int.ofNat (min (t+1) (n-1)),bb⟩ : Configuration 2 (2*(p*h)) (2*b))) (shift c.headB)
    exact left.trans right
  have newWord : paint ap=written := by simp [paint,overwrite]
  have away (j : Int) (off : j≠ap) : paint j=x.tapeA j := by simp [paint,overwrite,off]
  have inject (i : Nat) (other : i≠t) : c.headA+Int.ofNat i≠ap := by
    intro same
    exact other (Int.ofNat.inj (Int.add_left_cancel same))
  have fields := stationaryTaggedSlotPutFields hp (x.tapeA ap) datum edge
  rw [physical]
  refine ⟨rfl,⟨rfl,rfl,frame.holdB,?_,?_,?_,?_⟩⟩
  · intro i hi
    by_cases last : i=t
    · subst i
      change stationaryTaggedSlotData hp (paint ap)=datum
      rw [newWord]
      exact fields.2.1
    · change stationaryTaggedSlotData hp (paint (c.headA+Int.ofNat i))=_
      rw [away _ (inject i last)]
      exact frame.data i (by omega)
  · intro i hi
    by_cases last : i=t
    · subst i
      change stationaryTaggedSlotLast (paint ap)=_
      rw [newWord]
      exact fields.2.2.trans edgeWord
    · change stationaryTaggedSlotLast (paint (c.headA+Int.ofNat i))=_
      rw [away _ (inject i last)]
      exact frame.edge i (by omega)
  · intro z
    by_cases atCell : z=ap
    · subst z
      change stationaryTaggedSlotOld hp (paint ap)=_
      rw [newWord]
      exact fields.1.trans (frame.oldA ap)
    · change stationaryTaggedSlotOld hp (paint z)=_
      rw [away _ atCell]
      exact frame.oldA z
  · intro z off
    change paint z=c.tapeA z
    rw [away _ (off t (Nat.lt_succ_self t))]
    exact frame.outside z (fun i hi => off i (hi.trans (Nat.lt_succ_self t)))

/-- The source-side certificate is all that is needed. This writes
real data and the A endpoint in one pass, with no assumed A chart.
Its pointwise lease concerns the whole slot of n cells. -/
theorem stationarySourceDrivenCopyRun {p h b : Nat} (hp : 0<p) (get : Fin b → Fin p)
    (c : Configuration 2 (2*(p*h)) (2*b)) (n : Nat) (positive : 0<n) (entry : c.state=0)
    (source : ∀ i<n, stationarySlotPayload (by decide : 0<2) (c.tapeB (c.headB+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0))
    (ownsA ownsB payloadA : Int → Prop)
    (leaseA : ∀ i<n, ownsA (c.headA+Int.ofNat i) ∧ payloadA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n, ownsB (c.headB+Int.ofNat i)) :
    let R := run (stationarySourceDrivenCopy hp get) c
    (∀ t<n, (R t).state=0) ∧ (R n).state=1 ∧
    (∀ t≤n, StationarySourceDrivenCopyFrame hp get n t c (R t) ∧
      ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ z, (R t).tapeA z≠c.tapeA z → payloadA z)) := by
  intro R
  have paid (t : Nat) (cap : t≤n) :
      (R t).state=(if t=n then 1 else 0) ∧ StationarySourceDrivenCopyFrame hp get n t c (R t) := by
    induction t with
    | zero =>
      have mode : c.state=(if (0 : Nat)=n then 1 else 0) := by
        rw [ite_eq_right (Nat.ne_of_lt positive)]
        exact entry
      have a0 : c.headA=c.headA+Int.ofNat (min 0 (n-1)) := by rw [Nat.zero_min]; exact (Int.add_zero _).symm
      have b0 : c.headB=c.headB+Int.ofNat (min 0 (n-1)) := by rw [Nat.zero_min]; exact (Int.add_zero _).symm
      exact ⟨mode,⟨a0,b0,rfl,fun i hi => (Nat.not_lt_zero i hi).elim,
        fun i hi => (Nat.not_lt_zero i hi).elim,fun _ => rfl,fun _ _ => rfl⟩⟩
    | succ t ih =>
      have before : t<n := by omega
      have witness := ih (Nat.le_of_lt before)
      have live : (R t).state=0 := witness.1.trans (ite_eq_right (Nat.ne_of_lt before))
      exact stationarySourceDrivenStep hp get c (R t) n t before live witness.2 source
  refine ⟨?_,?_,?_⟩
  · intro t before
    exact (paid t (Nat.le_of_lt before)).1.trans (ite_eq_right (Nat.ne_of_lt before))
  · exact (paid n (Nat.le_refl _)).1.trans (ite_eq_left rfl)
  · intro t cap
    have row := (paid t cap).2
    have addr : min t (n-1)<n :=
      (Nat.min_le_right t (n-1)).trans_lt (by omega)
    refine ⟨row,?_,?_,?_⟩
    · exact row.poseA.symm ▸ (leaseA _ addr).1
    · exact row.poseB.symm ▸ leaseB _ addr
    · classical
      intro z changed
      by_cases reached : ∃ j<t, z=c.headA+Int.ofNat j
      · obtain ⟨j,jt,atPos⟩ := reached
        exact atPos.symm ▸ (leaseA j (jt.trans_le cap)).2
      · exact (changed (row.outside z (fun j jt eq => reached ⟨j,jt,eq⟩))).elim

end TwoTapes.Physical.Preparation
