module
public import WindowTexCyclicMeasuredParkedBSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Reset only the current slot's scratch component, with B parked at
the child's actual header. The real end guide is read before writing;
the protected raw component contains both slot navigation marks. -/
def texReturnedSlotClearTable {a b : Nat}
    (hi : Fin a → Bool) (put : Fin a → Fin a) : Table 2 a b :=
  fun q x y => if q=0 then
    ⟨if hi x then 1 else 0,put x,y,if hi x then .stay else .right,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texReturnedSlotActuallyClearsScratch {a b : Nat} {Raw : Type}
    (high : Fin a → Bool) (put : Fin a → Fin a) (old : Fin a → Raw)
    (keep : ∀ x,old (put x)=old x)
    (c : Configuration 2 a b) (width : Nat) (pos : 0<width) (entry : c.state=0)
    (chart : ∀ i<width,high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=width))
    (ownsA ownsB writeA : Int → Prop) (parkB : ownsB c.headB)
    (lease : ∀ i<width,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i)) :
    let R := run (texReturnedSlotClearTable high put) c
    ∀ t≤width,
      (R t).state=(if t=width then 1 else 0) ∧
      (R t).headA=c.headA+Int.ofNat (min t (width-1)) ∧ (R t).headB=c.headB ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ z,old ((R t).tapeA z)=old (c.tapeA z)) ∧
      (∀ i<t,(R t).tapeA (c.headA+Int.ofNat i)=put (c.tapeA (c.headA+Int.ofNat i))) ∧
      (∀ z,(∀ i<t,z≠c.headA+Int.ofNat i) → (R t).tapeA z=c.tapeA z) ∧
      (∀ z,(R t).tapeA z≠c.tapeA z → writeA z) := by
  intro R t ht
  let addr := fun i : Nat => c.headA+Int.ofNat i
  have inject (i j : Nat) (eq : addr i=addr j) : i=j := by dsimp [addr] at eq; omega
  induction t with
  | zero =>
    have address0 : addr 0=c.headA := Int.add_zero _
    refine ⟨?_,?_,rfl,rfl,?_,parkB,fun _=>rfl,?_,fun _ _=>rfl,?_⟩
    · change c.state=_
      rw [entry,ite_eq_right (Nat.ne_of_lt pos)]
    · change c.headA=addr (min 0 (width-1))
      rw [Nat.zero_min,address0]
    · change ownsA c.headA
      rw [←address0]
      exact (lease 0 pos).1
    · intro i no
      exact (Nat.not_lt_zero i no).elim
    · intro z no
      exact (no rfl).elim
  | succ t ih =>
    have live : t<width := by omega
    let x := R t
    obtain ⟨mode,A,B,tapeB,_,_,raw,wrote,outside,_⟩ := ih (Nat.le_of_lt live)
    rw [ite_eq_right (Nat.ne_of_lt live)] at mode
    have now : min t (width-1)=t := by omega
    rw [now] at A
    have scan : x.tapeA x.headA=c.tapeA (addr t) := by
      change x.headA=addr t at A
      rw [A]
      exact outside (addr t) (fun i hi eq => (Nat.ne_of_gt hi) (inject t i eq))
    have row : texReturnedSlotClearTable high put x.state (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨if t+1=width then 1 else 0,put (c.tapeA (addr t)),x.tapeB x.headB,
          if t+1=width then .stay else .right,.stay⟩ := by
      change x.state=0 at mode
      rw [mode,scan]
      have mark := chart t live
      change high (c.tapeA (addr t))=decide (t+1=width) at mark
      by_cases last : t+1=width <;> simp [texReturnedSlotClearTable,mark,last]
    have echo : overwrite x.tapeB x.headB (x.tapeB x.headB)=x.tapeB := by
      funext z
      by_cases atHead : z=x.headB <;> simp [overwrite,atHead]
    have aNext : x.headA+(if t+1=width then Motion.stay else .right).delta=
        addr (min (t+1) (width-1)) := by
      change x.headA=addr t at A
      rw [A]
      by_cases last : t+1=width
      · rw [ite_eq_left last,show min (t+1) (width-1)=t by omega]
        exact Int.add_zero _
      · rw [ite_eq_right last,Nat.min_eq_left (by omega : t+1≤width-1)]
        change c.headA+Int.ofNat t+1=c.headA+Int.ofNat (t+1)
        rw [Int.add_assoc]
        exact congrArg (fun z : Int=>c.headA+z) (Int.ofNat_add_ofNat t 1)
    have next : R (t+1)=
        ⟨if t+1=width then 1 else 0,overwrite x.tapeA (addr t) (put (c.tapeA (addr t))),
          c.tapeB,addr (min (t+1) (width-1)),c.headB⟩ := by
      change step (texReturnedSlotClearTable high put) x=_
      unfold step
      dsimp only
      rw [row,echo,aNext]
      change x.headA=addr t at A
      change x.headB=c.headB at B
      change x.tapeB=c.tapeB at tapeB
      rw [A,B,tapeB]
      simp only [Motion.delta,Int.add_zero]
    rw [next]
    have bound : min (t+1) (width-1)<width := by omega
    refine ⟨rfl,rfl,rfl,rfl,(lease _ bound).1,parkB,?_,?_,?_,?_⟩
    · intro z
      by_cases here : z=addr t
      · subst z
        simpa [overwrite] using keep (c.tapeA (addr t))
      · simpa [overwrite,here] using raw z
    · intro i hi
      by_cases same : i=t
      · subst i
        simp [addr,overwrite]
      · have different : addr i≠addr t := fun eq=>same (inject i t eq)
        change overwrite x.tapeA (addr t) (put (c.tapeA (addr t))) (addr i)=put (c.tapeA (addr i))
        rw [overwrite,ite_eq_right different]
        exact wrote i (by omega)
    · intro z away
      change overwrite x.tapeA (addr t) (put (c.tapeA (addr t))) z=c.tapeA z
      rw [overwrite,ite_eq_right (away t (by omega))]
      exact outside z (fun i hi=>away i (by omega))
    · intro z changed
      by_cases here : z=addr t
      · exact here.symm ▸ (lease t live).2
      · have previous : x.tapeA z≠c.tapeA z := by
          simpa [overwrite,here] using changed
        by_contra notWritable
        have same : ∀ i<t,z≠addr i := by
          intro i hi eq
          exact notWritable (eq.symm ▸ (lease i (by omega)).2)
        exact previous (outside z same)

end TwoTapes.Physical.Preparation
