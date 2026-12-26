module
public import WindowTexActualDetectorDonorHeaderFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The installed finite controller has no exponent parameter. It
copies only real corrected-donor letters, terminates on their actual
high bit and never writes physical B. The A setter belongs to a fixed
reserved field selected when the program is constructed. -/
def texOriginalCorrectedDonorCopyTable {a b : Nat}
    (live low high : Fin b → Bool) (put : Fin a → Bool → Bool → Fin a) : Table 2 a b :=
  fun q x y =>
    if q=0 ∧ live y=true then
      ⟨if high y then 1 else 0,put x (low y) (high y),y,
        if high y then .stay else .right,if high y then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalCorrectedDonorCopyMeasured {a b : Nat}
    (live low high : Fin b → Bool) (put : Fin a → Bool → Bool → Fin a)
    (c : Configuration 2 a b) (start : c.state=0) (n : Nat) (pos : 0<n)
    (chart : ∀ i<n,let y := c.tapeB (c.headB+Int.ofNat i)
      live y=true ∧ low y=decide (i=0) ∧ high y=decide (i+1=n))
    (ownsA ownsB grantA : Int → Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ grantA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let T := texOriginalCorrectedDonorCopyTable live low high put
    let R := run T c
    let A := fun i : Nat=>c.headA+Int.ofNat i
    let B := fun i : Nat=>c.headB+Int.ofNat i
    let stage := fun i : Nat=>put (c.tapeA (A i)) (low (c.tapeB (B i))) (high (c.tapeB (B i)))
    ∀ t≤n,(R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=A (min t (n-1)) ∧ (R t).headB=B (min t (n-1)) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeA (A i)=stage i) ∧
      (∀ z,(∀ i<t,z≠A i) → (R t).tapeA z=c.tapeA z) := by
  intro T R A B stage t cap
  have inject (i j : Nat) (eq : A i=A j) : i=j := by
    change c.headA+Int.ofNat i=c.headA+Int.ofNat j at eq
    exact Int.ofNat_inj.mp (Int.add_left_cancel eq)
  have echo {b₀ : Nat} (f : Int → Fin b₀) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases same : i=z <;> simp [overwrite,same]
  induction t with
  | zero =>
    have a0 : A 0=c.headA := Int.add_zero _
    have b0 : B 0=c.headB := Int.add_zero _
    refine ⟨?_,?_,?_,rfl,?_,?_,?_,fun _ _=>rfl⟩
    · change c.state=_
      rw [start,ite_eq_right (Nat.ne_of_lt pos)]
    · rw [Nat.zero_min,a0]
      rfl
    · rw [Nat.zero_min,b0]
      rfl
    · change ownsA c.headA
      rw [←a0]; exact (leaseA 0 pos).1
    · change ownsB c.headB
      rw [←b0]; exact leaseB 0 pos
    · intro i impossible
      exact (Nat.not_lt_zero _ impossible).elim
  | succ t ih =>
    have ht : t<n := by omega
    obtain ⟨state0,ha,hb,bHeld,_,_,wrote,outside⟩ := ih (Nat.le_of_lt ht)
    rw [ite_eq_right (Nat.ne_of_lt ht)] at state0
    have idx : min t (n-1)=t := by omega
    rw [idx] at ha hb
    have unwritten : (R t).tapeA (A t)=c.tapeA (A t) :=
      outside _ (fun i lt eq=>(Nat.ne_of_gt lt) (inject t i eq))
    have row :
        T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=
        ⟨if t+1=n then 1 else 0,stage t,c.tapeB (B t),
          if t+1=n then .stay else .right,if t+1=n then .stay else .right⟩ := by
      rw [state0,ha,hb,unwritten,bHeld]
      have hit : live (c.tapeB (B t))=true := (chart t ht).1
      have highHit : high (c.tapeB (B t))=decide (t+1=n) := (chart t ht).2.2
      unfold T texOriginalCorrectedDonorCopyTable
      rw [ite_eq_left (show (0 : Fin 2)=0 ∧ live (c.tapeB (B t))=true from ⟨rfl,hit⟩)]
      change (⟨if high (c.tapeB (B t)) then 1 else 0,stage t,c.tapeB (B t),
        if high (c.tapeB (B t)) then .stay else .right,
        if high (c.tapeB (B t)) then .stay else .right⟩ : Instruction 2 a b) = _
      rw [highHit]
      by_cases stop : t+1=n <;> simp [stop]
    have next : R (t+1)=
        ⟨if t+1=n then 1 else 0,overwrite (R t).tapeA (A t) (stage t),c.tapeB,
          A (min (t+1) (n-1)),B (min (t+1) (n-1))⟩ := by
      change step T (R t)=_
      unfold step
      dsimp only
      rw [row,ha,hb,bHeld,echo]
      by_cases stop : t+1=n
      · have eq : min (t+1) (n-1)=t := by omega
        rw [ite_eq_left stop,ite_eq_left stop,eq]
        change (⟨1,overwrite (R t).tapeA (A t) (stage t),c.tapeB,A t+0,B t+0⟩ :
          Configuration 2 a b)=_
        rw [Int.add_zero,Int.add_zero]
      · have eq : min (t+1) (n-1)=t+1 := by omega
        have aN : A t+1=A (t+1) := by
          change c.headA+Int.ofNat t+1=c.headA+Int.ofNat (t+1)
          have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_add t 1
          rw [cast,Int.add_assoc]
        have bN : B t+1=B (t+1) := by
          change c.headB+Int.ofNat t+1=c.headB+Int.ofNat (t+1)
          have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_add t 1
          rw [cast,Int.add_assoc]
        rw [ite_eq_right stop,ite_eq_right stop,eq]
        change (⟨0,overwrite (R t).tapeA (A t) (stage t),c.tapeB,A t+1,B t+1⟩ :
          Configuration 2 a b)=_
        rw [aN,bN]
    rw [next]
    have within : min (t+1) (n-1)<n := by omega
    refine ⟨rfl,rfl,rfl,rfl,(leaseA _ within).1,leaseB _ within,?_,?_⟩
    · intro i hi
      change overwrite (R t).tapeA (A t) (stage t) (A i)=stage i
      by_cases eq : i=t
      · subst i
        simp [overwrite]
      · rw [overwrite,ite_eq_right (fun eqA=>eq (inject i t eqA))]
        exact wrote _ (by omega)
    · intro z off
      change overwrite (R t).tapeA (A t) (stage t) z=c.tapeA z
      rw [overwrite,ite_eq_right (off t (by omega))]
      exact outside z (fun i hi=>off i (by omega))

end TwoTapes.Physical.Preparation
