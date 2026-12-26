module
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Returned tuple writeback from the newly source-authored A
record-end. The actual B setter chooses retained original fields;
the physical B endpoint is not read or changed by the controller. -/
def texActualFirstReturnTupleWriteTableMaterial {a b p : Nat}
    (dataA : Fin a→Fin p) (edgeA : Fin a→Fin 2) (putB : Fin b→Fin p→Fin b) : Table 2 a b :=
  fun q x y=>if q=0 then
    let w:=putB y (dataA x)
    if edgeA x=1 then ⟨1,x,w,.stay,.stay⟩ else ⟨0,x,w,.right,.right⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- Exact n paid physical returned whole-tuple writes in increasing
coordinate order on the actual marked parent interval. The B
setter's original independent metadata law is composed separately. -/
theorem texActualFirstReturnTupleWriteMeasuredMaterial {a b p : Nat}
    (dataA : Fin a→Fin p) (edgeA : Fin a→Fin 2) (putB : Fin b→Fin p→Fin b)
    (n : Nat) (pos : 0<n)
    (seed : Configuration 2 a b) (start : seed.state=0)
    (source : ∀ i<n,edgeA (seed.tapeA (seed.headA+Int.ofNat i))=
      (if i+1=n then (1:Fin 2) else 0))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<n,ownsA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (seed.headB+Int.ofNat i) ∧ writesB (seed.headB+Int.ofNat i)) :
    let T:=texActualFirstReturnTupleWriteTableMaterial dataA edgeA putB
    let R:=run T seed
    let A:=fun i=>seed.headA+Int.ofNat i
    let B:=fun i=>seed.headB+Int.ofNat i
    let write:=fun i=>putB (seed.tapeB (B i)) (dataA (seed.tapeA (A i)))
    ∀ t≤n,(R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=A (min t (n-1)) ∧ (R t).headB=B (min t (n-1)) ∧
      (R t).tapeA=seed.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeB (B i)=write i) ∧
      (∀ z,(∀ i<t,z≠B i) → (R t).tapeB z=seed.tapeB z) := by
  intro T R A B write t cap
  have signedInject (i j : Nat) (h : B i=B j) : i=j := by
    change seed.headB+Int.ofNat i=seed.headB+Int.ofNat j at h
    exact Int.ofNat_inj.mp (Int.add_left_cancel h)
  have stepB (i : Nat) : B i+1=B (i+1) := by
    change seed.headB+Int.ofNat i+1=seed.headB+Int.ofNat (i+1)
    exact (Int.add_assoc _ _ _).trans (congrArg (fun z : Int=>seed.headB+z) (Int.natCast_add_one i).symm)
  have echo {m : Nat} (f : Int → Fin m) (z : Int) : overwrite f z (f z)=f := by
    funext j
    by_cases eq : j=z <;> simp [overwrite,eq]
  induction t with
  | zero =>
    have b0 : B 0=seed.headB := by
      change seed.headB+Int.ofNat 0=seed.headB
      simp
    have a0 : A 0=seed.headA := Int.add_zero _
    refine ⟨?_,?_,?_,rfl,?_,?_,?_,fun _ _ => rfl⟩
    · change seed.state=(if 0=n then 1 else 0)
      rw [start,ite_eq_right (Nat.ne_of_lt pos)]
    · rw [Nat.zero_min,a0]
      rfl
    · rw [Nat.zero_min,b0]
      rfl
    · change ownsA seed.headA
      rw [←a0]
      exact leaseA 0 pos
    · change ownsB seed.headB
      rw [←b0]
      exact (leaseB 0 pos).1
    · intro i no
      exact (Nat.not_lt_zero i no).elim
  | succ t ih =>
    have tlt : t<n := by omega
    obtain ⟨state,ha,hb,held,_,_,wrote,outside⟩ := ih (by omega)
    rw [ite_eq_right (Nat.ne_of_lt tlt)] at state
    have idx : min t (n-1)=t := by omega
    rw [idx] at ha hb
    have old : (R t).tapeB (B t)=seed.tapeB (B t) :=
      outside (B t) (fun i earlier eq => (Nat.ne_of_gt earlier) (signedInject t i eq))
    have nextRow : T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=
        ⟨if t+1=n then 1 else 0,seed.tapeA (A t),write t,
          if t+1=n then .stay else .right,if t+1=n then .stay else .right⟩ := by
      rw [state,ha,hb,held,old]
      have cell : edgeA (seed.tapeA (A t))=(if t+1=n then 1 else 0) := source t tlt
      by_cases stop : t+1=n
      · have bit : edgeA (seed.tapeA (A t))=1 := by rw [cell,ite_eq_left stop]
        simp [T,texActualFirstReturnTupleWriteTableMaterial,bit,stop,write]
      · have bit : edgeA (seed.tapeA (A t))≠1 := by
          rw [cell,ite_eq_right stop]
          decide
        simp [T,texActualFirstReturnTupleWriteTableMaterial,bit,stop,write]
    have next : R (t+1)=
        ⟨if t+1=n then 1 else 0,seed.tapeA,overwrite (R t).tapeB (B t) (write t),
          A (min (t+1) (n-1)),B (min (t+1) (n-1))⟩ := by
      change step T (R t)=_
      unfold step
      dsimp only
      rw [nextRow,ha,hb,held,echo]
      by_cases last : t+1=n
      · have eq : n-1=t := by omega
        simp only [last,ite_true]
        rw [eq,Nat.min_eq_right (by omega : t≤n)]
        change (⟨1,seed.tapeA,overwrite (R t).tapeB (B t) (write t),A t+0,B t+0⟩ :
          Configuration 2 a b)=_
        rw [Int.add_zero,Int.add_zero]
      · have lhs : A t+1=A (t+1) := by
          change seed.headA+Int.ofNat t+1=seed.headA+Int.ofNat (t+1)
          exact (Int.add_assoc _ _ _).trans
            (congrArg (fun z : Int=>seed.headA+z) (Int.natCast_add_one t).symm)
        simp only [last,ite_false]
        rw [Nat.min_eq_left (by omega : t+1≤n-1)]
        change (⟨0,seed.tapeA,overwrite (R t).tapeB (B t) (write t),A t+1,B t+1⟩ :
          Configuration 2 a b)=_
        rw [lhs,stepB]
    rw [next]
    have within : min (t+1) (n-1)<n := (Nat.min_le_right _ _).trans_lt (Nat.sub_lt pos (by decide))
    refine ⟨rfl,rfl,rfl,rfl,leaseA _ within,(leaseB _ within).1,?_,?_⟩
    · intro i cap
      change overwrite (R t).tapeB (B t) (write t) (B i)=write i
      by_cases now : i=t
      · subst i
        simp [overwrite]
      · have notHere : B i≠B t := fun h => now (signedInject i t h)
        rw [show overwrite (R t).tapeB (B t) (write t) (B i)=(R t).tapeB (B i) by simp [overwrite,notHere]]
        exact wrote i (by omega)
    · intro z disjoint
      change overwrite (R t).tapeB (B t) (write t) z=seed.tapeB z
      have h : z≠B t := disjoint t (by omega)
      rw [show overwrite (R t).tapeB (B t) (write t) z=(R t).tapeB z by simp [overwrite,h]]
      exact outside z (fun i prior => disjoint i (by omega))

end TwoTapes.Physical.Preparation
