module
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual forward navigation painter on A. The B ruler supplies
its low and high bits at the scanned cell; the protected B symbol
is echoed, and each nonterminal row advances A one cell. -/
def texSlotNavPaintPassTable {a b : Nat}
    (put : Fin a → Bool → Bool → Fin a) (lo hi : Fin b → Bool)
    (moveB : Motion) (firstPass lastPass : Bool) : Table 2 a b :=
  fun q x y =>
    if q=0 then
      ⟨if hi y then 1 else 0,
        put x (firstPass && lo y) (lastPass && hi y),y,
        if hi y && lastPass then .stay else .right,
        if hi y then .stay else moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Mathematical tape witness for t actual painted prefix cells.
It is not a physical counter, table mode, or allocated track. -/
private def navPaintPrefix {a : Nat} (base : Int)
    (source : Int → Fin a) (paint : Nat → Fin a) : Nat → Int → Fin a
  | 0 => source
  | t+1 => overwrite (navPaintPrefix base source paint t)
      (base+Int.ofNat t) (paint t)

private theorem navPaintAddressInj (base : Int) {i j : Nat}
    (h : base+Int.ofNat i=base+Int.ofNat j) : i=j := by
  change base+(i:Int)=base+(j:Int) at h
  omega

private theorem navPaintPrefixFacts {a : Nat} {α : Type}
    (base : Int) (source : Int→Fin a) (paint : Nat→Fin a)
    (keep : Fin a→α) (held : ∀ i,keep (paint i)=keep (source (base+Int.ofNat i)))
    (t : Nat) :
    (∀ i<t,navPaintPrefix base source paint t (base+Int.ofNat i)=paint i) ∧
    (∀ z,(∀ i<t,z≠base+Int.ofNat i)→navPaintPrefix base source paint t z=source z) ∧
    (∀ z,keep (navPaintPrefix base source paint t z)=keep (source z)) := by
  induction t with
  | zero =>
    exact ⟨fun i h=>(Nat.not_lt_zero _ h).elim,fun _ _=>rfl,fun _=>rfl⟩
  | succ t ih =>
    refine ⟨?_,?_,?_⟩
    · intro i hit
      change overwrite (navPaintPrefix base source paint t) (base+Int.ofNat t)
        (paint t) (base+Int.ofNat i)=paint i
      by_cases same : i=t
      · subst i
        rw [overwrite,ite_eq_left rfl]
      · have diff : base+Int.ofNat i≠base+Int.ofNat t :=
          fun eq=>same (navPaintAddressInj base eq)
        rw [overwrite,ite_eq_right diff]
        exact ih.1 i (by omega)
    · intro z notSeen
      change overwrite (navPaintPrefix base source paint t) (base+Int.ofNat t) (paint t) z=source z
      rw [overwrite,ite_eq_right (notSeen t (by omega))]
      exact ih.2.1 z (fun i hit=>notSeen i (by omega))
    · intro z
      change keep (overwrite (navPaintPrefix base source paint t) (base+Int.ofNat t) (paint t) z)=keep (source z)
      by_cases same : z=base+Int.ofNat t
      · rw [same,overwrite,ite_eq_left rfl]
        exact held t
      · rw [overwrite,ite_eq_right same]
        exact ih.2.2 z

private theorem navPaintSignedSucc (base : Int) (dir : Motion) (t : Nat) :
    signedRulerAddress base dir t+dir.delta=signedRulerAddress base dir (t+1) := by
  have inc : Int.ofNat (t+1)=Int.ofNat t+1 := rfl
  simp only [signedRulerAddress,inc,Int.mul_add,Int.mul_one,Int.add_assoc]

/-- Exact measured navigation paint pass, with actual first-hit
clock, both physical ownership leases, and complete raw-field
custody. The local writer may modify only its selected projection. -/
theorem texSlotNavPaintMeasuredPass {a b : Nat} {α : Type}
    (put : Fin a→Bool→Bool→Fin a) (keep : Fin a→α)
    (held : ∀ w l h,keep (put w l h)=keep w)
    (lo hi : Fin b→Bool) (moveB : Motion) (firstPass lastPass : Bool)
    (c : Configuration 2 a b) (m : Nat) (pos : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let x:=c.tapeB (signedRulerAddress c.headB moveB i)
      lo x=decide (i=0) ∧ hi x=decide (i+1=m))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤(if lastPass then m-1 else m),ownsA (c.headA+Int.ofNat i))
    (grant : ∀ i<m,writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB moveB i)) :
    let T := texSlotNavPaintPassTable put lo hi moveB firstPass lastPass
    let R := run T c
    let y := R m
    (∀ t<m,(R t).state=0) ∧ y.state=1 ∧
    y.headA=c.headA+Int.ofNat (if lastPass then m-1 else m) ∧
    y.headB=signedRulerAddress c.headB moveB (m-1) ∧ y.tapeB=c.tapeB ∧
    (∀ t≤m,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<m,let z:=c.headA+Int.ofNat i
      writesA z ∧ y.tapeA z=put (c.tapeA z)
        (firstPass && decide (i=0)) (lastPass && decide (i+1=m))) ∧
    (∀ z,keep (y.tapeA z)=keep (c.tapeA z)) ∧
    (∀ z,(∀ i<m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) := by
  intro T R y
  let addrA (i : Nat) := c.headA+Int.ofNat i
  let addrB (i : Nat) := signedRulerAddress c.headB moveB i
  let paint (i : Nat) := put (c.tapeA (addrA i))
      (firstPass && decide (i=0)) (lastPass && decide (i+1=m))
  let P (t : Nat) := navPaintPrefix c.headA c.tapeA paint t
  have keepPaint (i : Nat) : keep (paint i)=keep (c.tapeA (c.headA+Int.ofNat i)) := held _ _ _
  have custody (t : Nat) := navPaintPrefixFacts c.headA c.tapeA paint keep keepPaint t
  have prior (t : Nat) : P t (addrA t)=c.tapeA (addrA t) := by
    apply (custody t).2.1
    intro i hit equal
    have same := navPaintAddressInj c.headA equal
    omega
  have echo {d : Nat} (s : Int→Fin d) (z : Int) : overwrite s z (s z)=s := by
    funext v
    by_cases eq : v=z <;> simp [overwrite,eq]
  have nextA (t : Nat) : addrA t+1=addrA (t+1) := by
    change c.headA+Int.ofNat t+1=c.headA+Int.ofNat (t+1)
    have inc : Int.ofNat (t+1)=Int.ofNat t+1 := rfl
    rw [inc,Int.add_assoc]
  have active (t : Nat) (ht : t<m) :
      R t=⟨0,P t,c.tapeB,addrA t,addrB t⟩ := by
    induction t with
    | zero =>
      change c=⟨0,c.tapeA,c.tapeB,c.headA+Int.ofNat 0,signedRulerAddress c.headB moveB 0⟩
      have zA : c.headA+Int.ofNat 0=c.headA := Int.add_zero _
      have zB : signedRulerAddress c.headB moveB 0=c.headB := by
        simp [signedRulerAddress]
      rw [zA,zB,←entry]
    | succ t ih =>
      have hsmall : t<m := by omega
      have loEq : lo (c.tapeB (addrB t))=decide (t=0) := (chart t hsmall).1
      have hiEq : hi (c.tapeB (addrB t))=false :=
        (chart t hsmall).2.trans (decide_eq_false (by omega))
      have row : T 0 (P t (addrA t)) (c.tapeB (addrB t))=
          ⟨0,paint t,c.tapeB (addrB t),.right,moveB⟩ := by
        rw [prior t]
        have notLast : t+1≠m := by omega
        simp [T,texSlotNavPaintPassTable,loEq,hiEq,paint,notLast]
      change step T (R t)=_
      rw [ih hsmall]
      unfold step
      dsimp only
      rw [row]
      dsimp only
      rw [echo]
      change (⟨0,overwrite (P t) (addrA t) (paint t),c.tapeB,
        addrA t+1,signedRulerAddress c.headB moveB t+moveB.delta⟩ : Configuration 2 a b)=_
      rw [nextA,navPaintSignedSucc]
      rfl
  have lastTick : m-1+1=m := by omega
  have final : y=⟨1,P m,c.tapeB,addrA (if lastPass then m-1 else m),addrB (m-1)⟩ := by
    let t := m-1
    have ht : t<m := by dsimp [t]; omega
    have done : t+1=m := lastTick
    have loEq : lo (c.tapeB (addrB t))=decide (t=0) := (chart t ht).1
    have hiEq : hi (c.tapeB (addrB t))=true :=
      (chart t ht).2.trans (decide_eq_true done)
    have row : T 0 (P t (addrA t)) (c.tapeB (addrB t))=
        ⟨1,paint t,c.tapeB (addrB t),(if lastPass then .stay else .right),.stay⟩ := by
      rw [prior t]
      simp [T,texSlotNavPaintPassTable,loEq,hiEq,paint,done]
    have stepEq : y=step T (R t) := by
      calc
        y=R (t+1) := congrArg R done.symm
        _=step T (R t) := rfl
    rw [stepEq,active t ht]
    unfold step
    dsimp only
    rw [row]
    dsimp only
    rw [echo]
    have headA : addrA t+(if lastPass then Motion.stay else .right).delta=
        addrA (if lastPass then m-1 else m) := by
      cases lastPass
      · change addrA t+1=addrA m
        rw [nextA,done]
      · change addrA t+0=addrA (m-1)
        exact Int.add_zero _
    have headB : addrB t+Motion.stay.delta=addrB (m-1) := Int.add_zero _
    have paintEq : overwrite (P t) (addrA t) (paint t)=P m := by
      calc
        overwrite (P t) (addrA t) (paint t)=P (t+1) := rfl
        _=P m := congrArg P done
    rw [headA,headB,paintEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact congrArg (fun z : Configuration 2 a b=>z.state) (active t ht)
  · rw [final]
  · rw [final]
  · rw [final]
  · rw [final]
  · intro t ht
    by_cases terminal : t=m
    · subst t
      change ownsA y.headA ∧ ownsB y.headB
      rw [final]
      exact ⟨leaseA _ le_rfl,leaseB _ (by omega)⟩
    · have small : t<m := by omega
      rw [active t small]
      refine ⟨?_,leaseB t small⟩
      apply leaseA
      cases lastPass
      · change t≤m
        exact Nat.le_of_lt small
      · change t≤m-1
        omega
  · intro i hit
    rw [final]
    exact ⟨grant i hit,(custody m).1 i hit⟩
  · intro z
    rw [final]
    exact (custody m).2.2 z
  · intro z notSeen
    rw [final]
    exact (custody m).2.1 z notSeen

end TwoTapes.Physical.Preparation
