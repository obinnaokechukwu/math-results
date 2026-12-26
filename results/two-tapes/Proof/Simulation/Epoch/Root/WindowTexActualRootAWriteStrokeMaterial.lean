module
public import WindowUnarySignedRulerDrive
public import WindowTexActualEpochMeasuredBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- One actual B-metered write sweep. The scanned A cell is
written even at the last ruler cell; A advances one cell on
every paid row while B suppresses its last move. The meter is
an actual retained B ruler, not an input integer in the table. -/
def texActualRootAWriteStrokeTableMaterial {a b : Nat}
    (endB : Fin b→Bool) (direction : Motion) (put : Fin a→Fin a) : Table 2 a b :=
  fun q x y=>if q=0 then
    ⟨if endB y then 1 else 0,put x,y,.right,if endB y then .stay else direction⟩
  else ⟨q,x,y,.stay,.stay⟩

def texActualRootAWritePrefixMaterial {a : Nat} (put : Fin a→Fin a) (tape : Int→Fin a)
    (base : Int) (n : Nat) : Int→Fin a :=
  fun z=>if base≤z ∧ z<base+Int.ofNat n then put (tape z) else tape z

theorem texActualRootAWritePrefixAtMaterial {a : Nat} (put : Fin a→Fin a) (tape : Int→Fin a)
    (base : Int) (n : Nat) :
    texActualRootAWritePrefixMaterial put tape base n (base+Int.ofNat n)=tape (base+Int.ofNat n) :=
  ite_eq_right (fun h=>(lt_irrefl _ h.2))

theorem texActualRootAWritePrefixNextMaterial {a : Nat} (put : Fin a→Fin a) (tape : Int→Fin a)
    (base : Int) (n : Nat) :
    overwrite (texActualRootAWritePrefixMaterial put tape base n) (base+Int.ofNat n) (put (tape (base+Int.ofNat n)))=
      texActualRootAWritePrefixMaterial put tape base (n+1) :=by
  funext z
  let W:=texActualRootAWritePrefixMaterial put tape base
  have cast : Int.ofNat (n+1)=Int.ofNat n+1:=Int.natCast_add _ _
  have nn : 0≤Int.ofNat n:=Int.natCast_nonneg n
  by_cases e : z=base+Int.ofNat n
  · have inside : base≤z ∧ z<base+Int.ofNat (n+1) :=by rw [cast]; omega
    change (if z=base+Int.ofNat n then _ else W n z)=W (n+1) z
    rw [ite_eq_left e]
    unfold W texActualRootAWritePrefixMaterial
    rw [ite_eq_left inside,e]
  · change (if z=base+Int.ofNat n then _ else W n z)=W (n+1) z
    rw [ite_eq_right e]
    by_cases old : base≤z ∧ z<base+Int.ofNat n
    · have inside : base≤z ∧ z<base+Int.ofNat (n+1) :=by rw [cast]; omega
      unfold W texActualRootAWritePrefixMaterial
      rw [ite_eq_left old,ite_eq_left inside]
    · have outside : ¬(base≤z ∧ z<base+Int.ofNat (n+1)) :=by rw [cast]; omega
      unfold W texActualRootAWritePrefixMaterial
      rw [ite_eq_right old,ite_eq_right outside]

/-- Exact every paid prefix of the real write stroke, including
the extra A landing one beyond the written run. B is read-only
and the whole destination prefix is the literal updated tape. -/
theorem texActualRootAWriteStrokeMeasuredMaterial {a b : Nat}
    (endB : Fin b→Bool) (direction : Motion) (put : Fin a→Fin a)
    (c : Configuration 2 a b) (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,endB (c.tapeB (signedRulerAddress c.headB direction i))=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ i≤N,ownsA (c.headA+Int.ofNat i))
    (grantB : ∀ i<N,ownsB (signedRulerAddress c.headB direction i))
    (writeA : ∀ i<N,writesA (c.headA+Int.ofNat i)) :
    let T:=texActualRootAWriteStrokeTableMaterial endB direction put
    let R:=run T c
    TexEpochMeasuredBankCut T c N 1 ownsA ownsB ∧
    (∀ t≤N,R t=⟨if t=N then 1 else 0,texActualRootAWritePrefixMaterial put c.tapeA c.headA t,c.tapeB,
      c.headA+Int.ofNat t,signedRulerAddress c.headB direction (min t (N-1))⟩) ∧
    (∀ i<N,writesA (R i).headA) :=by
  intro T R
  let W:=texActualRootAWritePrefixMaterial put c.tapeA c.headA
  let pose:=fun t=> (⟨if t=N then 1 else 0,W t,c.tapeB,c.headA+Int.ofNat t,
    signedRulerAddress c.headB direction (min t (N-1))⟩ : Configuration 2 a b)
  have echo (tape : Int→Fin b) (z0 : Int) : overwrite tape z0 (tape z0)=tape:=by
    funext z
    by_cases e : z=z0 <;> simp [overwrite,e]
  have addrNext (i : Nat) : signedRulerAddress c.headB direction i+direction.delta=signedRulerAddress c.headB direction (i+1) :=by
    have cast : Int.ofNat (i+1)=Int.ofNat i+1:=rfl
    simp only [signedRulerAddress,cast,Int.mul_add,Int.mul_one,Int.add_assoc]
  have all (t : Nat) (ht : t≤N) : R t=pose t :=by
    induction t with
    | zero =>
      have empty : W 0=c.tapeA:=by
        funext z
        exact ite_eq_right (by change ¬(c.headA≤z ∧ z<c.headA+0); omega)
      change c=pose 0
      have zero : signedRulerAddress c.headB direction 0=c.headB:=by simp [signedRulerAddress]
      dsimp only [pose]
      rw [ite_eq_right (Nat.ne_of_lt positive),empty,Nat.zero_min,zero,←entry]
      change c=⟨c.state,c.tapeA,c.tapeB,c.headA+0,c.headB⟩
      simp only [Int.add_zero]
    | succ t ih =>
      have live : t<N:=by omega
      have cap : t≤N-1:=by omega
      let x:=pose t
      have prior : R t=x:=ih live.le
      have atA : x.headA=c.headA+Int.ofNat t:=rfl
      have atB : x.headB=signedRulerAddress c.headB direction t:=by
        change signedRulerAddress c.headB direction (min t (N-1))=_
        rw [Nat.min_eq_left cap]
      have state : x.state=0:=ite_eq_right (Nat.ne_of_lt live)
      have rawA : x.tapeA x.headA=c.tapeA (c.headA+Int.ofNat t):=texActualRootAWritePrefixAtMaterial put c.tapeA c.headA t
      have endAt : endB (x.tapeB x.headB)=decide (t+1=N):=by
        change endB (c.tapeB x.headB)=_
        rw [atB]
        exact chart t live
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨if t+1=N then 1 else 0,put (c.tapeA (c.headA+Int.ofNat t)),c.tapeB x.headB,.right,
            if t+1=N then .stay else direction⟩:=by
        unfold T texActualRootAWriteStrokeTableMaterial
        rw [state,ite_eq_left rfl,rawA,endAt]
        by_cases e : t+1=N <;> simp [e,x,pose]
      have motionB : x.headB+(if t+1=N then Motion.stay else direction).delta=
          signedRulerAddress c.headB direction (min (t+1) (N-1)) :=by
        rw [atB]
        by_cases e : t+1=N
        · have h : N-1=t:=by omega
          rw [ite_eq_left e,h,Nat.min_eq_right (Nat.le_succ t)]
          exact Int.add_zero _
        · rw [ite_eq_right e,Nat.min_eq_left (by omega)]
          exact addrNext t
      change step T (R t)=pose (t+1)
      rw [prior]
      unfold step
      rw [row]
      change (⟨if t+1=N then 1 else 0,
        overwrite (W t) (c.headA+Int.ofNat t) (put (c.tapeA (c.headA+Int.ofNat t))),
        overwrite c.tapeB x.headB (c.tapeB x.headB),c.headA+Int.ofNat t+1,
        x.headB+(if t+1=N then Motion.stay else direction).delta⟩ : Configuration 2 a b)=_
      have paint : overwrite (W t) (c.headA+Int.ofNat t) (put (c.tapeA (c.headA+Int.ofNat t)))=W (t+1) :=
        texActualRootAWritePrefixNextMaterial put c.tapeA c.headA t
      rw [paint,echo,motionB,
        show c.headA+Int.ofNat t+1=c.headA+Int.ofNat (t+1) from
          Int.add_assoc _ _ _]
  refine ⟨⟨?_,?_,?_⟩,all,?_⟩
  · intro t ht
    change (R t).state≠1
    rw [all t ht.le]
    change (if t=N then (1:Fin 2) else 0)≠1
    rw [ite_eq_right (Nat.ne_of_lt ht)]
    decide
  · change (R N).state=1
    rw [all N (Nat.le_refl _)]
    exact ite_eq_left rfl
  · intro t ht
    change ownsA (R t).headA∧ownsB (R t).headB
    rw [all t ht]
    exact ⟨grantA t ht,grantB _ (by have h:=Nat.min_le_right t (N-1); omega)⟩
  · intro i hi
    rw [all i hi.le]
    exact writeA i hi

end TwoTapes.Physical.Preparation
