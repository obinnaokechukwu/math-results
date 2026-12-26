module
public import WindowTexFixedKSlotNavigationMeasuredPassAndGuide

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact segment lemma at the actual j*m cut. The old j-th configuration
is supplied by the same run induction, not manufactured as a placed seed.
The only Fin2 seed is the measured projection of its full physical words. -/
theorem texSlotKNavMeasuredSegment {K a b raw : Nat}
    (put : Fin a → Bool → Bool → Fin a) (lo hi : Fin b → Bool)
    (oldWord : Fin a → Fin raw) (law : ∀ x l h, oldWord (put x l h)=oldWord x)
    (c : Configuration (K+1) a b) (B0 : Int) (m j : Nat)
    (live : j<K) (mPos : 0<m)
    (ruler : ∀ i<m, let x := c.tapeB (B0+Int.ofNat i)
      lo x=decide (i=0) ∧ hi x=decide (i+1=m))
    (ownsA ownsB navA : Int → Prop)
    (leaseA : ∀ i<K*m, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (B0+Int.ofNat i)) :
    let R := run (texSlotKNavTable K put lo hi) c
    let cut := j*m
    let x := R cut
    x.state.val=j → x.headA=c.headA+Int.ofNat cut →
    x.headB=texSlotKNavAnchor B0 m j → x.tapeB=c.tapeB →
    let y := R ((j+1)*m)
    (∀ t<m, (R (cut+t)).state.val=j) ∧ y.state.val=j+1 ∧
    y.headA=c.headA+Int.ofNat (if j+1=K then (j+1)*m-1 else (j+1)*m) ∧
    y.headB=texSlotKNavAnchor B0 m (j+1) ∧
    y.tapeB=c.tapeB ∧
    (∀ t≤m, (R (cut+t)).tapeB=c.tapeB ∧ ownsA (R (cut+t)).headA ∧ ownsB (R (cut+t)).headB) ∧
    (∀ i<m, let z := c.headA+Int.ofNat (cut+i)
      y.tapeA z=put (x.tapeA z) (decide (j=0) && decide (i=0))
        (decide (j+1=K) && decide (i+1=m))) ∧
    (∀ z, oldWord (y.tapeA z)=oldWord (x.tapeA z)) ∧
    ∀ z, (∀ i<m, z≠c.headA+Int.ofNat (cut+i)) → y.tapeA z=x.tapeA z := by
  intro R cut x mode headA headB tapeB y
  let q : Fin (K+1) := ⟨j,Nat.lt_succ_of_lt live⟩
  let seed : Configuration 2 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let d := texSlotKNavDirection j
  let beginB := texSlotKNavBegin lo hi j
  let endB := texSlotKNavEnd lo hi j
  let localTable := texSlotNavPaintPassTable put beginB endB d (decide (j=0)) (decide (j+1=K))
  let Q := run localTable seed
  have address (i : Nat) : seed.headA+Int.ofNat i=c.headA+Int.ofNat (cut+i) := by
    have a : seed.headA=c.headA+Int.ofNat cut := headA
    have h : Int.ofNat (cut+i)=Int.ofNat cut+Int.ofNat i := Int.natCast_add _ _
    rw [a,h,Int.add_assoc]
  have ltAddress (i : Nat) (hi : i≤(if j+1=K then m-1 else m)) : cut+i<K*m := by
    have step : (j+1)*m=j*m+m := Nat.succ_mul j m
    change j*m+i<K*m
    by_cases last : j+1=K
    · have strictly : i<m := lt_of_le_of_lt (hi.trans_eq (ite_eq_left last))
        (Nat.sub_lt mPos (by decide : 0<(1 : Nat)))
      rw [← last,step]
      omega
    · have small : (j+1)*m<K*m := Nat.mul_lt_mul_of_pos_right (by omega) mPos
      rw [step] at small
      have bound : i≤m := hi.trans_eq (ite_eq_right last)
      omega
  have frameA (i : Nat) (hi : i≤(if j+1=K then m-1 else m)) :
      ownsA (seed.headA+Int.ofNat i) := by
    rw [address]
    exact (leaseA _ (ltAddress i hi)).1
  have writes (i : Nat) (hi : i<m) : navA (seed.headA+Int.ofNat i) := by
    rw [address]
    have within : i≤(if j+1=K then m-1 else m) := by
      by_cases last : j+1=K
      · rw [ite_eq_left last]; omega
      · rw [ite_eq_right last]; omega
    exact (leaseA _ (ltAddress i within)).2
  have bSeed : seed.headB=texSlotKNavAnchor B0 m j := headB
  have bTape : seed.tapeB=c.tapeB := tapeB
  have guide (i : Nat) (hi' : i<m) :
      let z := seed.tapeB (signedRulerAddress seed.headB d i)
      beginB z=decide (i=0) ∧ endB z=decide (i+1=m) := by
    change beginB (seed.tapeB (signedRulerAddress seed.headB d i))=decide (i=0) ∧
      endB (seed.tapeB (signedRulerAddress seed.headB d i))=decide (i+1=m)
    rw [bSeed,bTape]
    exact texSlotKNavGuideFromProtectedRuler lo hi c.tapeB B0 m j ruler i hi'
  have frameB (i : Nat) (hi : i<m) : ownsB (signedRulerAddress seed.headB d i) := by
    rw [bSeed]
    by_cases even : j%2=0
    · change ownsB (signedRulerAddress (texSlotKNavAnchor B0 m j) (texSlotKNavDirection j) i)
      rw [texSlotKNavAnchor,ite_eq_left even,texSlotKNavDirection,ite_eq_left even,
        texSlotKNavLeftAddress B0 m i hi]
      exact leaseB _ (by omega)
    · change ownsB (signedRulerAddress (texSlotKNavAnchor B0 m j) (texSlotKNavDirection j) i)
      rw [texSlotKNavAnchor,ite_eq_right even,texSlotKNavDirection,ite_eq_right even,
        texSlotKNavRightAddress]
      exact leaseB i hi
  obtain ⟨embedded,early,done⟩ := texSlotKNavEmbedMeasuredPass q live put lo hi oldWord law
    seed m mPos rfl guide ownsA ownsB navA frameA writes frameB
  have aGrant : ∀ i≤(if decide (j+1=K) then m-1 else m), ownsA (seed.headA+Int.ofNat i) := by
    simpa only [decide_eq_true_eq] using frameA
  obtain ⟨_oneEarly,_oneDone,lastA,lastB,holdB,visits,paint,keptWord,exterior⟩ :=
    texSlotNavPaintMeasuredPass put oldWord law beginB endB d (decide (j=0)) (decide (j+1=K))
      seed m mPos rfl guide ownsA ownsB navA aGrant writes frameB
  have actualSeed : texSlotKNavEmbed q live seed=x := by
    have qMode : q=x.state := Fin.ext mode.symm
    change (⟨q,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration (K+1) a b)=x
    rw [qMode]
  have after (t : Nat) (ht : t≤m) : R (cut+t)=texSlotKNavEmbed q live (Q t) := by
    have shift (i : Nat) : R (cut+i)=run (texSlotKNavTable K put lo hi) x i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change step (texSlotKNavTable K put lo hi) (R (cut+i))=_
        rw [ih]
        rfl
    exact (shift t).trans (actualSeed ▸ embedded t ht)
  have paid : (j+1)*m=cut+m := Nat.succ_mul _ _
  have final : y=texSlotKNavEmbed q live (Q m) := by
    change R ((j+1)*m)=_
    rw [paid]
    exact after m (Nat.le_refl _)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have state := early t ht
    have lifted := embedded t (Nat.le_of_lt ht)
    have eq := congrArg (fun v : Configuration (K+1) a b => v.state) lifted
    exact congrArg Fin.val ((congrArg (fun v : Configuration (K+1) a b => v.state)
      (after t (Nat.le_of_lt ht))).trans (eq.symm.trans state))
  · have eq := congrArg (fun v : Configuration (K+1) a b => v.state) (embedded m (Nat.le_refl _))
    exact congrArg Fin.val ((congrArg (fun v : Configuration (K+1) a b => v.state)
      final).trans (eq.symm.trans done))
  · rw [final]
    change (Q m).headA=_
    have h : (Q m).headA=seed.headA+Int.ofNat (if j+1=K then m-1 else m) := by
      simpa only [decide_eq_true_eq] using lastA
    rw [h,address]
    by_cases last : j+1=K
    · rw [ite_eq_left last,paid,ite_eq_left last]
      have arith : cut+(m-1)=cut+m-1 := by omega
      rw [arith]
    · rw [ite_eq_right last,paid,ite_eq_right last]
  · rw [final]
    change (Q m).headB=_
    have h : (Q m).headB=signedRulerAddress seed.headB d (m-1) := lastB
    rw [h,bSeed]
    exact texSlotKNavNextAnchor B0 m j mPos
  · rw [final]
    exact holdB.trans tapeB
  · intro t ht
    rw [after t ht]
    have owned := visits t ht
    refine ⟨?_,owned.1,owned.2⟩
    have persistence (i : Nat) : (Q i).tapeB=seed.tapeB := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change (step localTable (Q i)).tapeB=_
        have echo : (localTable (Q i).state ((Q i).tapeA (Q i).headA) ((Q i).tapeB (Q i).headB)).writeB=
            (Q i).tapeB (Q i).headB := by
          unfold localTable texSlotNavPaintPassTable
          split <;> rfl
        unfold step
        dsimp only
        rw [echo]
        funext z
        by_cases sameCell : z=(Q i).headB <;> simp [overwrite,sameCell,ih]
    exact (persistence t).trans bTape
  · intro i hi'
    rw [final]
    have v := (paint i hi').2
    rw [address] at v
    exact v
  · intro z
    rw [final]
    exact keptWord z
  · intro z away
    rw [final]
    exact exterior z (fun i hi h => away i hi (h.trans (address i)))

end TwoTapes.Physical.Preparation
