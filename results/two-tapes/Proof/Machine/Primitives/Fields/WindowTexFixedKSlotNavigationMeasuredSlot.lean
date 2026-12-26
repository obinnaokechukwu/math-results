module
public import WindowTexFixedKSlotNavigationMeasuredSegment

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Measured K-pass slot contract. K is in the finite control, m is data.
The next-slot decision is not implemented by these rows: the last K pass
holds on the current slot's high cell and parks B at the true alternating
endpoint. The later physical overflow branch decides whether to advance. -/
theorem texSlotKNavMeasuredSlot {K a b raw : Nat}
    (put : Fin a → Bool → Bool → Fin a) (lo hi : Fin b → Bool)
    (oldWord : Fin a → Fin raw) (law : ∀ x l h, oldWord (put x l h)=oldWord x)
    (c : Configuration (K+1) a b) (B0 : Int) (m : Nat)
    (kPos : 0<K) (mPos : 0<m) (start : c.state=0)
    (atB : c.headB=texSlotKNavAnchor B0 m 0)
    (ruler : ∀ i<m, let x := c.tapeB (B0+Int.ofNat i)
      lo x=decide (i=0) ∧ hi x=decide (i+1=m))
    (ownsA ownsB navA : Int → Prop)
    (leaseA : ∀ i<K*m, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (B0+Int.ofNat i)) :
    let R := run (texSlotKNavTable K put lo hi) c
    (∀ j<K, (R (j*m)).state.val=j ∧ (R (j*m)).headA=c.headA+Int.ofNat (j*m) ∧
      (R (j*m)).headB=texSlotKNavAnchor B0 m j) ∧
    (∀ t<K*m, (R t).state.val≠K) ∧
    (R (K*m)).state.val=K ∧ (R (K*m)).headA=c.headA+Int.ofNat (K*m-1) ∧
    (R (K*m)).headB=texSlotKNavAnchor B0 m K ∧
    (∀ t≤K*m, (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<K*m, let z := c.headA+Int.ofNat i
      (R (K*m)).tapeA z=put (c.tapeA z) (decide (i=0)) (decide (i+1=K*m))) ∧
    (∀ z, oldWord ((R (K*m)).tapeA z)=oldWord (c.tapeA z)) ∧
    ∀ z, (∀ i<K*m, z≠c.headA+Int.ofNat i) → (R (K*m)).tapeA z=c.tapeA z := by
  intro R
  let addr := fun i : Nat => c.headA+Int.ofNat i
  let stamp := fun i : Nat => put (c.tapeA (addr i)) (decide (i=0)) (decide (i+1=K*m))
  have injectAddr : Function.Injective addr := by
    intro i j h
    change c.headA+Int.ofNat i=c.headA+Int.ofNat j at h
    exact Int.ofNat_inj.mp (Int.add_left_cancel h)
  have loTag (j k : Nat) : (decide (j=0) && decide (k=0))=decide (j*m+k=0) := by
    by_cases jz : j=0
    · subst j
      simp
    · have pos : 0<j*m := Nat.mul_pos (Nat.pos_of_ne_zero jz) mPos
      have nz : j*m+k≠0 := by omega
      have left : (decide (j=0) && decide (k=0))=false :=
        congrArg (fun v => v && decide (k=0)) (decide_eq_false jz)
      exact left.trans (decide_eq_false nz).symm
  have hiTag (j k : Nat) (hj : j<K) (hk : k<m) :
      (decide (j+1=K) && decide (k+1=m))=decide (j*m+k+1=K*m) := by
    have step : (j+1)*m=j*m+m := Nat.succ_mul _ _
    by_cases last : j+1=K
    · have h : j*m+k+1=K*m ↔ k+1=m := by rw [← last,step]; omega
      simp [last,h]
    · have edge : (j+1)*m<K*m := Nat.mul_lt_mul_of_pos_right (by omega) mPos
      rw [step] at edge
      have ne : j*m+k+1≠K*m := by omega
      simp [last,ne]
  have segment (j : Nat) (hj : j<K) :=
    texSlotKNavMeasuredSegment put lo hi oldWord law c B0 m j hj mPos
      ruler ownsA ownsB navA leaseA leaseB
  have frames (j : Nat) (hj : j≤K) :
      let x := R (j*m)
      x.state.val=j ∧ x.headA=addr (if j=K then j*m-1 else j*m) ∧
      x.headB=texSlotKNavAnchor B0 m j ∧ x.tapeB=c.tapeB ∧
      (∀ i<j*m, x.tapeA (addr i)=stamp i) ∧
      (∀ z, oldWord (x.tapeA z)=oldWord (c.tapeA z)) ∧
      ∀ z, (∀ i<j*m, z≠addr i) → x.tapeA z=c.tapeA z := by
    induction j with
    | zero =>
      simp only [Nat.zero_mul]
      change c.state.val=0 ∧ c.headA=addr (if (0 : Nat)=K then 0-1 else 0) ∧
        c.headB=texSlotKNavAnchor B0 m 0 ∧ c.tapeB=c.tapeB ∧ _ ∧ _ ∧ _
      refine ⟨congrArg Fin.val start,?_,atB,rfl,?_,fun _ => rfl,fun _ _ => rfl⟩
      · rw [ite_eq_right (Nat.ne_of_lt kPos)]
        simp [addr]
      · intro i impossible
        exact False.elim (Nat.not_lt_zero i impossible)
    | succ j ih =>
      have live : j<K := Nat.lt_of_succ_le hj
      obtain ⟨mode,headA,headB,tapeB,already,held,unwritten⟩ := ih (Nat.le_of_lt live)
      have head : (R (j*m)).headA=c.headA+Int.ofNat (j*m) := by
        simpa only [ite_eq_right (Nat.ne_of_lt live),addr] using headA
      obtain ⟨_modes,nextMode,nextA,nextB,holdB,_leases,paint,keptWord,outer⟩ :=
        segment j live mode head headB tapeB
      have step : (j+1)*m=j*m+m := Nat.succ_mul _ _
      refine ⟨nextMode,nextA,nextB,holdB,?_,?_,?_⟩
      · intro i hi'
        by_cases old : i<j*m
        · have noTouch (k : Nat) (_hk : k<m) : addr i≠addr (j*m+k) :=
            fun h => (show i≠j*m+k by omega) (injectAddr h)
          exact (outer _ noTouch).trans (already i old)
        · let k := i-j*m
          have index : j*m+k=i := by dsimp [k]; omega
          have small : k<m := by dsimp [k]; omega
          have clear : (R (j*m)).tapeA (addr i)=c.tapeA (addr i) :=
            unwritten _ (fun v hv h => (show i≠v by omega) (injectAddr h))
          have painted := paint k small
          change (R ((j+1)*m)).tapeA (addr (j*m+k))=
            put ((R (j*m)).tapeA (addr (j*m+k))) (decide (j=0) && decide (k=0))
              (decide (j+1=K) && decide (k+1=m)) at painted
          rw [loTag j k,hiTag j k live small,index,clear] at painted
          exact painted
      · intro z
        exact (keptWord z).trans (held z)
      · intro z hz
        have noNew (i : Nat) (hi : i<m) : z≠addr (j*m+i) := hz _ (by rw [step]; omega)
        have noOld (i : Nat) (hi : i<j*m) : z≠addr i := hz _ (by rw [step]; omega)
        exact (outer z noNew).trans (unwritten z noOld)
  obtain ⟨finalMode,finalA,finalB,_finalTape,lastStamp,lastOld,lastOutside⟩ := frames K (Nat.le_refl _)
  refine ⟨?_,?_,finalMode,?_,finalB,?_,lastStamp,lastOld,lastOutside⟩
  · intro j hj
    obtain ⟨mode,headA,headB,_,_,_,_⟩ := frames j (Nat.le_of_lt hj)
    exact ⟨mode,by simpa only [ite_eq_right (Nat.ne_of_lt hj),addr] using headA,headB⟩
  · intro t ht wrong
    let j := t/m
    have live : j<K := (Nat.div_lt_iff_lt_mul mPos).2 ht
    have rem : t%m<m := Nat.mod_lt _ mPos
    have time : j*m+t%m=t := by
      dsimp [j]
      rw [Nat.mul_comm, Nat.add_comm]
      exact Nat.mod_add_div t m
    obtain ⟨mode,headA,headB,tapeB,_,_,_⟩ := frames j (Nat.le_of_lt live)
    have h : (R (j*m)).headA=c.headA+Int.ofNat (j*m) := by
      simpa only [ite_eq_right (Nat.ne_of_lt live),addr] using headA
    have early := (segment j live mode h headB tapeB).1 (t%m) rem
    rw [time,wrong] at early
    exact (Nat.ne_of_lt live) early.symm
  · rw [ite_eq_left rfl] at finalA
    exact finalA
  · intro t ht
    by_cases last : t=K*m
    · let j := K-1
      have live : j<K := Nat.sub_lt kPos (by decide : 0<(1 : Nat))
      have succJ : j+1=K := Nat.sub_add_cancel (Nat.succ_le_of_lt kPos)
      have paid : j*m+m=K*m := (Nat.succ_mul j m).symm.trans (congrArg (fun n => n*m) succJ)
      obtain ⟨mode,headA,headB,tapeB,_,_,_⟩ := frames j (Nat.le_of_lt live)
      have h : (R (j*m)).headA=c.headA+Int.ofNat (j*m) := by
        simpa only [ite_eq_right (Nat.ne_of_lt live),addr] using headA
      have visits := (segment j live mode h headB tapeB).2.2.2.2.2.1 m (Nat.le_refl _)
      rw [paid] at visits
      exact last.symm ▸ visits
    · have small : t<K*m := lt_of_le_of_ne ht last
      let j := t/m
      have live : j<K := (Nat.div_lt_iff_lt_mul mPos).2 small
      have time : j*m+t%m=t := by
        dsimp [j]
        rw [Nat.mul_comm,Nat.add_comm]
        exact Nat.mod_add_div t m
      obtain ⟨mode,headA,headB,tapeB,_,_,_⟩ := frames j (Nat.le_of_lt live)
      have h : (R (j*m)).headA=c.headA+Int.ofNat (j*m) := by
        simpa only [ite_eq_right (Nat.ne_of_lt live),addr] using headA
      have visits := (segment j live mode h headB tapeB).2.2.2.2.2.1 (t%m) (Nat.le_of_lt (Nat.mod_lt _ mPos))
      rw [time] at visits
      exact visits

end TwoTapes.Physical.Preparation
