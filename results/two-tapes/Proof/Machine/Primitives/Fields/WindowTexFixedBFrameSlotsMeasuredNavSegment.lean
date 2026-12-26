module
public import WindowTexFixedBFrameSlotsCyclicTable

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texFrameSlotsNavMode (K : Nat) (v : Fin 4) (q : Fin (K+1)) :
    Fin (texFrameSlotsModeCount K) :=
  ⟨16+v.val*(K+1)+q.val,by
    have hv := Nat.succ_le_of_lt v.isLt
    have hq := q.isLt
    have cap := Nat.mul_le_mul_right (K+1) hv
    rw [Nat.succ_mul] at cap
    unfold texFrameSlotsModeCount
    omega⟩

def texFrameSlotsNavCfg {a b : Nat} (K : Nat) (v : Fin 4) (x : Configuration (K+1) a b) :
    Configuration (texFrameSlotsModeCount K) a b :=
  ⟨texFrameSlotsNavMode K v x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩

theorem texFrameSlotsNavModeFacts (K : Nat) (v : Fin 4) (q : Fin (K+1)) :
    let i := (texFrameSlotsNavMode K v q).val
    16≤i ∧ i<texFrameSlotsAux K ∧
      (i-16)/(K+1)=v.val ∧ (i-16)%(K+1)=q.val := by
  intro i
  have shift : i-16=v.val*(K+1)+q.val := by
    change 16+v.val*(K+1)+q.val-16=_
    omega
  have hv := Nat.succ_le_of_lt v.isLt
  have hq := q.isLt
  have cap := Nat.mul_le_mul_right (K+1) hv
  rw [Nat.succ_mul] at cap
  refine ⟨?_,?_,?_,?_⟩
  · change 16≤16+v.val*(K+1)+q.val
    omega
  · change 16+v.val*(K+1)+q.val<16+4*(K+1)
    omega
  · rw [shift,Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.succ_pos K),Nat.div_eq_of_lt hq,Nat.zero_add]
  · rw [shift,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hq]

theorem texFrameSlotsCyclicNavRow {a b raw : Nat} (K : Nat) (v : Fin 4)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool)
    (q : Fin (K+1)) (x : Fin a) (y : Fin b) (live : q.val<K) :
    let w := texSlotKNavTable K (if v.val/2=0 then putFirst else putLater) shortLow shortHigh q x y
    texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh (texFrameSlotsNavMode K v q) x y =
      ⟨texFrameSlotsNavMode K v w.state,w.writeA,w.writeB,w.moveA,w.moveB⟩ := by
  intro w
  obtain ⟨lower,upper,variant,pass⟩ := texFrameSlotsNavModeFacts K v q
  have noCounter : ¬(texFrameSlotsNavMode K v q).val<12 := by omega
  have noSeek : ¬(texFrameSlotsNavMode K v q).val<16 := by omega
  have id (h : ((texFrameSlotsNavMode K v q).val-16)%(K+1)<K+1) :
      (⟨((texFrameSlotsNavMode K v q).val-16)%(K+1),h⟩ : Fin (K+1))=q := Fin.ext pass
  unfold texFrameSlotsCyclicTable
  rw [ite_eq_right noCounter,ite_eq_right noSeek,ite_eq_left upper]
  dsimp only
  have actualLive : ((texFrameSlotsNavMode K v q).val-16)%(K+1)<K := by
    rw [pass]
    exact live
  rw [variant,ite_eq_left actualLive,id]
  have cap := (texFrameSlotsNavMode K v w.state).isLt
  change 16+v.val*(K+1)+w.state.val<texFrameSlotsModeCount K at cap
  exact congrArg (fun mode : Fin (texFrameSlotsModeCount K) =>
    (⟨mode,w.writeA,w.writeB,w.moveA,w.moveB⟩ : Instruction (texFrameSlotsModeCount K) a b))
    (Fin.ext (Nat.mod_eq_of_lt cap))

theorem texFrameSlotsCyclicNavPrefix {a b raw : Nat} (K : Nat) (v : Fin 4)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (c : Configuration (K+1) a b) (paid : Nat)
    (live : ∀ t<paid, (run (texSlotKNavTable K (if v.val/2=0 then putFirst else putLater) shortLow shortHigh) c t).state.val<K) :
    let cyclic := texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh
    let localTable := texSlotKNavTable K (if v.val/2=0 then putFirst else putLater) shortLow shortHigh
    ∀ t≤paid, run cyclic (texFrameSlotsNavCfg K v c) t=texFrameSlotsNavCfg K v (run localTable c t) := by
  intro cyclic localTable t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := run localTable c t
    have earlier : t<paid := Nat.lt_of_succ_le ht
    change step cyclic (run cyclic (texFrameSlotsNavCfg K v c) t)=texFrameSlotsNavCfg K v (step localTable x)
    rw [ih (Nat.le_of_lt earlier)]
    have row := texFrameSlotsCyclicNavRow K v F putFirst putLater shortLow shortHigh x.state
      (x.tapeA x.headA) (x.tapeB x.headB) (live t earlier)
    dsimp only at row
    change step (texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh)
      (texFrameSlotsNavCfg K v x)=texFrameSlotsNavCfg K v (step localTable x)
    unfold step texFrameSlotsNavCfg
    dsimp only
    rw [row]

/-- Actual whole-slot paid run within the fixed cyclic controller. The
physically latched variant v stays unchanged through all K passes. -/
theorem texFrameSlotsCyclicMeasuredNav {a b raw old : Nat} (K : Nat) (v : Fin 4)
    (F : TexSlotCounterLens b raw) (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (shortLow shortHigh : Fin b → Bool) (oldWord : Fin a → Fin old)
    (preserveFirst : ∀ x lo hi, oldWord (putFirst x lo hi)=oldWord x)
    (preserveLater : ∀ x lo hi, oldWord (putLater x lo hi)=oldWord x)
    (c : Configuration (K+1) a b) (low : Int) (m : Nat)
    (kPos : 0<K) (mPos : 0<m) (start : c.state=0)
    (atB : c.headB=texSlotKNavAnchor low m 0)
    (ruler : ∀ i<m, let x := c.tapeB (low+Int.ofNat i)
      shortLow x=decide (i=0) ∧ shortHigh x=decide (i+1=m))
    (ownsA ownsB navA : Int → Prop)
    (leaseA : ∀ i<K*m, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (low+Int.ofNat i)) :
    let put := if v.val/2=0 then putFirst else putLater
    let cyclic := texFrameSlotsCyclicTable K F putFirst putLater shortLow shortHigh
    let R := run cyclic (texFrameSlotsNavCfg K v c)
    let y := R (K*m)
    (∀ t<K*m, ∃ q : Fin (K+1), q.val<K ∧ (R t).state=texFrameSlotsNavMode K v q) ∧
    y.state=texFrameSlotsNavMode K v ⟨K,Nat.lt_succ_self K⟩ ∧
    y.headA=c.headA+Int.ofNat (K*m-1) ∧ y.headB=texSlotKNavAnchor low m K ∧
    (∀ t≤K*m, (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<K*m, let z := c.headA+Int.ofNat i
      y.tapeA z=put (c.tapeA z) (decide (i=0)) (decide (i+1=K*m))) ∧
    (∀ z, oldWord (y.tapeA z)=oldWord (c.tapeA z)) ∧
    ∀ z, (∀ i<K*m, z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z := by
  intro put cyclic R y
  have law (x : Fin a) (l h : Bool) : oldWord (put x l h)=oldWord x := by
    by_cases first : v.val/2=0
    · change oldWord ((if v.val/2=0 then putFirst else putLater) x l h)=_
      rw [ite_eq_left first]
      exact preserveFirst _ _ _
    · change oldWord ((if v.val/2=0 then putFirst else putLater) x l h)=_
      rw [ite_eq_right first]
      exact preserveLater _ _ _
  obtain ⟨_boundaries,early,mode,headA,headB,visits,marks,project,outside⟩ :=
    texSlotKNavMeasuredSlot put shortLow shortHigh oldWord law c low m kPos mPos start atB ruler
      ownsA ownsB navA leaseA leaseB
  let localTable := texSlotKNavTable K put shortLow shortHigh
  let Q := run localTable c
  have live (t : Nat) (ht : t<K*m) : (Q t).state.val<K := by
    have cap := (Q t).state.isLt
    have ne : (Q t).state.val≠K := early t ht
    omega
  have pref (t : Nat) (ht : t≤K*m) : R t=texFrameSlotsNavCfg K v (Q t) :=
    texFrameSlotsCyclicNavPrefix K v F putFirst putLater shortLow shortHigh c (K*m) live t ht
  have final : y=texFrameSlotsNavCfg K v (Q (K*m)) := pref _ (Nat.le_refl _)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    refine ⟨(Q t).state,live t ht,?_⟩
    rw [pref t (Nat.le_of_lt ht)]
    rfl
  · rw [final]
    exact congrArg (texFrameSlotsNavMode K v) (Fin.ext mode)
  · exact (congrArg (fun x : Configuration (texFrameSlotsModeCount K) a b => x.headA) final).trans headA
  · exact (congrArg (fun x : Configuration (texFrameSlotsModeCount K) a b => x.headB) final).trans headB
  · intro t ht
    rw [pref t ht]
    exact visits t ht
  · rw [final]
    exact marks
  · rw [final]
    exact project
  · rw [final]
    exact outside

end TwoTapes.Physical.Preparation
