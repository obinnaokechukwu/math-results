module

public import WindowUnaryRulerDoubleCore
import WindowUnaryRulerWritePhases
import WindowUnaryRulerDoubleImage

public section

namespace TwoTapes.Physical.Preparation

/-- Exact literal Appendix A doubling. The only authority at entry
is the actual A ruler and the two protected leased spans. No B
endpoint tag is assumed. A length-twoh B ruler is freshly authored
and both heads physically return to their anchors. -/
theorem actualRulerDouble {a b p : Nat} (D : RulerDoubleCodec a b p)
    (h : Nat) (c : Configuration 6 a b) (positive : 0<h) (entry : c.state=0)
    (source : rulerSourceCertified D h c)
    (ownsA ownsB scratchB : Int → Prop)
    (grantA : ∀ i : Nat, i<h → ownsA (c.headA+Int.ofNat i))
    (grantB : ∀ i : Nat, i<2*h → ownsB (c.headB+Int.ofNat i))
    (writeGrant : ∀ i : Nat, i<2*h → scratchB (c.headB+Int.ofNat i)) :
    let r := run (rulerDoubleTable D) c
    let done := rulerDoubleCost h
    (∀ t : Nat, t≤done →
      let x := r t
      c.headA≤x.headA ∧ x.headA≤c.headA+Int.ofNat (h-1) ∧
      c.headB≤x.headB ∧ x.headB≤c.headB+Int.ofNat (2*h-1) ∧
      ownsA x.headA ∧ ownsB x.headB ∧ x.tapeA=c.tapeA ∧
      (∀ z : Int, D.keptB (x.tapeB z)=D.keptB (c.tapeB z)) ∧
      (∀ z : Int, x.tapeB z≠c.tapeB z → scratchB z)) ∧
    (∀ t : Nat, t<done → (r t).state≠5) ∧
    (r done).state=5 ∧ (r done).headA=c.headA ∧ (r done).headB=c.headB ∧
    rulerDoubleImage D h c (r done) ∧
    (∀ i : Nat, i<2*h →
      D.lowB ((r done).tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      D.highB ((r done).tapeB (c.headB+Int.ofNat i))=decide (i+1=2*h)) := by
  intro r done
  let T : Table 6 a b := rulerDoubleTable D
  let C₁ := r h
  let C₂ := r (2*h+1)
  let filled := r (3*h+1)
  obtain ⟨first,middle,a2,b2,rawA2,rawB2,second⟩ := rulerDoubleWritePhases D h c positive entry source
  have completed : RulerStreamFrame D true h h C₂ filled := by
    have clk : 3*h+1=2*h+1+h := by omega
    have exactRun : filled=r (2*h+1+h) := congrArg r clk
    rw [exactRun]
    exact second h (Nat.le_refl _)
  have normalFirst : RulerStreamFrame D false h h c C₁ := first h (Nat.le_refl _)
  have image : rulerDoubleImage D h c filled :=
    rulerDoubleStreamImage D h c C₁ C₂ filled positive normalFirst completed b2 rawB2
  have aFilled : filled.tapeA=c.tapeA := completed.keepA.trans rawA2
  have qa : filled.state=4 := by
    have mode := completed.mode
    rw [ite_eq_left (Eq.refl h)] at mode
    exact mode
  have af : filled.headA=c.headA+Int.ofNat (h-1) := by
    have spot := completed.atA
    rw [a2,Nat.min_eq_right (by omega : h-1≤h)] at spot
    exact spot
  have chartB (j : Nat) : C₂.headB+Int.ofNat j=c.headB+Int.ofNat (h+j) := by
    rw [b2,Int.add_assoc]
    exact congrArg (fun z : Int => c.headB+z) (Int.natCast_add h j).symm
  have bf : filled.headB=c.headB+Int.ofNat (2*h-1) := by
    have spot := completed.atB
    rw [Nat.min_eq_right (by omega : h-1≤h),chartB] at spot
    have sum : h+(h-1)=2*h-1 := by omega
    rw [sum] at spot
    exact spot
  have leftA (i : Nat) (hi : i<h) : D.lowA (filled.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    rw [aFilled]
    exact source.1 i hi
  have leftB (i : Nat) (hi : i<2*h) : D.lowB (filled.tapeB (c.headB+Int.ofNat i))=decide (i=0) := by
    rw [image.1 i hi]
    exact D.outLow _ _ _
  have append (x : Configuration 6 a b) (t u : Nat) :
      run T x (t+u)=run T (run T x t) u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      change step T (run T x (t+u))=step T (run T (run T x t) u)
      rw [ih]
  have back (u : Nat) (hu : u≤2*h) :
      r (3*h+1+u)=⟨(if u=2*h then 5 else 4),filled.tapeA,filled.tapeB,
        c.headA+Int.ofNat (rulerBackOffset h u),c.headB+Int.ofNat (rulerBackOffset (2*h) u)⟩ :=
    (append c (3*h+1) u).trans
      (rulerDoubleJointBack D h filled c.headA c.headB positive qa af bf leftA leftB u hu)
  have frameFilled (z : Int) : D.keptB (filled.tapeB z)=D.keptB (c.tapeB z) := by
    have fromFirst : D.keptB (C₂.tapeB z)=D.keptB (C₁.tapeB z) :=
      congrArg D.keptB (congrFun rawB2 z)
    exact (completed.kept z).trans (fromFirst.trans (normalFirst.kept z))
  let outside (z : Int) := ∀ j : Nat, j<2*h → z≠c.headB+Int.ofNat j
  let scope (x : Configuration 6 a b) : Prop :=
    c.headA≤x.headA ∧ x.headA≤c.headA+Int.ofNat (h-1) ∧
    c.headB≤x.headB ∧ x.headB≤c.headB+Int.ofNat (2*h-1) ∧
    ownsA x.headA ∧ ownsB x.headB ∧ x.tapeA=c.tapeA ∧
    (∀ z : Int, D.keptB (x.tapeB z)=D.keptB (c.tapeB z)) ∧
    (∀ z : Int, x.tapeB z≠c.tapeB z → scratchB z)
  have cover (x : Configuration 6 a b) (i j : Nat) (ha : i<h) (hb : j<2*h)
      (pa : x.headA=c.headA+Int.ofNat i) (pb : x.headB=c.headB+Int.ofNat j)
      (keptA : x.tapeA=c.tapeA) (kept : ∀ z : Int, D.keptB (x.tapeB z)=D.keptB (c.tapeB z))
      (unwritten : ∀ z : Int, outside z → x.tapeB z=c.tapeB z) : scope x := by
    have ia : (0 : Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
    have jb : (0 : Int)≤Int.ofNat j := Int.ofNat_le.mpr (Nat.zero_le j)
    have hi : Int.ofNat i≤Int.ofNat (h-1) := Int.ofNat_le.mpr (by omega)
    have hj : Int.ofNat j≤Int.ofNat (2*h-1) := Int.ofNat_le.mpr (by omega)
    dsimp only [scope]
    rw [pa,pb]
    refine ⟨by omega,by omega,by omega,by omega,grantA i ha,grantB j hb,keptA,kept,?_⟩
    classical
    intro z diff
    by_cases hit : ∃ k : Nat, k<2*h ∧ z=c.headB+Int.ofNat k
    · obtain ⟨k,cap,eq⟩ := hit
      rw [eq]
      exact writeGrant k cap
    · exact (diff (unwritten z (fun k kCap same => hit ⟨k,kCap,same⟩))).elim
  have boundMin (i : Nat) : min i (h-1)<h := by
    have u : min i (h-1)≤h-1 := Nat.min_le_right _ _
    omega
  have facts (t : Nat) (ht : t≤done) : scope (r t) ∧ (t<done → (r t).state≠5) := by
    by_cases early : t≤h
    · have frame := first t early
      have low := boundMin t
      refine ⟨cover (r t) _ _ low (by omega) frame.atA frame.atB frame.keepA frame.kept
        (fun z off => frame.exterior z (fun j hj => off j (by omega))),?_⟩
      intro _
      have mode := frame.mode
      rw [mode]
      by_cases atEnd : t=h
      · rw [ite_eq_left atEnd]
        decide
      · rw [ite_eq_right atEnd]
        decide
    by_cases between : t≤2*h+1
    · let u := t-(h+1)
      have time : t=h+1+u := by dsimp only [u]; omega
      have hu : u≤h := by omega
      have actual := (congrArg r time).trans (middle u hu)
      rw [actual]
      have aIndex : rulerBackOffset h u<h := by dsimp only [rulerBackOffset]; omega
      refine ⟨cover _ _ _ aIndex (by omega) rfl rfl normalFirst.keepA normalFirst.kept
        (fun z off => normalFirst.exterior z (fun j hj => off j (by omega))),?_⟩
      intro _
      by_cases atEnd : u=h
      · simp [atEnd]
      · simp [atEnd]
    by_cases later : t≤3*h+1
    · let u := t-(2*h+1)
      have time : t=2*h+1+u := by dsimp only [u]; omega
      have hu : u≤h := by omega
      have frame := second u hu
      have stay : r t=r (2*h+1+u) := congrArg r time
      rw [stay]
      have pa : (r (2*h+1+u)).headA=c.headA+Int.ofNat (min u (h-1)) := by
        have f := frame.atA
        rw [a2] at f
        exact f
      have pb : (r (2*h+1+u)).headB=c.headB+Int.ofNat (h+min u (h-1)) :=
        frame.atB.trans (chartB _)
      have ep (z : Int) (off : outside z) : (r (2*h+1+u)).tapeB z=c.tapeB z := by
        have away (j : Nat) (hj : j<u) : z≠C₂.headB+Int.ofNat j := by
          rw [chartB]
          exact off (h+j) (by omega)
        exact (frame.exterior z away).trans
          ((congrFun rawB2 z).trans (normalFirst.exterior z (fun j hj => off j (by omega))))
      have keep (z : Int) : D.keptB ((r (2*h+1+u)).tapeB z)=D.keptB (c.tapeB z) :=
        (frame.kept z).trans ((congrArg D.keptB (congrFun rawB2 z)).trans (normalFirst.kept z))
      have low := boundMin u
      refine ⟨cover _ _ _ low (by omega) pa pb (frame.keepA.trans rawA2) keep ep,?_⟩
      intro _
      rw [frame.mode]
      by_cases atEnd : u=h
      · rw [ite_eq_left atEnd]
        decide
      · rw [ite_eq_right atEnd]
        decide
    · let u := t-(3*h+1)
      have time : t=3*h+1+u := by dsimp only [u]; omega
      have hu : u≤2*h := by
        have timeBound : done=5*h+1 := rfl
        omega
      have actual := (congrArg r time).trans (back u hu)
      rw [actual]
      have iA : rulerBackOffset h u<h := by dsimp only [rulerBackOffset]; omega
      have iB : rulerBackOffset (2*h) u<2*h := by dsimp only [rulerBackOffset]; omega
      refine ⟨cover _ _ _ iA iB rfl rfl aFilled frameFilled image.2,?_⟩
      intro less
      have notEnd : u≠2*h := by
        have timeBound : done=5*h+1 := rfl
        omega
      simp [notEnd]
  have clock : done=3*h+1+2*h := by change 5*h+1=3*h+1+2*h; omega
  have finish : r done=⟨5,filled.tapeA,filled.tapeB,c.headA,c.headB⟩ := by
    have trace := (congrArg r clock).trans (back (2*h) (Nat.le_refl _))
    have za : rulerBackOffset h (2*h)=0 := by dsimp only [rulerBackOffset]; omega
    have zb : rulerBackOffset (2*h) (2*h)=0 := by dsimp only [rulerBackOffset]; omega
    simpa only [ite_eq_left (Eq.refl (2*h)),ite_true,za,zb,show Int.ofNat 0=0 from rfl,Int.add_zero] using trace
  refine ⟨fun t ht => (facts t ht).1,fun t ht => (facts t (Nat.le_of_lt ht)).2 ht,?_⟩
  rw [finish]
  refine ⟨rfl,rfl,rfl,⟨image.1,image.2⟩,?_⟩
  intro j hj
  change D.lowB (filled.tapeB (c.headB+Int.ofNat j))=decide (j=0) ∧
    D.highB (filled.tapeB (c.headB+Int.ofNat j))=decide (j+1=2*h)
  rw [image.1 j hj]
  exact ⟨D.outLow _ _ _,D.outHigh _ _ _⟩

end TwoTapes.Physical.Preparation
