module
public import WindowTexOriginalArithmeticWidthStageRows
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Cell images of the actual paid A-side writes; they are used only
to state the run invariant, not as a seed or extra tape operation. -/
def texOriginalWidthStagePaint {a : Nat} (ha : 0<a)
    (init : Int → Fin (UnitRulerB a)) (A : Int) (u : Nat) :
    Nat → (Int → Fin (UnitRulerB a))
  | 0 => init
  | i+1 => overwrite (texOriginalWidthStagePaint ha init A u i)
      (unaryCountAddress A i)
      (texOriginalWidthStagePut ha (init (unaryCountAddress A i))
        (decide (i=0)) (decide (i+1=u)))

private theorem stageAddressInjective (A : Int) {i j : Nat}
    (eq : unaryCountAddress A i=unaryCountAddress A j) : i=j := by
  exact Int.ofNat_inj.mp (Int.add_left_cancel eq)

private theorem stageAddressZero (A : Int) : unaryCountAddress A 0=A := by
  change A+(0 : Int)=A
  exact Int.add_zero _

private theorem stageAddressStep (A : Int) (i : Nat) :
    unaryCountAddress A (i+1)=unaryCountAddress A i+1 := by
  have cast : Int.ofNat (i+1)=Int.ofNat i+(1 : Int) := Int.natCast_add i 1
  change A+Int.ofNat (i+1)=A+Int.ofNat i+1
  rw [cast,Int.add_assoc]

private theorem stageEcho {a : Nat} (t : Int → Fin a) (z : Int) :
    overwrite t z (t z)=t := by
  funext p
  by_cases here : p=z
  · subst p
    simp only [overwrite,ite_true]
  · simp only [overwrite,ite_eq_right here]

private theorem stageBeforeWrite {a : Nat} (ha : 0<a)
    (init : Int → Fin (UnitRulerB a)) (A : Int) (u n i : Nat) (unwritten : n≤i) :
    texOriginalWidthStagePaint ha init A u n (unaryCountAddress A i)=init (unaryCountAddress A i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have separate : unaryCountAddress A i≠unaryCountAddress A n :=
      fun eq => (show i≠n by omega) (stageAddressInjective A eq)
    rw [texOriginalWidthStagePaint]
    simp only [overwrite,ite_eq_right separate]
    exact ih (Nat.le_of_succ_le unwritten)

private theorem stageAfterWrite {a : Nat} (ha : 0<a)
    (init : Int → Fin (UnitRulerB a)) (A : Int) (u n i : Nat) (written : i<n) :
    texOriginalWidthStagePaint ha init A u n (unaryCountAddress A i)=
      texOriginalWidthStagePut ha (init (unaryCountAddress A i))
        (decide (i=0)) (decide (i+1=u)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases same : i=n
    · subst i
      rw [texOriginalWidthStagePaint]
      simp only [overwrite,ite_true]
    · have separate : unaryCountAddress A i≠unaryCountAddress A n :=
        fun eq => same (stageAddressInjective A eq)
      rw [texOriginalWidthStagePaint]
      simp only [overwrite,ite_eq_right separate]
      exact ih (by omega)

private theorem stageOutside {a : Nat} (ha : 0<a)
    (init : Int → Fin (UnitRulerB a)) (A : Int) (u n : Nat) (z : Int)
    (off : ∀ i<n, z≠unaryCountAddress A i) :
    texOriginalWidthStagePaint ha init A u n z=init z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [texOriginalWidthStagePaint]
    simp only [overwrite,ite_eq_right (off n (Nat.lt_succ_self n))]
    exact ih (fun i inside => off i (Nat.lt_succ_of_lt inside))

/-- A single scan pays exactly the original unary header length. It
reaches the actual A and B right endpoints, produces exactly u=s-e
leased A staging cells in original clock order, and never writes B.
Only the new A tag differs; old A symbols and all offstage whole
words are unchanged. The short first boundary is read from the
actual positive trimmed extent, not a parameter in the controller. -/
theorem texOriginalWidthStageActualScan {a b pa pb tag : Nat}
    (ha : 0<a) {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := tag) U)
    (s e : Nat) (positive : 0<e) (strict : e<s)
    (c : Configuration 4 (UnitRulerB a) b) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s)
    (short : literalShortExtent S c.headB c.tapeB e)
    (ownsA ownsB stage : Int → Prop)
    (read : ∀ i<s, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<s-e, ownsA (unaryCountAddress c.headA i) ∧ stage (unaryCountAddress c.headA i)) :
    let u := s-e
    let R := run (texOriginalWidthStageTable ha S) c
    let out := R s
    out.state=3 ∧ out.headA=unaryCountAddress c.headA (u-1) ∧
    out.headB=unaryCountAddress c.headB (s-1) ∧
    (∀ t≤s, ownsA (R t).headA ∧ ownsB (R t).headB ∧ (R t).tapeB=c.tapeB) ∧
    (∀ i<u, let z := unaryCountAddress c.headA i
      (R (e+i)).headA=z ∧ stage z ∧
      rulerLowBit (unitRulerBits (out.tapeA z))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (out.tapeA z))=decide (i+1=u)) ∧
    (∀ z, unitRulerOld ha (out.tapeA z)=unitRulerOld ha (c.tapeA z)) ∧
    (∀ z, (∀ i<u, z≠unaryCountAddress c.headA i) → out.tapeA z=c.tapeA z) := by
  intro u R out
  let T := texOriginalWidthStageTable ha S
  let A := unaryCountAddress c.headA
  let B := unaryCountAddress c.headB
  let paint := texOriginalWidthStagePaint ha c.tapeA c.headA u
  have uPos : 0<u := by dsimp [u]; omega
  have clock : e+u=s := by dsimp [u]; omega
  have seek (i : Nat) (inSeek : i<e) :
      R i=⟨0,c.tapeA,c.tapeB,c.headA,B i⟩ := by
    induction i with
    | zero =>
      change c=⟨0,c.tapeA,c.tapeB,c.headA,B 0⟩
      rw [show B 0=c.headB from stageAddressZero c.headB]
      exact congrArg (fun q : Fin 4 =>
        (⟨q,c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration 4 (UnitRulerB a) b)) entry
    | succ i ih =>
      have earlier : i<e := by omega
      have last : S.last (c.tapeB (B i))=false :=
        (short i earlier).2.2.trans (decide_eq_false_iff_not.mpr (by omega))
      have row : T 0 (c.tapeA c.headA) (c.tapeB (B i))=
          ⟨0,c.tapeA c.headA,c.tapeB (B i),.stay,.right⟩ := by
        unfold T
        rw [texOriginalWidthStageSeekRow,last]
        rfl
      change step T (R i)=_
      rw [ih earlier]
      unfold step
      dsimp only
      rw [row,stageEcho,stageEcho,show B (i+1)=B i+1 from stageAddressStep c.headB i]
      simp only [Motion.delta,Int.add_zero]
  have copyStart : R e=⟨1,paint 0,c.tapeB,A 0,B e⟩ := by
    have pos : e-1<e := by omega
    have endClock : e-1+1=e := by omega
    have last : S.last (c.tapeB (B (e-1)))=true :=
      (short (e-1) pos).2.2.trans (decide_eq_true endClock)
    have row : T 0 (c.tapeA c.headA) (c.tapeB (B (e-1)))=
        ⟨1,c.tapeA c.headA,c.tapeB (B (e-1)),.stay,.right⟩ := by
      unfold T
      rw [texOriginalWidthStageSeekRow,last]
      rfl
    rw [← endClock]
    change step T (R (e-1))=⟨1,paint 0,c.tapeB,A 0,B (e-1+1)⟩
    rw [seek (e-1) pos]
    unfold step
    dsimp only
    rw [row,stageEcho,stageEcho,show A 0=c.headA from stageAddressZero c.headA,
      show B (e-1+1)=B (e-1)+1 from stageAddressStep c.headB (e-1)]
    simp only [Motion.delta,Int.add_zero]
    rfl
  let bank := fun i : Nat => if i=0 then (1 : Fin 4) else 2
  have active (i : Nat) : bank i=1 ∨ bank i=2 := by
    by_cases lo : i=0
    · exact Or.inl (ite_eq_left lo)
    · exact Or.inr (ite_eq_right lo)
  have bit (i : Nat) : decide (bank i=1)=decide (i=0) := by
    by_cases lo : i=0
    · exact (decide_eq_true (show bank i=1 from ite_eq_left lo)).trans
        (decide_eq_true lo).symm
    · rw [show bank i=2 from ite_eq_right lo]
      exact (by decide : decide ((2 : Fin 4)=1)=false).trans (by
        symm
        exact decide_eq_false_iff_not.mpr lo)
  have copy (i : Nat) (inside : i<u) : R (e+i)=⟨bank i,paint i,c.tapeB,A i,B (e+i)⟩ := by
    induction i with
    | zero => exact copyStart
    | succ i ih =>
      have earlier : i<u := by omega
      have inHeader : e+i<s := by omega
      have notLast : e+i+1≠s := by omega
      have notHigh : i+1≠u := by omega
      have more : U.last (U.keepB (c.tapeB (B (e+i))))=false :=
        (header (e+i) inHeader).2.2.trans (decide_eq_false_iff_not.mpr notLast)
      have fresh := stageBeforeWrite ha c.tapeA c.headA u i i (Nat.le_refl _)
      have row : T (bank i) (paint i (A i)) (c.tapeB (B (e+i)))=
          ⟨2,texOriginalWidthStagePut ha (c.tapeA (A i)) (decide (i=0)) (decide (i+1=u)),
           c.tapeB (B (e+i)),.right,.right⟩ := by
        unfold T
        have shape := texOriginalWidthStageCopyRow ha S _ (active i) (paint i (A i)) (c.tapeB (B (e+i)))
        dsimp only at shape
        rw [shape,bit,more]
        rw [show paint i (A i)=c.tapeA (A i) from fresh]
        rw [show decide (i+1=u)=false from decide_eq_false_iff_not.mpr notHigh]
        rfl
      change step T (R (e+i))=⟨bank (i+1),paint (i+1),c.tapeB,A (i+1),B (e+(i+1))⟩
      rw [ih earlier]
      unfold step
      dsimp only
      rw [row,stageEcho,show bank (i+1)=2 from ite_eq_right (by omega),
        show A (i+1)=A i+1 from stageAddressStep c.headA i,
        show B (e+(i+1))=B (e+i)+1 from stageAddressStep c.headB (e+i)]
      rfl
  let j := u-1
  have ju : j<u := by dsimp [j]; omega
  have endA : j+1=u := by dsimp [j]; omega
  have endB : e+j=s-1 := by omega
  have endClock : e+j+1=s := by omega
  have full : out=⟨3,paint u,c.tapeB,A (u-1),B (s-1)⟩ := by
    have last : U.last (U.keepB (c.tapeB (B (e+j))))=true :=
      (header (e+j) (by omega)).2.2.trans (decide_eq_true endClock)
    have fresh := stageBeforeWrite ha c.tapeA c.headA u j j (Nat.le_refl _)
    have row : T (bank j) (paint j (A j)) (c.tapeB (B (e+j)))=
        ⟨3,texOriginalWidthStagePut ha (c.tapeA (A j)) (decide (j=0)) (decide (j+1=u)),
         c.tapeB (B (e+j)),.stay,.stay⟩ := by
      unfold T
      have shape := texOriginalWidthStageCopyRow ha S _ (active j) (paint j (A j)) (c.tapeB (B (e+j)))
      dsimp only at shape
      rw [shape,bit,last]
      rw [show paint j (A j)=c.tapeA (A j) from fresh,decide_eq_true endA]
      simp only [ite_true]
    have payLast : out=step T (R (e+j)) := by
      change R s=R (e+j+1)
      rw [endClock]
    rw [payLast,copy j ju]
    unfold step
    dsimp only
    rw [row]
    dsimp only
    rw [stageEcho]
    simp only [Motion.delta,Int.add_zero]
    have paintNext : overwrite (paint j) (A j)
        (texOriginalWidthStagePut ha (c.tapeA (A j)) (decide (j=0)) (decide (j+1=u)))=
        paint (j+1) := rfl
    rw [paintNext,endA,endB]
  refine ⟨congrArg (fun x => x.state) full,congrArg (fun x => x.headA) full,
    congrArg (fun x => x.headB) full,?_,?_,?_,?_⟩
  · intro t paid
    by_cases final : t=s
    · subst t
      change ownsA out.headA ∧ ownsB out.headB ∧ out.tapeB=c.tapeB
      rw [full]
      exact ⟨(write (u-1) (by omega)).1,read (s-1) (by omega),rfl⟩
    · by_cases early : t<e
      · rw [seek t early]
        exact ⟨stageAddressZero c.headA ▸ (write 0 uPos).1,read t (by omega),rfl⟩
      · let i := t-e
        have count : i<u := by dsimp [i]; omega
        have time : t=e+i := by dsimp [i]; omega
        rw [time,copy i count]
        exact ⟨(write i count).1,read (e+i) (by omega),rfl⟩
  · intro i inside z
    change (R (e+i)).headA=A i ∧ stage (A i) ∧
      rulerLowBit (unitRulerBits (out.tapeA (A i)))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (out.tapeA (A i)))=decide (i+1=u)
    rw [copy i inside,full]
    change A i=A i ∧ stage (A i) ∧ rulerLowBit (unitRulerBits (paint u (A i)))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (paint u (A i)))=decide (i+1=u)
    have new := stageAfterWrite ha c.tapeA c.headA u u i inside
    rw [show paint u (A i)=_ from new]
    have bits := texOriginalWidthStagePutFields ha (c.tapeA (A i))
      (decide (i=0)) (decide (i+1=u))
    exact ⟨rfl,(write i inside).2,bits.2.1,bits.2.2⟩
  · intro z
    rw [full]
    change unitRulerOld ha (paint u z)=unitRulerOld ha (c.tapeA z)
    classical
    by_cases there : ∃ i<u, z=A i
    · obtain ⟨i,inside,rfl⟩ := there
      rw [show paint u (A i)=_ from stageAfterWrite ha c.tapeA c.headA u u i inside]
      exact (texOriginalWidthStagePutFields ha _ _ _).1
    · rw [show paint u z=c.tapeA z from stageOutside ha c.tapeA c.headA u u z
        (fun i inside found => there ⟨i,inside,found⟩)]
  · intro z outside
    rw [full]
    exact stageOutside ha c.tapeA c.headA u u z outside

end TwoTapes.Physical.Preparation
