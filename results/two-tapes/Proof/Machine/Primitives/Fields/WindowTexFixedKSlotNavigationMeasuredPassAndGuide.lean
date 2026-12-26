module
public import WindowTexFixedKSlotNavigationTable

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texSlotKNavEmbed {K a b : Nat} (q : Fin (K+1)) (live : q.val<K)
    (v : Configuration 2 a b) : Configuration (K+1) a b :=
  ⟨if v.state=1 then ⟨q.val+1,Nat.succ_lt_succ live⟩ else q,
    v.tapeA,v.tapeB,v.headA,v.headB⟩

/-- The fixed K-state pass bank executes the same physical one-pass run on
each actual pass-entry seed. Its first completed subpass selects the next
compiled state on the same tick. No changes to any tape coordinates occur
in the embedding. -/
theorem texSlotKNavEmbedMeasuredPass {K a b raw : Nat}
    (q : Fin (K+1)) (live : q.val<K)
    (put : Fin a → Bool → Bool → Fin a) (lo hi : Fin b → Bool)
    (oldWord : Fin a → Fin raw) (law : ∀ x p r, oldWord (put x p r)=oldWord x)
    (c : Configuration 2 a b) (m : Nat) (positive : 0<m) (start : c.state=0)
    (guide : ∀ i<m,
      let y := c.tapeB (signedRulerAddress c.headB (texSlotKNavDirection q.val) i)
      texSlotKNavBegin lo hi q.val y=decide (i=0) ∧
      texSlotKNavEnd lo hi q.val y=decide (i+1=m))
    (ownsA ownsB navA : Int → Prop)
    (leaseA : ∀ i≤(if q.val+1=K then m-1 else m), ownsA (c.headA+Int.ofNat i))
    (writes : ∀ i<m, navA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m, ownsB (signedRulerAddress c.headB (texSlotKNavDirection q.val) i)) :
    let one := texSlotNavPaintPassTable put (texSlotKNavBegin lo hi q.val)
      (texSlotKNavEnd lo hi q.val) (texSlotKNavDirection q.val)
      (decide (q.val=0)) (decide (q.val+1=K))
    let big := texSlotKNavTable K put lo hi
    (∀ t≤m, run big (texSlotKNavEmbed q live c) t=texSlotKNavEmbed q live (run one c t)) ∧
    (∀ t<m, (run big (texSlotKNavEmbed q live c) t).state=q) ∧
    (run big (texSlotKNavEmbed q live c) m).state=⟨q.val+1,Nat.succ_lt_succ live⟩ := by
  intro one big
  have aGrant : ∀ i≤(if decide (q.val+1=K) then m-1 else m), ownsA (c.headA+Int.ofNat i) := by
    simpa only [decide_eq_true_eq] using leaseA
  obtain ⟨early,done,_,_,_,_,_,_,_⟩ :=
    texSlotNavPaintMeasuredPass put oldWord law (texSlotKNavBegin lo hi q.val)
      (texSlotKNavEnd lo hi q.val) (texSlotKNavDirection q.val) (decide (q.val=0))
      (decide (q.val+1=K)) c m positive start guide ownsA ownsB navA aGrant writes leaseB
  have physical (t : Nat) (ht : t≤m) :
      run big (texSlotKNavEmbed q live c) t=texSlotKNavEmbed q live (run one c t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t<m := Nat.lt_of_succ_le ht
      let v := run one c t
      have ready : v.state=0 := early t lt
      have neq : v.state≠1 := by rw [ready]; decide
      have state : (texSlotKNavEmbed q live v).state=q := by
        change (if v.state=1 then _ else q)=q
        rw [ite_eq_right neq]
      change step big (run big (texSlotKNavEmbed q live c) t)=texSlotKNavEmbed q live (step one v)
      rw [ih (Nat.le_of_lt lt)]
      unfold step
      dsimp only
      rw [state]
      simp only [texSlotKNavEmbed]
      have row := texSlotKNavActiveRow K put lo hi q (v.tapeA v.headA) (v.tapeB v.headB) live
      rw [show big q (v.tapeA v.headA) (v.tapeB v.headB)=_ from row]
      rw [ready]
  refine ⟨physical,?_,?_⟩
  · intro t ht
    rw [physical t (Nat.le_of_lt ht)]
    change (if (run one c t).state=1 then _ else q)=q
    rw [early t ht]
    rfl
  · rw [physical m (Nat.le_refl _)]
    change (if (run one c m).state=1 then _ else q)=_
    rw [done]
    rfl

def texSlotKNavAnchor (low : Int) (m pass : Nat) : Int :=
  if pass%2=0 then low+Int.ofNat (m-1) else low

theorem texSlotKNavLeftAddress (low : Int) (m i : Nat) (inside : i<m) :
    signedRulerAddress (low+Int.ofNat (m-1)) .left i =
      low+Int.ofNat (m-1-i) := by
  have le : i≤m-1 := by omega
  have eq : Int.ofNat (m-1-i)=Int.ofNat (m-1)-Int.ofNat i := Int.ofNat_sub le
  change low+Int.ofNat (m-1)+((-1 : Int)*Int.ofNat i)=low+Int.ofNat (m-1-i)
  rw [eq]
  omega

theorem texSlotKNavRightAddress (low : Int) (i : Nat) :
    signedRulerAddress low .right i=low+Int.ofNat i := by
  change low+1*Int.ofNat i=low+Int.ofNat i
  rw [Int.one_mul]

theorem texSlotKNavNextAnchor (low : Int) (m pass : Nat) (positive : 0<m) :
    signedRulerAddress (texSlotKNavAnchor low m pass) (texSlotKNavDirection pass) (m-1)=
      texSlotKNavAnchor low m (pass+1) := by
  by_cases even : pass%2=0
  · have odd : ¬(pass+1)%2=0 := by omega
    rw [texSlotKNavAnchor,ite_eq_left even,texSlotKNavDirection,ite_eq_left even,
      texSlotKNavAnchor,ite_eq_right odd,texSlotKNavLeftAddress low m (m-1) (by omega)]
    rw [Nat.sub_self]
    exact Int.add_zero _
  · have next : (pass+1)%2=0 := by omega
    rw [texSlotKNavAnchor,ite_eq_right even,texSlotKNavDirection,ite_eq_right even,
      texSlotKNavAnchor,ite_eq_left next]
    exact texSlotKNavRightAddress low (m-1)

/-- The full protected B ruler supplies each alternating physical pass.
No separate reverse guide is seeded and no B coordinate is borrowed
from a different occurrence. -/
theorem texSlotKNavGuideFromProtectedRuler {b : Nat}
    (lo hi : Fin b → Bool) (tape : Int → Fin b) (low : Int) (m pass : Nat)
    (ruler : ∀ i<m, let x := tape (low+Int.ofNat i)
      lo x=decide (i=0) ∧ hi x=decide (i+1=m)) :
    ∀ i<m,
      let y := tape (signedRulerAddress (texSlotKNavAnchor low m pass) (texSlotKNavDirection pass) i)
      texSlotKNavBegin lo hi pass y=decide (i=0) ∧
      texSlotKNavEnd lo hi pass y=decide (i+1=m) := by
  intro i inside
  by_cases even : pass%2=0
  · have j : m-1-i<m := by omega
    have h := ruler (m-1-i) j
    have start : m-1-i+1=m ↔ i=0 := by omega
    have finish : m-1-i=0 ↔ i+1=m := by omega
    simp only [texSlotKNavAnchor,texSlotKNavDirection,texSlotKNavBegin,texSlotKNavEnd,even,ite_true,
      texSlotKNavLeftAddress low m i inside]
    exact ⟨by simpa only [start] using h.2,by simpa only [finish] using h.1⟩
  · simp only [texSlotKNavAnchor,texSlotKNavDirection,texSlotKNavBegin,texSlotKNavEnd,even,ite_false,
      texSlotKNavRightAddress]
    exact ruler i inside

end TwoTapes.Physical.Preparation
