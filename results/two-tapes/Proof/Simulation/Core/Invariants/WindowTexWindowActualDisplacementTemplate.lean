module
public import WindowTexWindowTemplateAdvance
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

structure TexWindowDisplacementTemplateLens (a raw : Nat) where
  pref : Fin a → Bool
  cap : Fin a → Bool
  keep : Fin a → Fin raw
  put : Fin a → Bool → Fin a
  exact : ∀ x v,pref (put x v)=v ∧ cap (put x v)=cap x ∧ keep (put x v)=keep x

/-- Walk toward the actually returned mark. Continue clearing the selected
template plane after reaching it, so no old bit survives anywhere in the
length-m template. Even at full width the final true row still moves B. -/
def texWindowDisplacementTemplateRows {a b raw : Nat}
    (F : TexWindowDisplacementTemplateLens a raw) (marked : Fin b → Bool)
    (reverse : Bool) : Table 3 a b :=
  fun q x y =>
    if q=2 then ⟨q,x,y,.stay,.stay⟩ else
      let move := decide (q=0) && !(marked y)
      ⟨if F.cap x then 2 else if move then 0 else 1,F.put x move,y,
        if F.cap x then .stay else .right,
        if move then texWindowTemplateBMotion reverse else .stay⟩

private def texWindowTemplatePaint {a raw : Nat}
    (F : TexWindowDisplacementTemplateLens a raw) (initial : Int → Fin a)
    (S : Int) (used : Nat) : Nat → Int → Fin a
  | 0 => initial
  | t+1 => overwrite (texWindowTemplatePaint F initial S used t) (S+Int.ofNat t)
      (F.put (initial (S+Int.ofNat t)) (decide (t<used)))

private theorem displacementTemplateFresh {a raw : Nat}
    (F : TexWindowDisplacementTemplateLens a raw) (initial : Int → Fin a)
    (S : Int) (used t : Nat) (z : Int)
    (outside : ∀ j<t,z≠S+Int.ofNat j) :
    texWindowTemplatePaint F initial S used t z=initial z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [texWindowTemplatePaint,overwrite,ite_eq_right (outside t (Nat.lt_succ_self t))]
    exact ih (fun j hj => outside j (Nat.lt_trans hj (Nat.lt_succ_self _)))

private theorem displacementTemplateWritten {a raw : Nat}
    (F : TexWindowDisplacementTemplateLens a raw) (initial : Int → Fin a)
    (S : Int) (used t j : Nat) (hj : j<t) :
    texWindowTemplatePaint F initial S used t (S+Int.ofNat j)=
      F.put (initial (S+Int.ofNat j)) (decide (j<used)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : j=t
    · subst j
      simp [texWindowTemplatePaint,overwrite]
    · have ne : S+Int.ofNat j≠S+Int.ofNat t := by
        change S+(j:Int)≠S+(t:Int)
        omega
      rw [texWindowTemplatePaint,overwrite,ite_eq_right ne]
      exact ih (by omega)

private theorem displacementWordEcho {b : Nat} (w : Int → Fin b) (z : Int) :
    overwrite w z (w z)=w := by
  funext p
  by_cases eq : p=z <;> simp [overwrite,eq]

theorem texWindowActuallyAuthorsObservedDisplacementTemplate {a b raw : Nat}
    (F : TexWindowDisplacementTemplateLens a raw) (marked : Fin b → Bool)
    (reverse : Bool) (seed : Configuration 3 a b) (S X : Int)
    (m used : Nat) (hp : 0<m) (fit : used≤m) (entry : seed.state=0)
    (atA : seed.headA=S) (atB : seed.headB=X)
    (endA : ∀ j<m,F.cap (seed.tapeA (S+Int.ofNat j))=decide (j+1=m))
    (actual : ∀ j≤used,marked (seed.tapeB (texWindowTemplateBAddress reverse X j))=decide (j=used))
    (ownsA ownsB writes : Int → Prop)
    (readA : ∀ j<m,ownsA (S+Int.ofNat j))
    (readB : ∀ j≤used,ownsB (texWindowTemplateBAddress reverse X j))
    (grant : ∀ j<m,writes (S+Int.ofNat j)) :
    let T := texWindowDisplacementTemplateRows F marked reverse
    let R := run T seed
    let o := R m
    o.state=2 ∧ (∀ j<m,(R j).state≠2) ∧
    o.headA=S+Int.ofNat (m-1) ∧ o.headB=texWindowTemplateBAddress reverse X used ∧
    o.tapeB=seed.tapeB ∧
    (∀ j<m,F.pref (o.tapeA (S+Int.ofNat j))=decide (j<used) ∧
      F.cap (o.tapeA (S+Int.ofNat j))=decide (j+1=m) ∧
      F.keep (o.tapeA (S+Int.ofNat j))=F.keep (seed.tapeA (S+Int.ofNat j))) ∧
    (∀ j≤m,ownsA (R j).headA ∧ ownsB (R j).headB) ∧
    ∀ z,o.tapeA z≠seed.tapeA z → writes z := by
  intro T R o
  let addr := texWindowTemplateBAddress reverse X
  let paint := texWindowTemplatePaint F seed.tapeA S used
  have advance (j : Nat) : addr j+(texWindowTemplateBMotion reverse).delta=addr (j+1) := by
    cases reverse <;> simp [addr,texWindowTemplateBAddress,texWindowTemplateBMotion,Motion.delta] <;> omega
  have frame (t : Nat) (ht : t≤m) :
      R t=⟨if t=m then 2 else if t≤used then 0 else 1,paint t,seed.tapeB,
        S+Int.ofNat (min t (m-1)),addr (min t used)⟩ := by
    induction t with
    | zero =>
      simp only [ite_eq_right (Nat.ne_of_lt hp),ite_eq_left (Nat.zero_le used),Nat.zero_min]
      change seed=⟨0,seed.tapeA,seed.tapeB,S+Int.ofNat 0,addr 0⟩
      have b0 : addr 0=X := by cases reverse <;> simp [addr,texWindowTemplateBAddress]
      have zero : Int.ofNat 0=0 := rfl
      rw [b0,zero,Int.add_zero]
      cases seed
      simp only at entry atA atB
      subst_vars
      rfl
    | succ t ih =>
      have lt : t<m := by omega
      have tm : min t (m-1)=t := Nat.min_eq_left (by omega)
      have earlier := ih (Nat.le_of_lt lt)
      rw [ite_eq_right (Nat.ne_of_lt lt),tm] at earlier
      have unfixed : paint t (S+Int.ofNat t)=seed.tapeA (S+Int.ofNat t) := by
        apply displacementTemplateFresh
        intro j hj eq
        change S+(t:Int)=S+(j:Int) at eq
        omega
      have cap := endA t lt
      have seen := actual (min t used) (Nat.min_le_right _ _)
      have move :
          (decide ((if t≤used then (0 : Fin 3) else 1)=0) && !(marked (seed.tapeB (addr (min t used)))))=
            decide (t<used) := by
        rw [show marked (seed.tapeB (addr (min t used)))=decide (min t used=used) from seen]
        by_cases small : t<used
        · have live : t≤used := Nat.le_of_lt small
          simp [small,live,Nat.ne_of_lt small]
        · have done : used≤t := by omega
          simp [small,Nat.min_eq_right done]
      have ncontrol :
          (if t+1=m then (2 : Fin 3) else if t<used then 0 else 1)=
            (if t+1=m then 2 else if t+1≤used then 0 else 1) := by
        by_cases endNow : t+1=m
        · simp only [ite_eq_left endNow]
        · simp only [ite_eq_right endNow]
          by_cases walking : t<used
          · have next : t+1≤used := by omega
            rw [ite_eq_left walking,ite_eq_left next]
          · have next : ¬t+1≤used := by omega
            rw [ite_eq_right walking,ite_eq_right next]
      have aNext :
          S+Int.ofNat t+(if t+1=m then Motion.stay else .right).delta=
            S+Int.ofNat (min (t+1) (m-1)) := by
        by_cases fin : t+1=m
        · have eq : min (t+1) (m-1)=t := by omega
          rw [ite_eq_left fin]
          change S+Int.ofNat t+0=S+Int.ofNat (min (t+1) (m-1))
          rw [eq,Int.add_zero]
        · have eq : min (t+1) (m-1)=t+1 := by omega
          have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_add _ _
          rw [ite_eq_right fin]
          change S+Int.ofNat t+1=S+Int.ofNat (min (t+1) (m-1))
          rw [eq,cast,Int.add_assoc]
      have bNext : addr (min t used)+(if t<used then texWindowTemplateBMotion reverse else .stay).delta=
          addr (min (t+1) used) := by
        by_cases live : t<used
        · rw [ite_eq_left live,Nat.min_eq_left (Nat.le_of_lt live),Nat.min_eq_left (by omega : t+1≤used)]
          exact advance t
        · have ud : used≤t := by omega
          simp [live,Nat.min_eq_right ud,Nat.min_eq_right (by omega : used≤t+1),Motion.delta]
      change step T (R t)=_
      rw [earlier]
      unfold step T texWindowDisplacementTemplateRows
      dsimp only
      have never : (if t≤used then (0 : Fin 3) else 1)≠2 := by
        by_cases h : t≤used <;> simp [h]
      rw [ite_eq_right never]
      simp only [unfixed,cap,move,displacementWordEcho,decide_eq_true_eq]
      simp only [aNext,bNext,ncontrol,paint,texWindowTemplatePaint]
  have final : o=⟨2,paint m,seed.tapeB,S+Int.ofNat (m-1),addr used⟩ := by
    have view := frame m (Nat.le_refl _)
    rw [ite_eq_left (show m=m from rfl),Nat.min_eq_right (Nat.sub_le _ _),Nat.min_eq_right fit] at view
    exact view
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [final]
  · intro t ht
    rw [frame t (Nat.le_of_lt ht),ite_eq_right (Nat.ne_of_lt ht)]
    by_cases h : t≤used <;> simp [h]
  · rw [final]
  · rw [final]
  · rw [final]
  · intro j hj
    rw [final]
    change F.pref (paint m (S+Int.ofNat j))=decide (j<used) ∧
      F.cap (paint m (S+Int.ofNat j))=decide (j+1=m) ∧
      F.keep (paint m (S+Int.ofNat j))=F.keep (seed.tapeA (S+Int.ofNat j))
    have word : paint m (S+Int.ofNat j)=
        F.put (seed.tapeA (S+Int.ofNat j)) (decide (j<used)) :=
      displacementTemplateWritten F seed.tapeA S used m j hj
    rw [word]
    have f := F.exact (seed.tapeA (S+Int.ofNat j)) (decide (j<used))
    exact ⟨f.1,f.2.1.trans (endA j hj),f.2.2⟩
  · intro t ht
    rw [frame t ht]
    exact ⟨readA _ (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)),
      readB _ (Nat.min_le_right _ _)⟩
  · intro z changed
    by_cases on : ∃ j<m,z=S+Int.ofNat j
    · obtain ⟨j,hj,eq⟩ := on
      exact eq.symm ▸ grant j hj
    · have no : ∀ j<m,z≠S+Int.ofNat j := fun j hj eq => on ⟨j,hj,eq⟩
      exact (changed (by rw [final]; exact displacementTemplateFresh F seed.tapeA S used m z no)).elim

end TwoTapes.Physical.Preparation
