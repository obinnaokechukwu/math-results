module
public import TwoTapes.Physical
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Modes 0/1/2 seek both, seek returned, seek entering. Modes 3/4/5 are
actual zero, positive and negative results. A remains parked. -/
def texWindowFirstChildMarkOrderRows {a b : Nat}
    (enter returned : Fin b → Bool) : Table 6 a b :=
  fun q x y =>
    if q=0 then
      if enter y then
        if returned y then ⟨3,x,y,.stay,.stay⟩ else ⟨1,x,y,.stay,.right⟩
      else if returned y then ⟨2,x,y,.stay,.right⟩ else ⟨0,x,y,.stay,.right⟩
    else if q=1 then
      if returned y then ⟨4,x,y,.stay,.stay⟩ else ⟨1,x,y,.stay,.right⟩
    else if q=2 then
      if enter y then ⟨5,x,y,.stay,.stay⟩ else ⟨2,x,y,.stay,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

def texWindowFirstChildMarkOrderCode (p q : Nat) : Fin 6 :=
  if p=q then 3 else if p<q then 4 else 5

private theorem firstMarkOrderEcho {r : Nat} (w : Int → Fin r) (z : Int) :
    overwrite w z (w z)=w := by
  funext i
  by_cases same : i=z <;> simp [overwrite,same]

/-- Starting from the actually authored low of the protected stationary
alignment window, read the entering anchor and the actual returned mark,
leaving B at the rightmost mark. The ghost coordinates appear only in the
measured statement, never as data supplied to the installed controller. -/
theorem texWindowActuallyScansFirstChildMarkOrder {a b : Nat}
    (enter returned : Fin b → Bool) (seed : Configuration 6 a b)
    (S : Int) (p q : Nat) (entry : seed.state=0) (atLow : seed.headB=S)
    (chart : ∀ j≤max p q,
      let y := seed.tapeB (S+Int.ofNat j)
      enter y=decide (j=p) ∧ returned y=decide (j=q))
    (ownsA ownsB : Int → Prop) (aRead : ownsA seed.headA)
    (bRead : ∀ j≤max p q,ownsB (S+Int.ofNat j)) :
    let T := texWindowFirstChildMarkOrderRows enter returned
    let R := run T seed
    let d := max p q+1
    let out := R d
    out=⟨texWindowFirstChildMarkOrderCode p q,seed.tapeA,seed.tapeB,seed.headA,
      S+Int.ofNat (max p q)⟩ ∧
    (∀ t<d,(R t).state.val<3) ∧
    ∀ t≤d,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro T R d out
  let n := max p q
  let code := texWindowFirstChildMarkOrderCode p q
  let pre := fun t : Nat => (if p<t then 1 else if q<t then 2 else 0 : Fin 6)
  have frame (t : Nat) (cap : t≤d) :
      R t=⟨if t=d then code else pre t,seed.tapeA,seed.tapeB,seed.headA,
        S+Int.ofNat (min t n)⟩ := by
    induction t with
    | zero =>
      have nd : (0:Nat)≠d := by dsimp [d]; omega
      have atZero : pre 0=0 := by simp [pre]
      simp only [ite_eq_right nd,atZero,Nat.zero_min]
      change seed=⟨0,seed.tapeA,seed.tapeB,seed.headA,S+Int.ofNat 0⟩
      have z : Int.ofNat 0=0 := rfl
      rw [z,Int.add_zero]
      cases seed
      simp only at entry atLow
      subst_vars
      rfl
    | succ t ih =>
      have le : t≤n := by dsimp [d,n] at *; omega
      have nd : t≠d := by dsimp [d,n] at *; omega
      have earlier := ih (by omega : t≤d)
      rw [ite_eq_right nd,Nat.min_eq_left le] at earlier
      have marks := chart t le
      let ca := seed.tapeA seed.headA
      let cb := seed.tapeB (S+Int.ofNat t)
      let ns := if t+1=d then code else pre (t+1)
      let move := if t+1=d then Motion.stay else .right
      have row : T (pre t) ca cb=⟨ns,ca,cb,.stay,move⟩ := by
        have rightmost : t=n ↔ t+1=d := by dsimp [n,d]; omega
        have ppn : n=p ∨ n=q := by
          dsimp [n]
          by_cases h : p≤q
          · exact Or.inr (Nat.max_eq_right h)
          · exact Or.inl (Nat.max_eq_left (by omega))
        have e : enter cb=decide (t=p) := marks.1
        have r : returned cb=decide (t=q) := marks.2
        have ey (h : t=p) : enter cb=true := e.trans (decide_eq_true h)
        have en (h : t≠p) : ¬enter cb=true := fun impossible =>
          (by decide : (false : Bool)≠true) ((e.trans (decide_eq_false h)).symm.trans impossible)
        have ry (h : t=q) : returned cb=true := r.trans (decide_eq_true h)
        have rn (h : t≠q) : ¬returned cb=true := fun impossible =>
          (by decide : (false : Bool)≠true) ((r.trans (decide_eq_false h)).symm.trans impossible)
        have pre1 (u : Nat) (h : p<u) : pre u=1 := ite_eq_left h
        have pre2 (u : Nat) (h : ¬p<u) (hr : q<u) : pre u=2 := by
          simp only [pre,ite_eq_right h,ite_eq_left hr]
        have pre0 (u : Nat) (h : ¬p<u) (hr : ¬q<u) : pre u=0 := by
          simp only [pre,ite_eq_right h,ite_eq_right hr]
        have raw0 : T 0 ca cb=
            (if enter cb then
                if returned cb then ⟨3,ca,cb,.stay,.stay⟩ else ⟨1,ca,cb,.stay,.right⟩
              else if returned cb then ⟨2,ca,cb,.stay,.right⟩ else ⟨0,ca,cb,.stay,.right⟩) := rfl
        have raw1 : T 1 ca cb=
            (if returned cb then ⟨4,ca,cb,.stay,.stay⟩ else ⟨1,ca,cb,.stay,.right⟩) := rfl
        have raw2 : T 2 ca cb=
            (if enter cb then ⟨5,ca,cb,.stay,.stay⟩ else ⟨2,ca,cb,.stay,.right⟩) := rfl
        have stop (z : Fin 6) (fin : t+1=d) (zCode : code=z) :
            ns=z ∧ move=.stay := by
          exact ⟨(ite_eq_left fin).trans zCode,ite_eq_left fin⟩
        have go (z : Fin 6) (fin : t+1≠d) (zCode : pre (t+1)=z) :
            ns=z ∧ move=.right := by
          exact ⟨(ite_eq_right fin).trans zCode,ite_eq_right fin⟩
        by_cases eBefore : p<t
        · rw [pre1 t eBefore,raw1]
          by_cases eq : t=q
          · have fin : t+1=d := rightmost.mp (by rcases ppn with hx|hx <;> omega)
            have lt : p<q := by omega
            have cz : code=4 := by
              simp only [code,texWindowFirstChildMarkOrderCode,ite_eq_right (Nat.ne_of_lt lt),ite_eq_left lt]
            obtain ⟨state,motion⟩ := stop 4 fin cz
            rw [ite_eq_left (ry eq),state,motion]
          · have fin : t+1≠d := by intro z; have h := rightmost.mpr z; rcases ppn with hx|hx <;> omega
            obtain ⟨state,motion⟩ := go 1 fin (pre1 _ (by omega))
            rw [ite_eq_right (rn eq),state,motion]
        · by_cases rBefore : q<t
          · rw [pre2 t eBefore rBefore,raw2]
            by_cases eq : t=p
            · have fin : t+1=d := rightmost.mp (by rcases ppn with hx|hx <;> omega)
              have ne : p≠q := by omega
              have notLt : ¬p<q := by omega
              have cz : code=5 := by simp only [code,texWindowFirstChildMarkOrderCode,ite_eq_right ne,ite_eq_right notLt]
              obtain ⟨state,motion⟩ := stop 5 fin cz
              rw [ite_eq_left (ey eq),state,motion]
            · have fin : t+1≠d := by intro z; have h := rightmost.mpr z; rcases ppn with hx|hx <;> omega
              obtain ⟨state,motion⟩ := go 2 fin (pre2 _ (by omega) (by omega))
              rw [ite_eq_right (en eq),state,motion]
          · rw [pre0 t eBefore rBefore,raw0]
            by_cases eqE : t=p
            · rw [ite_eq_left (ey eqE)]
              by_cases eqR : t=q
              · have fin : t+1=d := rightmost.mp (by rcases ppn with hx|hx <;> omega)
                have cz : code=3 := by simp only [code,texWindowFirstChildMarkOrderCode,ite_eq_left (by omega : p=q)]
                obtain ⟨state,motion⟩ := stop 3 fin cz
                rw [ite_eq_left (ry eqR),state,motion]
              · have fin : t+1≠d := by intro z; have h := rightmost.mpr z; rcases ppn with hx|hx <;> omega
                obtain ⟨state,motion⟩ := go 1 fin (pre1 _ (by omega))
                rw [ite_eq_right (rn eqR),state,motion]
            · rw [ite_eq_right (en eqE)]
              by_cases eqR : t=q
              · have fin : t+1≠d := by intro z; have h := rightmost.mpr z; rcases ppn with hx|hx <;> omega
                obtain ⟨state,motion⟩ := go 2 fin (pre2 _ (by omega) (by omega))
                rw [ite_eq_left (ry eqR),state,motion]
              · have fin : t+1≠d := by intro z; have h := rightmost.mpr z; rcases ppn with hx|hx <;> omega
                obtain ⟨state,motion⟩ := go 0 fin (pre0 _ (by omega) (by omega))
                rw [ite_eq_right (rn eqR),state,motion]
      change step T (R t)=_
      rw [earlier]
      unfold step
      rw [row]
      change (⟨ns,overwrite seed.tapeA seed.headA (seed.tapeA seed.headA),
        overwrite seed.tapeB (S+Int.ofNat t) (seed.tapeB (S+Int.ofNat t)),
        seed.headA+0,S+Int.ofNat t+move.delta⟩ : Configuration 6 a b)=_
      rw [firstMarkOrderEcho,firstMarkOrderEcho]
      have addr : S+Int.ofNat t+move.delta=S+Int.ofNat (min (t+1) n) := by
        by_cases eq : t+1=d
        · have h : min (t+1) n=t := by dsimp [d,n] at *; omega
          have motion : move=Motion.stay := ite_eq_left eq
          rw [motion]
          change S+Int.ofNat t+0=S+Int.ofNat (min (t+1) n)
          rw [Int.add_zero,h]
        · have h : min (t+1) n=t+1 := by dsimp [d,n] at *; omega
          have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_add _ _
          have motion : move=Motion.right := ite_eq_right eq
          rw [motion]
          change S+Int.ofNat t+1=S+Int.ofNat (min (t+1) n)
          rw [h,cast,Int.add_assoc]
      change (⟨ns,seed.tapeA,seed.tapeB,seed.headA+0,S+Int.ofNat t+move.delta⟩ :
        Configuration 6 a b)=_
      rw [Int.add_zero,addr]
  have terminal := frame d (Nat.le_refl _)
  have nd : min d n=n := by dsimp [d,n]; omega
  rw [ite_eq_left (show d=d from rfl),nd] at terminal
  refine ⟨terminal,?_,?_⟩
  · intro t ht
    rw [frame t (Nat.le_of_lt ht),ite_eq_right (Nat.ne_of_lt ht)]
    change (pre t).val<3
    unfold pre
    split
    · decide
    · split <;> decide
  · intro t ht
    rw [frame t ht]
    exact ⟨aRead,bRead _ (Nat.min_le_right _ _)⟩

end TwoTapes.Physical.Preparation
