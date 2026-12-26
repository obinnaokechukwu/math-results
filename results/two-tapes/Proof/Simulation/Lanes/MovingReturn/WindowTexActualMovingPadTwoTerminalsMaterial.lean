module
public import TwoTapes.Physical
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texActualMovingMappedBankReplayMaterial {n q a b : Nat}
    (raw : Table n a b) (T : Table q a b) (mode : Fin n→Fin q)
    (live : Fin n→Prop)
    (rows : ∀ i,live i→∀ x y,let u:=raw i x y
      T (mode i) x y=⟨mode u.state,u.writeA,u.writeB,u.moveA,u.moveB⟩)
    (c : Configuration n a b) (paid : Nat) (early : ∀ t<paid,live (run raw c t).state) :
    let embed := fun v : Configuration n a b=>
      (⟨mode v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration q a b)
    ∀ t≤paid,run T (embed c) t=embed (run raw c t) := by
  intro embed t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have before : t<paid := by omega
    change step T (run T (embed c) t)=_
    rw [ih before.le]
    let x:=run raw c t
    change step T (embed x)=embed (step raw x)
    unfold step embed
    dsimp only
    rw [rows x.state (early t before)]


/-- A fixed control-space padding, not a physical word recast.
All live rows retain their actual index. The two reached terminal
names are embedded into two distinct ambient controls, reserved
once above every live local index. Each lane may have a different
number of sign-reader walk modes, yet the same ambient terminal
predicate. No paid row is added. -/
def texOriginalPadTwoMode {n N : Nat} (bound : n+2≤N)
    (P Q : Fin n) (i : Fin n) : Fin N :=
  if i=P then ⟨N-2,by omega⟩ else if i=Q then ⟨N-1,by omega⟩ else ⟨i.val,by omega⟩

theorem texOriginalPadTwoModeInjective {n N : Nat} (bound : n+2≤N)
    (P Q : Fin n) (different : P≠Q) :
    Function.Injective (texOriginalPadTwoMode bound P Q) := by
  intro i j eq
  have v := congrArg Fin.val eq
  have pVal : (texOriginalPadTwoMode bound P Q P).val=N-2 := by
    simp [texOriginalPadTwoMode]
  have qVal : (texOriginalPadTwoMode bound P Q Q).val=N-1 := by
    simp [texOriginalPadTwoMode,Ne.symm different]
  have liveVal (u : Fin n) (up : u≠P) (uq : u≠Q) :
      (texOriginalPadTwoMode bound P Q u).val=u.val := by
    simp [texOriginalPadTwoMode,up,uq]
  by_cases ip : i=P
  · subst i
    by_cases jp : j=P
    · exact jp.symm
    · by_cases jq : j=Q
      · subst j
        rw [pVal,qVal] at v
        omega
      · have lim:=j.isLt
        rw [pVal,liveVal j jp jq] at v
        omega
  · by_cases iq : i=Q
    · subst i
      by_cases jp : j=P
      · subst j
        rw [qVal,pVal] at v
        omega
      · by_cases jq : j=Q
        · exact jq.symm
        · have lim:=j.isLt
          rw [qVal,liveVal j jp jq] at v
          omega
    · by_cases jp : j=P
      · subst j
        have lim:=i.isLt
        rw [liveVal i ip iq,pVal] at v
        omega
      · by_cases jq : j=Q
        · subst j
          have lim:=i.isLt
          rw [liveVal i ip iq,qVal] at v
          omega
        · exact Fin.ext ((liveVal i ip iq).symm.trans (v.trans (liveVal j jp jq)))

def texOriginalPadTwoTable {n N a b : Nat} (bound : n+2≤N)
    (P Q : Fin n) (raw : Table n a b) : Table N a b := fun i x y=>
  if h : i.val<n then
    let j : Fin n := ⟨i.val,h⟩
    if j=P ∨ j=Q then ⟨i,x,y,.stay,.stay⟩
    else let u:=raw j x y
         ⟨texOriginalPadTwoMode bound P Q u.state,u.writeA,u.writeB,u.moveA,u.moveB⟩
  else ⟨i,x,y,.stay,.stay⟩

theorem texOriginalPadTwoLiveRow {n N a b : Nat} (bound : n+2≤N)
    (P Q : Fin n) (raw : Table n a b) (i : Fin n) (live : i≠P ∧ i≠Q) (x : Fin a) (y : Fin b) :
    let u:=raw i x y
    texOriginalPadTwoTable bound P Q raw (texOriginalPadTwoMode bound P Q i) x y=
      ⟨texOriginalPadTwoMode bound P Q u.state,u.writeA,u.writeB,u.moveA,u.moveB⟩ := by
  intro u
  have p : ¬(i=P ∨ i=Q) := by intro h; exact h.elim live.1 live.2
  have index (h : (texOriginalPadTwoMode bound P Q i).val<n) :
      (⟨(texOriginalPadTwoMode bound P Q i).val,h⟩ : Fin n)=i := by
    apply Fin.ext
    simp [texOriginalPadTwoMode,live.1,live.2]
  have within : (texOriginalPadTwoMode bound P Q i).val<n := by
    simp [texOriginalPadTwoMode,live.1,live.2]
  unfold texOriginalPadTwoTable
  rw [dite_eq_left within]
  dsimp only
  rw [index,ite_eq_right p]

theorem texOriginalPadTwoReplay {n N a b : Nat} (bound : n+2≤N)
    (P Q : Fin n) (raw : Table n a b) (c : Configuration n a b) (paid : Nat)
    (early : ∀ t<paid,(run raw c t).state≠P ∧ (run raw c t).state≠Q) :
    let mode:=texOriginalPadTwoMode bound P Q
    let T:=texOriginalPadTwoTable bound P Q raw
    let embed:=fun v : Configuration n a b=>
      (⟨mode v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration N a b)
    ∀ t≤paid,run T (embed c) t=embed (run raw c t) := by
  exact texActualMovingMappedBankReplayMaterial raw (texOriginalPadTwoTable bound P Q raw)
    (texOriginalPadTwoMode bound P Q) (fun i=>i≠P ∧ i≠Q)
    (fun i live x y=>texOriginalPadTwoLiveRow bound P Q raw i live x y) c paid early

theorem texOriginalPadTwoMeasured {n N a b : Nat} (bound : n+2≤N)
    (P Q : Fin n) (different : P≠Q) (raw : Table n a b) (c : Configuration n a b) (paid : Nat)
    (early : ∀ t<paid,(run raw c t).state≠P ∧ (run raw c t).state≠Q)
    (hit : (run raw c paid).state=P ∨ (run raw c paid).state=Q)
    (ownsA ownsB : Int→Prop)
    (visits : ∀ t≤paid,ownsA (run raw c t).headA ∧ ownsB (run raw c t).headB) :
    let mode:=texOriginalPadTwoMode bound P Q
    let T:=texOriginalPadTwoTable bound P Q raw
    let embed:=fun v : Configuration n a b=>
      (⟨mode v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration N a b)
    let R:=run T (embed c)
    let P' : Fin N := ⟨N-2,by omega⟩
    let Q' : Fin N := ⟨N-1,by omega⟩
    (∀ t≤paid,R t=embed (run raw c t)) ∧
    (∀ t<paid,(R t).state≠P' ∧ (R t).state≠Q') ∧
    ((R paid).state=P' ∨ (R paid).state=Q') ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro mode T embed R P' Q'
  have replay := texOriginalPadTwoReplay bound P Q raw c paid early
  have same (t : Nat) (ht : t≤paid) : R t=embed (run raw c t) := replay t ht
  have pEq : mode P=P' := by simp [mode,texOriginalPadTwoMode,P']
  have qEq : mode Q=Q' := by simp [mode,texOriginalPadTwoMode,Q',Ne.symm different]
  have inj := texOriginalPadTwoModeInjective bound P Q different
  refine ⟨replay,?_,?_,?_⟩
  · intro t ht
    rw [same t ht.le]
    change mode (run raw c t).state≠P' ∧ mode (run raw c t).state≠Q'
    rw [←pEq,←qEq]
    exact ⟨fun eq=>(early t ht).1 (inj eq),fun eq=>(early t ht).2 (inj eq)⟩
  · rw [same paid le_rfl]
    change mode (run raw c paid).state=P' ∨ mode (run raw c paid).state=Q'
    rw [←pEq,←qEq]
    exact hit.elim (fun eq=>Or.inl (congrArg mode eq)) (fun eq=>Or.inr (congrArg mode eq))
  · intro t ht
    rw [same t ht]
    exact visits t ht

end TwoTapes.Physical.Preparation
