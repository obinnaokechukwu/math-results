module
public import WindowTexActualRootSelectedUnaryHeaderGrowthMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal two-mode positive root return header traversal. The
last real header-cell row moves B right into the stationary
record origin while producing terminal mode. It does not stop
on the last header cell or add a compensating tick. Both tapes
echo at every paid row; the native existing header token and
last getters are distinct and both consulted. -/
def texActualRootHeaderForwardTableMaterial {a b : Nat}{β : Type}
    (C : TexActualRootHeaderWriterMaterial b β) : Table 2 a b :=
  fun q x y=>
    if q=0 then ⟨if C.token y && C.last y then 1 else 0,x,y,.stay,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texActualRootHeaderForwardMaterial {a b : Nat}{β : Type}
    (C : TexActualRootHeaderWriterMaterial b β) (c : Configuration 2 a b)
    (entry : c.state=0) (s : Nat) (positive : 0<s)
    (chart : ∀ i<s,let w:=c.tapeB (c.headB+Int.ofNat i)
      C.token w=true ∧ C.last w=decide (i+1=s))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA) (lease : ∀ i≤s,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualRootHeaderForwardTableMaterial (a:=a) C
    let R:=run T c
    let out:=R s
    TexEpochMeasuredBankCut T c s 1 ownsA ownsB ∧
    (∀ t<s,R t=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat t⟩) ∧
    out=⟨1,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat s⟩ :=by
  intro T R out
  let before (t : Nat) : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat t⟩
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w :=by
    funext j
    by_cases h:j=z <;> simp [overwrite,h]
  have tick (t : Nat) (ht : t<s) :
      step T (before t)=⟨if t+1=s then 1 else 0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (t+1)⟩ :=by
    have bits:=chart t ht
    have row : T 0 (c.tapeA c.headA) (c.tapeB (c.headB+Int.ofNat t))=
        ⟨if t+1=s then 1 else 0,c.tapeA c.headA,c.tapeB (c.headB+Int.ofNat t),.stay,.right⟩ :=by
      have token : C.token (c.tapeB (c.headB+Int.ofNat t))=true :=bits.1
      have last : C.last (c.tapeB (c.headB+Int.ofNat t))=decide (t+1=s) :=bits.2
      unfold T texActualRootHeaderForwardTableMaterial
      rw [ite_eq_left rfl,token,last]
      by_cases edge:t+1=s <;> simp [edge]
    unfold step before
    dsimp only
    rw [row]
    change (⟨if t+1=s then 1 else 0,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB (c.headB+Int.ofNat t) (c.tapeB (c.headB+Int.ofNat t)),c.headA+0,c.headB+Int.ofNat t+1⟩ : Configuration 2 a b)=_
    rw [echo,echo,Int.add_zero]
    have addr : c.headB+Int.ofNat t+1=c.headB+Int.ofNat (t+1) :=by
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    rw [addr]
  have active (t : Nat) (ht : t<s) : R t=before t :=by
    induction t with
    | zero =>
      change c=before 0
      change c=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+0⟩
      rw [Int.add_zero,←entry]
    | succ t ih =>
      change step T (R t)=before (t+1)
      rw [ih (by omega),tick t (by omega)]
      have neq:t+1≠s :=by omega
      rw [ite_eq_right neq]
  have final : out=⟨1,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat s⟩ :=by
    have date : s-1+1=s :=by omega
    have reached : R (s-1+1)=step T (R (s-1)) :=rfl
    have tail:=tick (s-1) (by omega)
    rw [date,ite_eq_left rfl] at tail
    change R s=_
    rw [←date,reached,active _ (by omega),tail,date]
  refine ⟨⟨?_,congrArg Configuration.state final,?_⟩,active,final⟩
  · intro t ht
    change (R t).state≠1
    rw [active t ht]
    change (0:Fin 2)≠1
    decide
  · intro t ht
    by_cases early:t<s
    · change ownsA (R t).headA∧ownsB (R t).headB
      rw [active t early]
      exact ⟨park,lease t early.le⟩
    · have atEnd : t=s :=by omega
      rw [atEnd]
      change ownsA out.headA∧ownsB out.headB
      rw [final]
      exact ⟨park,lease s le_rfl⟩

end TwoTapes.Physical.Preparation
