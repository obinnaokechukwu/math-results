module
public import WindowTexActualR6PostBankDescriptorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact proof-level exit test for each of the nine actual post banks.
The two-bank alternative tests remain separate, so no earlier producing
row can be hidden inside a purported paid prefix. -/
theorem texActualR6MovingPostExitNoneMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) (id : Fin 9) :
    let B:=texActualR6PostBankDescriptorMaterial (q:=q) W width C id
    ∀ i : Fin B.n,
      (B.exit i=none) ↔
      (match id.val with
        | 0=>i.val≠48
        | 1=>i.val≠5
        | 2=>i.val≠1
        | 3=>i.val≠15
        | 4=>i.val≠9
        | 5=>i.val+2≠B.n ∧ i.val+1≠B.n
        | 6=>i.val≠15 ∧ i.val≠19
        | 7=>i.val≠5
        | _=>i.val≠1) := by
  have vals:id.val=0∨id.val=1∨id.val=2∨id.val=3∨id.val=4∨id.val=5∨id.val=6∨id.val=7∨id.val=8:=by
    have h:=id.isLt
    omega
  rcases vals with z0|z1|z2|z3|z4|z5|z6|z7|z8
  · have eq:id=(0:Fin 9):=Fin.ext z0
    subst id
    intro B i
    change Fin 49 at i
    change (if i=(48:Fin 49) then some _ else none)=none ↔ i.val≠48
    constructor
    · intro hn hv
      have h:i=(48:Fin 49):=Fin.ext hv
      rw [ite_eq_left h] at hn
      cases hn
    · intro hv
      have h:i≠(48:Fin 49):=fun e=>hv (congrArg Fin.val e)
      rw [ite_eq_right h]
  · have eq:id=(1:Fin 9):=Fin.ext z1
    subst id
    intro B i
    change Fin 6 at i
    change (if i=(5:Fin 6) then some _ else none)=none ↔ i.val≠5
    constructor
    · intro hn hv
      have h:i=(5:Fin 6):=Fin.ext hv
      rw [ite_eq_left h] at hn
      cases hn
    · intro hv
      have h:i≠(5:Fin 6):=fun e=>hv (congrArg Fin.val e)
      rw [ite_eq_right h]
  · have eq:id=(2:Fin 9):=Fin.ext z2
    subst id
    intro B i
    change Fin 2 at i
    change (if i=(1:Fin 2) then some _ else none)=none ↔ i.val≠1
    constructor
    · intro hn hv
      have h:i=(1:Fin 2):=Fin.ext hv
      rw [ite_eq_left h] at hn
      cases hn
    · intro hv
      have h:i≠(1:Fin 2):=fun e=>hv (congrArg Fin.val e)
      rw [ite_eq_right h]
  · have eq:id=(3:Fin 9):=Fin.ext z3
    subst id
    intro B i
    change Fin 17 at i
    change (if i=(15:Fin 17) then some _ else none)=none ↔ i.val≠15
    constructor
    · intro hn hv
      have h:i=(15:Fin 17):=Fin.ext hv
      rw [ite_eq_left h] at hn
      cases hn
    · intro hv
      have h:i≠(15:Fin 17):=fun e=>hv (congrArg Fin.val e)
      rw [ite_eq_right h]
  · have eq:id=(4:Fin 9):=Fin.ext z4
    subst id
    intro B i
    change Fin 10 at i
    change (if i=(9:Fin 10) then some _ else none)=none ↔ i.val≠9
    constructor
    · intro hn hv
      have h:i=(9:Fin 10):=Fin.ext hv
      rw [ite_eq_left h] at hn
      cases hn
    · intro hv
      have h:i≠(9:Fin 10):=fun e=>hv (congrArg Fin.val e)
      rw [ite_eq_right h]
  · have eq:id=(5:Fin 9):=Fin.ext z5
    subst id
    intro B i
    change (if i.val+2=B.n ∨ i.val+1=B.n then some _ else none)=none ↔
      i.val+2≠B.n ∧ i.val+1≠B.n
    constructor
    · intro hn
      constructor
      · intro h
        rw [ite_eq_left (Or.inl h)] at hn
        cases hn
      · intro h
        rw [ite_eq_left (Or.inr h)] at hn
        cases hn
    · intro both
      have h:¬(i.val+2=B.n ∨ i.val+1=B.n):=fun e=>e.elim both.1 both.2
      rw [ite_eq_right h]
  · have eq:id=(6:Fin 9):=Fin.ext z6
    subst id
    intro B i
    change Fin 20 at i
    change (if i=(15:Fin 20) then some _ else if i=(19:Fin 20) then some _ else none)=none ↔
      i.val≠15 ∧ i.val≠19
    constructor
    · intro hn
      have h15:i≠(15:Fin 20):=by
        intro h
        rw [ite_eq_left h] at hn
        cases hn
      rw [ite_eq_right h15] at hn
      constructor
      · exact fun e=>h15 (Fin.ext e)
      · intro e
        have h19:i=(19:Fin 20):=Fin.ext e
        rw [ite_eq_left h19] at hn
        cases hn
    · intro both
      have h15:i≠(15:Fin 20):=fun e=>both.1 (congrArg Fin.val e)
      have h19:i≠(19:Fin 20):=fun e=>both.2 (congrArg Fin.val e)
      rw [ite_eq_right h15,ite_eq_right h19]
  · have eq:id=(7:Fin 9):=Fin.ext z7
    subst id
    intro B i
    change Fin 6 at i
    change (if i=(5:Fin 6) then some _ else none)=none ↔ i.val≠5
    constructor
    · intro hn hv
      have h:i=(5:Fin 6):=Fin.ext hv
      rw [ite_eq_left h] at hn
      cases hn
    · intro hv
      have h:i≠(5:Fin 6):=fun e=>hv (congrArg Fin.val e)
      rw [ite_eq_right h]
  · have eq:id=(8:Fin 9):=Fin.ext z8
    subst id
    intro B i
    change Fin 2 at i
    change (if i=(1:Fin 2) then some _ else none)=none ↔ i.val≠1
    constructor
    · intro hn hv
      have h:i=(1:Fin 2):=Fin.ext hv
      rw [ite_eq_left h] at hn
      cases hn
    · intro hv
      have h:i≠(1:Fin 2):=fun e=>hv (congrArg Fin.val e)
      rw [ite_eq_right h]

end TwoTapes.Physical.Preparation
