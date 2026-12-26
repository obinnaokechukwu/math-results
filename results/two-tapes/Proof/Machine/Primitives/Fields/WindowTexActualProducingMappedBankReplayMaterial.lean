module
public import WindowTexActualMovingPadTwoTerminalsMaterial
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A producing launch row at the actual old terminal. There
is no extra handoff tick: at paid time one the true new local
row has already executed, and only then is its mode embedded.
The local launch configuration is the physical view of the
very same reached x. -/
theorem texActualProducingMappedBankReplayMaterial {n N a b : Nat}
    (raw : Table n a b) (S : Table N a b) (mode : Fin n→Fin N)
    (launch : Fin n) (live : Fin n→Prop)
    (x : Configuration N a b) (paid : Nat)
    (producing : ∀ u v,let row:=raw launch u v
      S x.state u v=⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (rows : ∀ i,live i→∀ u v,let row:=raw i u v
      S (mode i) u v=⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (early : ∀ t<paid, live (run raw (phaseSpliceView launch x) t).state) :
    let c:=phaseSpliceView launch x
    let embed:=fun v : Configuration n a b=>
      (⟨mode v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration N a b)
    ∀ t<paid,run S x (t+1)=embed (run raw c (t+1)) := by
  intro c embed t
  induction t with
  | zero =>
    intro _
    change step S x=embed (step raw (phaseSpliceView launch x))
    unfold step embed phaseSpliceView
    dsimp only
    rw [producing]
  | succ t ih =>
    intro ht
    have before : t<paid := by omega
    change step S (run S x (t+1))=embed (step raw (run raw c (t+1)))
    rw [ih before]
    let z:=run raw c (t+1)
    change step S (embed z)=embed (step raw z)
    unfold step embed
    dsimp only
    rw [rows z.state (early (t+1) ht)]

end TwoTapes.Physical.Preparation
