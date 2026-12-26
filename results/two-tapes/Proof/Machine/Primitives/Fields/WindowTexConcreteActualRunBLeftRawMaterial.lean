module
public import WindowTexActualPaidFieldFence
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The saved caller is below the actual active root lease, so no
actual paid physical write can visit it. This derives raw equality
from the actual Work prefix visits, not a separate caller premise. -/
theorem texConcreteActualRunBLeftRaw {Q Cmd Sym Reply:Type}
    (D:TrailingMachine 2 Q Cmd Sym Reply)(source:CommandSchedule Cmd)(coins:CoinTable)
    (Bp:Int)(paid:Nat)(start finish:TrailingState 2 Q Sym Cmd)(rows:List (TrailingReport 2 Cmd Reply))
    (actual:texUnitOriginalRunWork D source coins paid start = some (finish,rows))
    (visits:∀ t<paid,∀ x rs,texUnitOriginalRunWork D source coins t start = some (x,rs) →
      Bp≤x.work.header.heads 1):
    ∀ z<Bp,finish.work.tape (1,z)=start.work.tape (1,z):=by
  let protect:Cell 2→Prop:=fun z=>z.1=1∧z.2<Bp
  let observe:Cell 2→Option Sym→Option Sym:=fun _ w=>w
  have safe:∀ t<paid,∀ x rs,texUnitOriginalRunWork D source coins t start = some (x,rs) →
      TexActualTrailingFieldSafe D source coins x protect observe:=by
    intro t ht x rs run xs scan sample pick i _addr _action h
    have hProtect : i=1 ∧ x.work.header.heads i<Bp := h
    have e:i=1:=hProtect.1
    have no:x.work.header.heads i<Bp:=hProtect.2
    rw [e] at no
    exact False.elim ((not_lt_of_ge (visits t ht x rs run)) no)
  have held:=texActualPaidRunFieldFence D source coins protect observe paid start finish rows actual safe
  intro z hz
  exact held (1,z) ⟨rfl,hz⟩

end TwoTapes.Physical.Preparation
