module
public import ChallengeData.FiniteFiftyAssembly

@[expose] public section

namespace SharpSparseBases

namespace FiniteFifty

open Real

open scoped Pointwise

universe u

def pairBox {G : Type u} (R C : Finset G) : Box (fun _ : Fin 2 => G) :=
  fun i => if i=0 then R else C

end FiniteFifty

end SharpSparseBases

