module
public import SharpSparseBases.AlgorithmMachineGridIterationSource
public import SharpSparseBases.AlgorithmMachineLocalRankBijection
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalOdometer

def digitsAt {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i)
    (i:Fin (capacity (initialState r))):∀j,Fin (r j):=
  fun j=>⟨((iterate (initialState r) i.val).1 j).length,by
    have e:=iterate_radix (initialState r) i.val j
    rw [initial_radix r hr] at e
    unfold radix at e
    omega⟩

theorem digitsAt_bijective {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i):Function.Bijective (digitsAt r hr):=by
  constructor
  · intro i j e
    obtain ⟨n,hn,hu⟩:=exhaustive_digits r hr (digitsAt r hr i)
    have hi:i.val=n:=hu _ ⟨i.isLt,fun k=>rfl⟩
    have hj:j.val=n:=hu _ ⟨j.isLt,fun k=>congrArg (fun x=>(x k).val) e.symm⟩
    exact Fin.ext (hi.trans hj.symm)
  · intro x
    obtain ⟨n,⟨hn,he⟩,_⟩:=exhaustive_digits r hr x
    exact ⟨⟨n,hn⟩,funext fun j=>Fin.ext (he j)⟩
noncomputable def digitsEquiv {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i):
    Fin (capacity (initialState r))≃ (∀j,Fin (r j)):=
  Equiv.ofBijective (digitsAt r hr) (digitsAt_bijective r hr)

end SharpSparseBases.Algorithm.Binary.LocalOdometer
namespace SharpSparseBases.Algorithm.Binary.GridJobs

variable {d a R N:ℕ} {b:Fin d→ℕ}
noncomputable def rawCursor (b:Fin d→ℕ) (R N:ℕ)
    (hr:∀i,0<blockRadix b R N 1 1 i):
    Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1)))≃RawIndex (Fin R) (Fin N) b:=
  (LocalOdometer.digitsEquiv (blockRadix b R N 1 1) hr).trans (rawRankEquiv b R N)

theorem rawCursor_route (hr:∀i,0<blockRadix b R N 1 1 i)
    (i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1)))) (k:Fin (1*(d+2))):
    ((LocalOdometer.iterate (LocalOdometer.initialState (blockRadix b R N 1 1)) i.val).1 (rawRoute d k)).length=
      cellRank (a:=a) (.inl (rawCursor b R N hr i)) k:=
  rawRoute_exact (LocalOdometer.digitsAt (blockRadix b R N 1 1) hr i) k

noncomputable def withinCursor (b:Fin d→ℕ) (R N:ℕ)
    (hr:∀i,0<blockRadix b R N 1 2 i):
    Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2)))≃WithinIndex (Fin R) (Fin N) b:=
  (LocalOdometer.digitsEquiv (blockRadix b R N 1 2) hr).trans (withinRankEquiv b R N)

theorem withinCursor_route (hr:∀i,0<blockRadix b R N 1 2 i)
    (i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2)))) (k:Fin (2*(d+2))):
    ((LocalOdometer.iterate (LocalOdometer.initialState (blockRadix b R N 1 2)) i.val).1 (withinRoute d k)).length=
      cellRank (a:=a) (.inr (.inl (withinCursor b R N hr i))) k:=
  withinRoute_exact (LocalOdometer.digitsAt (blockRadix b R N 1 2) hr i) k

noncomputable def crossCursor (b:Fin d→ℕ) (R N a:ℕ)
    (hr:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):
    Fin (LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a)))≃
      (Fin R×Fin R×(Fin a→CrossIndex b (Fin N))):=
  (LocalOdometer.digitsEquiv (rankedBlockRadix (crossRadix b N) R 2 a) hr).trans (crossRankEquiv b R N a)

theorem crossCursor_route (hr:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a)))) (j:Fin d)
    (k:Fin ((a*2)*(d+2))):
    let z:=crossCursor b R N a hr i
    ((LocalOdometer.iterate (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a)) i.val).1 (crossRoute d a k)).length=
      cellRank (.inr (.inr (z.1,z.2.1,j,z.2.2))) k:=
  crossRoute_exact (LocalOdometer.digitsAt (rankedBlockRadix (crossRadix b N) R 2 a) hr i) j k

end SharpSparseBases.Algorithm.Binary.GridJobs
