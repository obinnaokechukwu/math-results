module
public import SharpSparseBases.AlgorithmMachineGridSiteLoop
public import SharpSparseBases.AlgorithmMachineLocalRankBijection
public import SharpSparseBases.AlgorithmMachineDenseRankReverse

/-! The exact reversed physical odometer is the canonical slow-first
source Cartesian order, not just an unordered enumeration. Its nth
state has the usual source mixed-radix address n. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSiteLoop
open LocalOdometer LocalDense

theorem ofFn_reverse {H:ℕ} {α:Type} (f:Fin H→α):
    (List.ofFn f).reverse=List.ofFn (fun i=>f i.rev) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp [List.getElem_reverse,Fin.rev]
  apply congrArg f
  apply Fin.ext
  change H-1-j=H-(j+1)
  omega

theorem state_digits {H:ℕ} (r:Fin H→ℕ) (hr:∀i,0<r i) (n:ℕ):
    let s:=iterate (initialState r) n
    let x:∀ i,Fin (r i):=fun i=>⟨(s.1 i).length,by
      have h:=iterate_radix (initialState r) n i
      rw [initial_radix r hr] at h
      unfold radix at h;dsimp [s];omega⟩
    s=digitState r x := by
  intro s x
  apply Prod.ext
  · funext i
    have h:Canonical s:=iterate_canonical r n
    exact (h i).1
  · funext i
    have h:Canonical s:=iterate_canonical r n
    rw [(h i).2]
    simp [digitState,x]
    have he:=iterate_radix (initialState r) n i
    rw [initial_radix r hr] at he
    unfold radix at he
    change (s.1 i).length+(s.2 i).length+1=r i at he
    omega

theorem address_index {H:ℕ} (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (n:ℕ)
    (hn:n<capacity (initialState (radices axes))):
    address (List.ofFn (fun i=>(axes i).length)) (List.ofFn (index (iterate (initialState (radices axes)) n)))=n := by
  let r:=radices axes
  let s:=iterate (initialState r) n
  have hr:∀ i,0<r i:=fun i=>ha i.rev
  let x:∀i,Fin (r i):=fun i=>⟨(s.1 i).length,by
    have h:=iterate_radix (initialState r) n i
    rw [initial_radix r hr] at h;unfold radix at h;dsimp [s];omega⟩
  have hs:s=digitState r x:=state_digits r hr n
  have h:=rank_address_reverse r x
  rw [←hs] at h
  have hn':rank s=n:=iterate_rank r n hn
  rw [hn',ofFn_reverse,ofFn_reverse] at h
  change address (List.ofFn (fun i=>(axes i).length)) (List.ofFn (fun i=>(s.1 i.rev).length))=n
  simpa [r,radices,s,x,Fin.rev_rev] using h.symm

theorem actual_key {H:ℕ} (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (n:ℕ)
    (hn:n<capacity (initialState (radices axes))):
    (keys (List.ofFn (fun i=>(axes i).length)))[n]?=some (List.ofFn (index (iterate (initialState (radices axes)) n))) := by
  have h:=LocalGridMembership.valid_ofFn (fun i=>(axes i).length) (fun i=>⟨index (iterate (initialState (radices axes)) n) i,valid_index axes ha n i⟩)
  have hk:=keys_at (List.ofFn (fun i=>(axes i).length)) (List.ofFn (index (iterate (initialState (radices axes)) n))) h
  rwa [address_index axes ha n hn] at hk
end SharpSparseBases.Algorithm.Binary.GridSiteLoop
