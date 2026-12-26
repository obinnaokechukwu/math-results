module
public import SharpSparseBases.AlgorithmMachineCellAddressRecount

/-! Exact canonical contiguous alphabet order: the actual address
writer indices are the source idxOf addresses for the axis labels.
No premise equating an externally supplied cell address to the source
cell is introduced. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CellAddressWriter
open SharpSparseBases.Algorithm

def axisLengths {H : ℕ} {α : Type} (axes : Fin H→List α) : Fin H→ℕ:=fun i=>(axes i).length
def selected {H : ℕ} {α : Type} (axes : Fin H→List α) (ranks : Fin H→ℕ)
    (h : ∀ i,ranks i<(axes i).length) : Fin H→α:=fun i=>(axes i)[ranks i]'(h i)

theorem drop_axes {H : ℕ} {α : Type} (f : Fin H→α) (i : Fin H):
    (List.ofFn f).drop i.val=f i::(List.ofFn f).drop (i.val+1) := by
  have h:i.val<(List.ofFn f).length:=by simp
  rw [List.drop_eq_getElem_cons h];simp

theorem totalWidth {H : ℕ} (i : Fin H) (sizes : Fin H→ℕ) (p : ℕ):
    baseFrom i sizes p=p+((List.ofFn sizes).drop i.val).sum := by
  rw [baseFrom,drop_axes]
  by_cases hi:i.val+1<H
  · simp only [hi,dite_true,List.sum_cons]
    have h:=totalWidth ⟨i.val+1,hi⟩ sizes (p+sizes i)
    simpa [Nat.add_assoc] using h
  · have hdrop:(List.ofFn sizes).drop (i.val+1)=[]:=List.drop_eq_nil_of_le (by simp;omega)
    simp [hi,hdrop]
termination_by H-i.val
decreasing_by omega

theorem addresses_fit {H : ℕ} (i : Fin H) (sizes ranks : Fin H→ℕ) (p : ℕ)
    (h : ∀ j,ranks j<sizes j) : ∀ j∈addressesFrom i sizes ranks p,j<baseFrom i sizes p := by
  rw [addressesFrom]
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · have hb:=totalWidth i sizes p
    rw [drop_axes,List.sum_cons] at hb
    have hr:=h i;omega
  · rw [baseFrom]
    by_cases hi:i.val+1<H
    · simp only [hi,dite_true] at hj ⊢
      exact addresses_fit ⟨i.val+1,hi⟩ sizes ranks (p+sizes i) h j hj
    · simp [hi] at hj
termination_by H-i.val
decreasing_by omega

theorem address_indices {H : ℕ} {α : Type} [DecidableEq α] (i : Fin H) (axes : Fin H→List α)
    (ranks : Fin H→ℕ) (hv : ∀ j,ranks j<(axes j).length) (pre : List α)
    (hd : (pre++((List.ofFn axes).drop i.val).flatten).Nodup) :
    addressesFrom i (axisLengths axes) ranks pre.length =
      ((List.ofFn (selected axes ranks hv)).drop i.val).map
        (fun x=>(pre++((List.ofFn axes).drop i.val).flatten).idxOf x) := by
  let rest:=((List.ofFn axes).drop (i.val+1)).flatten
  have hwhole:(pre++((List.ofFn axes).drop i.val).flatten)=pre++axes i++rest:=by
    rw [drop_axes];simp [List.flatten_cons,List.append_assoc,rest]
  have hs : (pre++axes i++rest)[pre.length+ranks i]?=some (selected axes ranks hv i) := by
    rw [List.getElem?_append_left (by simp;have hh:=hv i;omega)]
    rw [List.getElem?_append_right (by omega)]
    simp [selected,List.getElem?_eq_getElem (hv i)]
  have hbound:pre.length+ranks i<(pre++axes i++rest).length:=by simp;have hh:=hv i;omega
  rw [List.getElem?_eq_getElem hbound,Option.some.injEq] at hs
  have hidx:(pre++axes i++rest).idxOf (selected axes ranks hv i)=pre.length+ranks i:=by
    rw [←hs]
    exact (hwhole ▸ hd).idxOf_getElem _ hbound
  rw [addressesFrom,drop_axes (selected axes ranks hv) i,List.map_cons,hwhole,hidx]
  by_cases hi:i.val+1<H
  · have hd':((pre++axes i)++((List.ofFn axes).drop (i.val+1)).flatten).Nodup:=by rwa [hwhole] at hd
    have hrec:=address_indices (⟨i.val+1,hi⟩:Fin H) axes ranks hv (pre++axes i) hd'
    simp only [hi,dite_true,axisLengths,List.length_append] at *
    exact congrArg (List.cons (pre.length+ranks i)) hrec
  · have hn:(List.ofFn (selected axes ranks hv)).drop (i.val+1)=[]:=List.drop_eq_nil_of_le (by simp;omega)
    simp [hi,hn]
termination_by H-i.val
decreasing_by omega

theorem initial_address_indices {H : ℕ} {α : Type} [DecidableEq α] (hH : 0<H) (axes : Fin H→List α)
    (ranks : Fin H→ℕ) (hv : ∀ j,ranks j<(axes j).length) (hd : (List.ofFn axes).flatten.Nodup) :
    CellAddressRecount.cell hH (axisLengths axes) ranks=
      (List.ofFn (selected axes ranks hv)).map (fun x=>(List.ofFn axes).flatten.idxOf x) := by
  simpa [CellAddressRecount.cell] using address_indices ⟨0,hH⟩ axes ranks hv [] (by simpa using hd)
theorem initial_width {H : ℕ} {α : Type} (hH : 0<H) (axes : Fin H→List α) :
    CellAddressRecount.width hH (axisLengths axes)=(List.ofFn axes).flatten.length := by
  rw [CellAddressRecount.width,totalWidth]
  simp [List.length_flatten,List.map_ofFn,Function.comp_def]
  rfl
end SharpSparseBases.Algorithm.Binary.CellAddressWriter
