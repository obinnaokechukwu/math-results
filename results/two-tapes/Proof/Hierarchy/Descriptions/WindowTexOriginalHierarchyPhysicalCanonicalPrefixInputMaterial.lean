module
public import WindowTexOriginalHierarchyPhysicalCanonicalMachineMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryDescriptionChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The entire padded input begins with one genuine self
delimiting binary machine description. The description
itself starts with a unary width followed by explicit
labeled rows. No numerical coordinates are passed to the
machine; this is the mathematical input chart used in
the diagonal argument. -/
theorem texHierarchyPhysicalCanonicalPrefixInputMaterial (a : Nat) (payload suffix : List Bool)
    (tape : Int → Option Bool) (start : Int)
    (bits : List Bool)
    (prefixEq : bits=List.replicate (a+1+payload.length) true++false::
      (List.replicate a true++false::payload)++suffix)
    (loaded : ∀ i<bits.length,tape (start+Int.ofNat i)=bits[i]?):
    let m:=a+1+payload.length
    (∀ i<m,tape (start+Int.ofNat i)=some true) ∧
    tape (start+Int.ofNat m)=some false ∧
    (∀ i<a,tape (start+Int.ofNat (m+1)+Int.ofNat i)=some true) ∧
    tape (start+Int.ofNat (m+1)+Int.ofNat a)=some false ∧
    (∀ i,(hi:i<payload.length) → tape (start+Int.ofNat (m+1)+Int.ofNat (a+1+i))=some payload[i]):=by
  intro m
  let e:=List.replicate a true++false::payload
  have eLen : e.length=m:=by dsimp [e,m];simp;omega
  have allBits : bits=List.replicate m true++false::(e++suffix):=by
    rw [prefixEq]
    simp [m,e,List.append_assoc]
  have nLen : bits.length=m+1+(e++suffix).length:=by
    rw [allBits]
    simp only [List.length_append,List.length_replicate,List.length_cons]
    omega
  have firstField : ∀ i<m,tape (start+Int.ofNat i)=some true:=by
    intro i hi
    have inside : i<(List.replicate m true).length:=by simpa using hi
    rw [loaded i (by rw [nLen];omega),allBits,List.getElem?_append_left inside]
    exact List.getElem?_replicate_of_lt hi
  have firstEnd : tape (start+Int.ofNat m)=some false:=by
    have after : (List.replicate m true).length≤m:=by simp
    rw [loaded m (by rw [nLen];omega),allBits,List.getElem?_append_right after]
    simp
  have copied : ∀ i<m,tape (start+Int.ofNat (m+1)+Int.ofNat i)=e[i]?:=by
    intro i hi
    have addr : start+Int.ofNat (m+1)+Int.ofNat i=start+Int.ofNat (m+1+i):=by
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
    have inside : m+1+i<bits.length:=by
      rw [nLen,List.length_append,eLen]
      omega
    have after : (List.replicate m true).length≤m+1+i:=by simp;omega
    rw [addr,loaded _ inside,allBits,List.getElem?_append_right after]
    have ix : m+1+i-(List.replicate m true).length=i+1:=by simp;omega
    rw [ix]
    change (e++suffix)[i]?=e[i]?
    rw [List.getElem?_append_left (by rw [eLen];exact hi)]
  refine ⟨firstField,firstEnd,?_,?_,?_⟩
  · intro i hi
    rw [copied i (by dsimp [m];omega)]
    have inside : i<(List.replicate a true).length:=by simpa using hi
    rw [show e=List.replicate a true++false::payload from rfl,List.getElem?_append_left inside]
    exact List.getElem?_replicate_of_lt hi
  · rw [copied a (by dsimp [m];omega)]
    have after : (List.replicate a true).length≤a:=by simp
    rw [show e=List.replicate a true++false::payload from rfl,List.getElem?_append_right after]
    simp
  · intro i hi
    rw [copied (a+1+i) (by dsimp [m];omega)]
    have after : (List.replicate a true).length≤a+1+i:=by simp;omega
    rw [show e=List.replicate a true++false::payload from rfl,List.getElem?_append_right after]
    have ix : a+1+i-(List.replicate a true).length=i+1:=by simp;omega
    rw [ix]
    exact List.getElem?_eq_getElem hi

end TwoTapes.Physical.Preparation
