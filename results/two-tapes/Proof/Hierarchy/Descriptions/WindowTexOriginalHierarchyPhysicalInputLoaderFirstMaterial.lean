module
public import WindowTexOriginalHierarchyPhysicalInputLoaderWholeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- No physical input-load terminal can occur in a real
source-symbol cycle, including its actual restart row. -/
theorem texHierarchyPhysicalInputLoaderCycleFirstMaterial (a : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (TexHierarchyPhysicalInputBlockControlMaterial⊕Unit) (Option Bool))
    (entry : c.state=.inl (.inl 0)) (b : Bool) (bit : c.tape (0,c.heads 0)=some b)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    ∀ t≤4+1+(2*a+2)+1,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderTableMaterial) t c).state≠.inr () :=by
  let raw : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool):=⟨0,c.heads,c.tape⟩
  let seed : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputBlockControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl raw
  have seedEq : texHierarchyOrdinaryRetagMaterial Sum.inl seed=c:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact entry.symm
    · rfl
    · rfl
  have localFirst:=(texHierarchyPhysicalInputBlockLoadMaterial a raw rfl b bit width).2.2.2.2.2.2.2
  have nonempty : seed.tape (0,seed.heads 0)≠none:=by change c.tape (0,c.heads 0)≠none;rw [bit];exact Option.some_ne_none _
  intro t ht impossible
  by_cases early : t≤4+1+(2*a+2)
  · rw [←seedEq] at impossible
    have same:=texHierarchyPhysicalInputLoaderPrefixMaterial seed t nonempty
      (fun i hi=>localFirst i (Nat.lt_of_lt_of_le hi early))
    rw [same] at impossible
    exact Sum.inl_ne_inr impossible
  · have eq : t=4+1+(2*a+2)+1:=by omega
    rw [eq] at impossible
    have done:=(texHierarchyPhysicalInputLoaderCycleMaterial a c entry b bit width).1
    exact Sum.inl_ne_inr (done.symm.trans impossible)

/-- The final terminal is a true first hit of the complete
whole physical input loader; even a real intermediate
completed block is not the final terminal. -/
theorem texHierarchyPhysicalInputLoaderWholeFirstMaterial (a : Nat) (_room : 3≤a)
    (bits : List Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (TexHierarchyPhysicalInputBlockControlMaterial⊕Unit) (Option Bool))
    (entry : c.state=.inl (.inl 0))
    (source : ∀ i,(hi:i<bits.length) → c.tape (0,c.heads 0+Int.ofNat i)=some bits[i])
    (delimiter : c.tape (0,c.heads 0+Int.ofNat bits.length)=none)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    ∀ t<bits.length*(4+1+(2*a+2)+1)+1,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderTableMaterial) t c).state≠.inr ():=by
  induction bits generalizing c with
  | nil=>
    intro t ht bad
    have eq : t=0:=by simp at ht;omega
    subst t
    exact Sum.inl_ne_inr (entry.symm.trans bad)
  | cons b bits ih=>
    intro t ht bad
    let T:=texHierarchyPhysicalInputLoaderTableMaterial
    let cut:=4+1+(2*a+2)+1
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut c
    have bit : c.tape (0,c.heads 0)=some b:=by
      have h:=source 0 (by simp)
      change c.tape (0,c.heads 0+0)=some b at h
      simpa only [Int.add_zero] using h
    obtain ⟨done,h0,h1,_h2,_word,_ext,echo⟩:=texHierarchyPhysicalInputLoaderCycleMaterial a c entry b bit width
    by_cases before : t≤cut
    · exact texHierarchyPhysicalInputLoaderCycleFirstMaterial a c entry b bit width t before bad
    · have source' : ∀ i,(hi:i<bits.length) → mid.tape (0,mid.heads 0+Int.ofNat i)=some bits[i]:=by
        intro i hi
        have addr : c.heads 0+1+Int.ofNat i=c.heads 0+Int.ofNat (i+1):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
        rw [h0,echo 0 (by decide),addr]
        exact source (i+1) (by simp;omega)
      have delimiter' : mid.tape (0,mid.heads 0+Int.ofNat bits.length)=none:=by
        rw [h0,echo 0 (by decide)]
        have addr : c.heads 0+1+Int.ofNat bits.length=c.heads 0+Int.ofNat ((b::bits).length):=by
          simp only [List.length_cons,Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
        rw [addr];exact delimiter
      have width' : TexHierarchyPhysicalUnaryOperandMaterial mid 1 (mid.heads 1) a:=by
        rw [h1]
        refine ⟨?_,?_,?_⟩
        · intro i hi;exact (echo 1 (by decide) _).trans (width.1 i hi)
        · exact (echo 1 (by decide) _).trans width.2.1
        · exact (echo 1 (by decide) _).trans width.2.2
      let j:=t-cut
      have date : t=cut+j:=by dsimp [j];omega
      have short : j<bits.length*cut+1:=by
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at ht
        change t<bits.length*cut+cut+1 at ht
        dsimp [j];omega
      have same : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c=
        texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j mid:=by rw [date,texHierarchyPrimitiveRunAppendMaterial]
      rw [same] at bad
      exact ih mid done source' delimiter' width' j short bad

end TwoTapes.Physical.Preparation
