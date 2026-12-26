module
public import WindowTexOriginalHierarchyPhysicalInputBlockLoadMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Every row of the actual local input-block bank leaves
the source head parked and physically echoes its scanned
word. This includes width strokes and the literal seam. -/
theorem texHierarchyPhysicalInputBlockSourceRowMaterial (q : TexHierarchyPhysicalInputBlockControlMaterial)
    (xs : Fin 3 → Option Bool) :
    let r:=texHierarchyPhysicalInputBlockLoadTableMaterial q xs
    r.write 0=xs 0 ∧ r.move 0=.stay:=by
  cases q with
  | inl j=>
    have values : ∀ i:Fin 5,i=0∨i=1∨i=2∨i=3∨i=4:=by decide
    rcases values j with rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  | inr m=>
    rcases m with ⟨m,j⟩
    have values : ∀ i:Fin 3,i=0∨i=1∨i=2:=by decide
    rcases values j with rfl|rfl|rfl
    · by_cases bit : xs 1=some true <;>
        simp [texHierarchyPhysicalInputBlockLoadTableMaterial,texHierarchyOrdinaryPhaseTableMaterial,
          texHierarchyPhysicalBlockWidthTableMaterial,bit]
    · by_cases bit : xs 1=some true <;>
        simp [texHierarchyPhysicalInputBlockLoadTableMaterial,texHierarchyOrdinaryPhaseTableMaterial,
          texHierarchyPhysicalBlockWidthTableMaterial,bit]
    · exact ⟨rfl,rfl⟩

theorem texHierarchyPhysicalInputBlockSourcePrefixMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputBlockControlMaterial (Option Bool)) (t : Nat):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputBlockLoadTableMaterial) t c
    out.heads 0=c.heads 0 ∧ (∀ z,out.tape (0,z)=c.tape (0,z)):=by
  induction t generalizing c with
  | zero=>exact ⟨rfl,fun _=>rfl⟩
  | succ t ih=>
    intro out
    let T:=texHierarchyPhysicalInputBlockLoadTableMaterial
    let next:=texHierarchyOrdinaryStepMaterial T c
    have h:=texHierarchyPhysicalInputBlockSourceRowMaterial c.state (texHierarchyOrdinaryScanMaterial c)
    have head : next.heads 0=c.heads 0:=by
      change c.heads 0+((T c.state (texHierarchyOrdinaryScanMaterial c)).move 0).offset = _
      rw [h.2];exact Int.add_zero _
    have tape : ∀ z,next.tape (0,z)=c.tape (0,z):=by
      intro z
      change (if z=c.heads 0 then (T c.state (texHierarchyOrdinaryScanMaterial c)).write 0 else c.tape (0,z))=_
      rw [h.1]
      by_cases here : z=c.heads 0 <;> simp [here,texHierarchyOrdinaryScanMaterial]
    obtain ⟨head',tape'⟩:=ih next
    exact ⟨head'.trans head,fun z=>(tape' z).trans (tape z)⟩

theorem texHierarchyPhysicalInputLoaderPrefixMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputBlockControlMaterial (Option Bool))
    (t : Nat) (bit : c.tape (0,c.heads 0)≠none)
    (first : ∀ i<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputBlockLoadTableMaterial) i c).state≠.inr (.right,2)) :
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderTableMaterial) t
      (texHierarchyOrdinaryRetagMaterial Sum.inl c)=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputBlockLoadTableMaterial) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let T:=texHierarchyPhysicalInputBlockLoadTableMaterial
    let U:=texHierarchyPhysicalInputLoaderTableMaterial
    let next:=texHierarchyOrdinaryStepMaterial T c
    have notDone : c.state≠.inr (.right,2):=first 0 (Nat.zero_lt_succ _)
    have sameRow : U (.inl c.state) (texHierarchyOrdinaryScanMaterial c)=
      let row:=T c.state (texHierarchyOrdinaryScanMaterial c)
      ⟨.inl row.state,row.write,row.move⟩:=by
      have notBlank : ¬(c.state=.inl 0 ∧ texHierarchyOrdinaryScanMaterial c 0=none):=fun h=>bit h.2
      simp only [U,texHierarchyPhysicalInputLoaderTableMaterial,ite_eq_right notBlank,ite_eq_right notDone,T]
    have one : texHierarchyOrdinaryStepMaterial U (texHierarchyOrdinaryRetagMaterial Sum.inl c)=
        texHierarchyOrdinaryRetagMaterial Sum.inl next:=by
      unfold texHierarchyOrdinaryStepMaterial texHierarchyOrdinaryRetagMaterial
      change (let row:=U (.inl c.state) (texHierarchyOrdinaryScanMaterial c)
        ; ⟨row.state,fun i=>c.heads i+(row.move i).offset,
          fun z=>if z.2=c.heads z.1 then row.write z.1 else c.tape z⟩ :
            TexHierarchyOrdinaryConfigurationMaterial 3 (TexHierarchyPhysicalInputBlockControlMaterial⊕Unit) (Option Bool))=_
      rw [sameRow]
      rfl
    have future : ∀ i<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i next).state≠.inr (.right,2):=
      fun i hi=>first (i+1) (Nat.succ_lt_succ hi)
    have held:=texHierarchyPhysicalInputBlockSourcePrefixMaterial c 1
    have nextBit : next.tape (0,next.heads 0)≠none:=by
      rw [show next.heads 0=c.heads 0 from held.1,show next.tape (0,c.heads 0)=c.tape (0,c.heads 0) from held.2 _]
      exact bit
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) t
      (texHierarchyOrdinaryStepMaterial U (texHierarchyOrdinaryRetagMaterial Sum.inl c))=_
    rw [one]
    exact ih next nextBit future

/-- One actual full block and the true producing source
advance row of the fixed repeated input loader. -/
theorem texHierarchyPhysicalInputLoaderCycleMaterial (a : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (TexHierarchyPhysicalInputBlockControlMaterial⊕Unit) (Option Bool))
    (entry : c.state=.inl (.inl 0)) (b : Bool) (bit : c.tape (0,c.heads 0)=some b)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    let paid:=4+1+(2*a+2)+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderTableMaterial) paid c
    out.state=.inl (.inl 0) ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1 ∧ out.heads 2=c.heads 2+Int.ofNat a ∧
    TexHierarchyPhysicalEncodedSymbolMaterial (fun z=>out.tape (2,z)) (c.heads 2) (if b then 2 else 1) ∧
    (∀ z,z<c.heads 2∨c.heads 2+2<z → out.tape (2,z)=c.tape (2,z)) ∧
    (∀ i,i≠2 → ∀ z,out.tape (i,z)=c.tape (i,z)):=by
  intro paid out
  let raw : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool):=⟨0,c.heads,c.tape⟩
  let seed : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputBlockControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl raw
  have seedEq : texHierarchyOrdinaryRetagMaterial Sum.inl seed=c:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact entry.symm
    · rfl
    · rfl
  let cut:=4+1+(2*a+2)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputBlockLoadTableMaterial) cut seed
  obtain ⟨done,h0,h1,h2,word,ext,echo,first⟩:=texHierarchyPhysicalInputBlockLoadMaterial a raw rfl b bit width
  have before : seed.tape (0,seed.heads 0)≠none:=by change c.tape (0,c.heads 0)≠none;rw [bit];exact Option.some_ne_none _
  have run : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderTableMaterial) cut c=
      texHierarchyOrdinaryRetagMaterial Sum.inl mid:=by rw [←seedEq];exact texHierarchyPhysicalInputLoaderPrefixMaterial seed cut before first
  let start:=texHierarchyOrdinaryRetagMaterial (Sum.inl : TexHierarchyPhysicalInputBlockControlMaterial → TexHierarchyPhysicalInputBlockControlMaterial⊕Unit) mid
  have row : texHierarchyPhysicalInputLoaderTableMaterial start.state (texHierarchyOrdinaryScanMaterial start)=
      ⟨.inl (.inl 0),texHierarchyOrdinaryScanMaterial start,fun i=>if i=0 then .right else .stay⟩:=by
    have mode : start.state=.inl (.inr (.right,2)):=congrArg Sum.inl done
    rw [mode];rfl
  have actual : out=⟨.inl (.inl 0),fun i=>start.heads i+((if i=0 then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,start.tape⟩:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderTableMaterial) (cut+1) c=_
    rw [texHierarchyPrimitiveRunAppendMaterial,run]
    exact texHierarchyOrdinaryEchoMoveStepMaterial _ start _ _ row
  have held : out.tape=mid.tape:=by rw [actual];rfl
  refine ⟨congrArg (fun v=>v.state) actual,?_,?_,?_,?_,?_,?_⟩
  · rw [actual]
    change mid.heads 0+1=c.heads 0+1
    rw [show mid.heads 0=c.heads 0 from h0]
  · rw [actual]
    change mid.heads 1+0=c.heads 1
    rw [Int.add_zero];exact h1
  · rw [actual]
    change mid.heads 2+0=c.heads 2+Int.ofNat a
    rw [Int.add_zero];exact h2
  · have words : (fun z=>out.tape (2,z))=(fun z=>mid.tape (2,z)):=by funext z;rw [held]
    rw [words];exact word
  · intro z hz;rw [held];exact ext z hz
  · intro i hi z;rw [held];exact echo i hi z

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- The literal measured whole source load on the fixed
three-tape loader. Each bit takes one actual block cycle,
then source blank takes one terminal row. All loaded block
words and entire exterior are true physical chart fields.
The full original source and unary width remain untouched. -/
theorem texHierarchyPhysicalInputLoaderWholeMaterial (a : Nat) (room : 3≤a)
    (bits : List Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (TexHierarchyPhysicalInputBlockControlMaterial⊕Unit) (Option Bool))
    (entry : c.state=.inl (.inl 0))
    (source : ∀ i, (hi:i<bits.length) → c.tape (0,c.heads 0+Int.ofNat i)=some bits[i])
    (delimiter : c.tape (0,c.heads 0+Int.ofNat bits.length)=none)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    let paid:=bits.length*(4+1+(2*a+2)+1)+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderTableMaterial) paid c
    out.state=.inr () ∧ out.heads 0=c.heads 0+Int.ofNat bits.length ∧ out.heads 1=c.heads 1 ∧
    out.heads 2=c.heads 2+Int.ofNat (a*bits.length) ∧
    (∀ i,(hi:i<bits.length) → TexHierarchyPhysicalEncodedSymbolMaterial (fun z=>out.tape (2,z))
      (c.heads 2+Int.ofNat (a*i)) (if bits[i] then 2 else 1)) ∧
    (∀ z,z<c.heads 2∨c.heads 2+Int.ofNat (a*bits.length)≤z → out.tape (2,z)=c.tape (2,z)) ∧
    (∀ i,i≠2 → ∀ z,out.tape (i,z)=c.tape (i,z)):=by
  induction bits generalizing c with
  | nil=>
    intro paid out
    have blank : c.tape (0,c.heads 0)=none:=by simpa using delimiter
    have row : texHierarchyPhysicalInputLoaderTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inr (),texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
      rw [entry]
      simp [texHierarchyPhysicalInputLoaderTableMaterial,texHierarchyOrdinaryScanMaterial,blank]
    have actual : out={c with state:=.inr ()}:=by
      have clock : paid=1:=by simp [paid]
      unfold out
      rw [clock]
      exact texHierarchyOrdinaryEchoRetagStepMaterial _ c _ row
    rw [actual]
    simp
  | cons b bits ih=>
    intro paid out
    let T:=texHierarchyPhysicalInputLoaderTableMaterial
    let cut:=4+1+(2*a+2)+1
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut c
    have bit : c.tape (0,c.heads 0)=some b:=by
      have h:=source 0 (by simp)
      simpa using h
    obtain ⟨done,h0,h1,h2,word,ext,echo⟩:=texHierarchyPhysicalInputLoaderCycleMaterial a c entry b bit width
    have source' : ∀ i,(hi:i<bits.length) → mid.tape (0,mid.heads 0+Int.ofNat i)=some bits[i]:=by
      intro i hi
      have addr : c.heads 0+1+Int.ofNat i=c.heads 0+Int.ofNat (i+1):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
      rw [h0,echo 0 (by decide),addr]
      exact source (i+1) (by simp;omega)
    have delim' : mid.tape (0,mid.heads 0+Int.ofNat bits.length)=none:=by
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
    obtain ⟨term,final0,final1,final2,words,outside,held⟩:=ih mid done source' delim' width'
    let lastPaid:=bits.length*cut+1
    let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) lastPaid mid
    have clock : paid=cut+lastPaid:=by
      dsimp [paid,cut,lastPaid]
      simp only [Nat.add_mul,Nat.one_mul]
      omega
    have actual : out=final:=by
      change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c=_
      rw [clock,texHierarchyPrimitiveRunAppendMaterial]
    have endAddr : mid.heads 2+Int.ofNat (a*bits.length)=c.heads 2+Int.ofNat (a*(b::bits).length):=by
      rw [h2]
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Int.ofNat_eq_natCast,Int.natCast_add]
      omega
    have length0 : mid.heads 0+Int.ofNat bits.length=c.heads 0+Int.ofNat ((b::bits).length):=by
      rw [h0]
      simp only [List.length_cons,Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [actual];exact term
    · rw [actual];exact final0.trans length0
    · rw [actual];exact final1.trans h1
    · rw [actual];exact final2.trans endAddr
    · intro i hi
      rw [actual]
      cases i with
      | zero=>
        have addr : c.heads 2+Int.ofNat (a*0)=c.heads 2:=by rw [Nat.mul_zero];exact Int.add_zero _
        rw [addr]
        change TexHierarchyPhysicalEncodedSymbolMaterial (fun z=>final.tape (2,z)) (c.heads 2) (if b then 2 else 1)
        unfold TexHierarchyPhysicalEncodedSymbolMaterial at word ⊢
        have small : (if b then (2:Nat) else 1)≤2:=by cases b <;> decide
        have heldCell (j : Nat) (hj:j≤(if b then (2:Nat) else 1)):
            final.tape (2,c.heads 2+Int.ofNat j)=mid.tape (2,c.heads 2+Int.ofNat j):=by
          apply outside
          left
          rw [h2]
          have less : Int.ofNat j<Int.ofNat a:=by simp only [Int.ofNat_eq_natCast];omega
          omega
        refine ⟨?_,?_⟩
        · intro j hj
          change final.tape (2,c.heads 2+Int.ofNat j)=some true
          rw [heldCell j (Nat.le_of_lt hj)]
          exact word.1 j hj
        · change final.tape (2,c.heads 2+Int.ofNat (if b then 2 else 1))≠some true
          rw [heldCell _ (Nat.le_refl _)]
          exact word.2
      | succ i=>
        have inTail : i<bits.length:=by simpa using hi
        have addr : c.heads 2+Int.ofNat (a*(i+1))=mid.heads 2+Int.ofNat (a*i):=by
          rw [h2]
          simp only [Nat.mul_add,Nat.mul_one,Int.ofNat_eq_natCast,Int.natCast_add]
          omega
        change TexHierarchyPhysicalEncodedSymbolMaterial (fun z=>final.tape (2,z)) (c.heads 2+Int.ofNat (a*(i+1)))
          (if bits[i] then 2 else 1)
        rw [addr]
        exact words i inTail
    · intro z hz
      rw [actual]
      have outsideMid : z<mid.heads 2∨mid.heads 2+Int.ofNat (a*bits.length)≤z:=by
        rcases hz with low|high
        · left;rw [h2]
          have nonneg : 0≤Int.ofNat a:=by simp only [Int.ofNat_eq_natCast];omega
          omega
        · right;rw [endAddr];exact high
      rw [outside z outsideMid]
      apply ext
      rcases hz with low|high
      · exact Or.inl low
      · right
        have far : (a:Nat)≤a*(b::bits).length:=by
          simp only [List.length_cons,Nat.mul_add,Nat.mul_one];omega
        have castFar : (Int.ofNat a)≤Int.ofNat (a*(b::bits).length):=by
          simp only [Int.ofNat_eq_natCast]
          exact Int.ofNat_le.mpr far
        have room' : 3≤Int.ofNat a:=by simp only [Int.ofNat_eq_natCast];omega
        omega
    · intro i hi z
      rw [actual,held i hi z]
      exact echo i hi z

end TwoTapes.Physical.Preparation
