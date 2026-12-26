module
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

structure TexActualRootHeaderWriterMaterial (b : Nat) (β : Type) where
  token : Fin b→Bool
  first : Fin b→Bool
  last : Fin b→Bool
  put : Fin b→Bool→Bool→Fin b
  keep : Fin b→β
  exact : ∀ w f l,token (put w f l)=true ∧ first (put w f l)=f ∧ last (put w f l)=l ∧ keep (put w f l)=keep w

/-- Fixed five physical states for one epoch exponent growth.
The branch is the actual token at D0−1, not an externally
supplied exponent. Otherwise seek the old first marker, clear
its first bit, write a new physical first cell, return to D0
through the old last. The old last is not reinterpreted. -/
def texActualRootUnaryHeaderGrowthTableMaterial {a b : Nat} {β : Type}
    (C : TexActualRootHeaderWriterMaterial b β) : Table 5 a b :=
  fun q x y=>
    if q=0 then ⟨1,x,y,.stay,.left⟩
    else if q=1 then
      if !C.token y then ⟨4,x,C.put y true true,.stay,.right⟩
      else if C.first y then ⟨2,x,C.put y false (C.last y),.stay,.left⟩
      else ⟨1,x,y,.stay,.left⟩
    else if q=2 then ⟨3,x,C.put y true false,.stay,.right⟩
    else if q=3 then
      if C.last y then ⟨4,x,y,.stay,.right⟩ else ⟨3,x,y,.stay,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

private theorem texRootHeaderOverwriteEcho {a : Nat} (A : Int→Fin a) (z : Int) :
    overwrite A z (A z)=A :=by
  funext x
  by_cases eq : x=z <;> simp [overwrite,eq]

theorem texActualRootUnaryHeaderGrowthStartRowMaterial {a b : Nat} {β : Type} (C : TexActualRootHeaderWriterMaterial b β)
    (A : Int→Fin a) (B : Int→Fin b) (u v : Int) :
    step (texActualRootUnaryHeaderGrowthTableMaterial C) (⟨0,A,B,u,v⟩ : Configuration 5 a b)=
      ⟨1,A,B,u,v-1⟩ :=by
  unfold step
  simp [texActualRootUnaryHeaderGrowthTableMaterial,Motion.delta,texRootHeaderOverwriteEcho,Int.sub_eq_add_neg]

theorem texActualRootUnaryHeaderGrowthEmptyRowMaterial {a b : Nat} {β : Type} (C : TexActualRootHeaderWriterMaterial b β)
    (A : Int→Fin a) (B : Int→Fin b) (u v : Int) (empty : C.token (B v)=false) :
    step (texActualRootUnaryHeaderGrowthTableMaterial C) (⟨1,A,B,u,v⟩ : Configuration 5 a b)=
      ⟨4,A,overwrite B v (C.put (B v) true true),u,v+1⟩ :=by
  unfold step
  simp [texActualRootUnaryHeaderGrowthTableMaterial,Motion.delta,empty,texRootHeaderOverwriteEcho]

theorem texActualRootUnaryHeaderGrowthLeftRowMaterial {a b : Nat} {β : Type} (C : TexActualRootHeaderWriterMaterial b β)
    (A : Int→Fin a) (B : Int→Fin b) (u v : Int)
    (token : C.token (B v)=true) (interior : C.first (B v)=false) :
    step (texActualRootUnaryHeaderGrowthTableMaterial C) (⟨1,A,B,u,v⟩ : Configuration 5 a b)=
      ⟨1,A,B,u,v-1⟩ :=by
  unfold step
  simp [texActualRootUnaryHeaderGrowthTableMaterial,Motion.delta,token,interior,texRootHeaderOverwriteEcho,Int.sub_eq_add_neg]

theorem texActualRootUnaryHeaderGrowthFirstRowMaterial {a b : Nat} {β : Type} (C : TexActualRootHeaderWriterMaterial b β)
    (A : Int→Fin a) (B : Int→Fin b) (u v : Int)
    (token : C.token (B v)=true) (first : C.first (B v)=true) :
    step (texActualRootUnaryHeaderGrowthTableMaterial C) (⟨1,A,B,u,v⟩ : Configuration 5 a b)=
      ⟨2,A,overwrite B v (C.put (B v) false (C.last (B v))),u,v-1⟩ :=by
  unfold step
  simp [texActualRootUnaryHeaderGrowthTableMaterial,Motion.delta,token,first,texRootHeaderOverwriteEcho,Int.sub_eq_add_neg]

theorem texActualRootUnaryHeaderGrowthAuthorRowMaterial {a b : Nat} {β : Type} (C : TexActualRootHeaderWriterMaterial b β)
    (A : Int→Fin a) (B : Int→Fin b) (u v : Int) :
    step (texActualRootUnaryHeaderGrowthTableMaterial C) (⟨2,A,B,u,v⟩ : Configuration 5 a b)=
      ⟨3,A,overwrite B v (C.put (B v) true false),u,v+1⟩ :=by
  unfold step
  simp [texActualRootUnaryHeaderGrowthTableMaterial,Motion.delta,texRootHeaderOverwriteEcho]

theorem texActualRootUnaryHeaderGrowthReturnRowMaterial {a b : Nat} {β : Type} (C : TexActualRootHeaderWriterMaterial b β)
    (A : Int→Fin a) (B : Int→Fin b) (u v : Int) :
    step (texActualRootUnaryHeaderGrowthTableMaterial C) (⟨3,A,B,u,v⟩ : Configuration 5 a b)=
      ⟨if C.last (B v) then 4 else 3,A,B,u,v+1⟩ :=by
  unfold step
  by_cases endCell : C.last (B v)=true <;>
    simp [texActualRootUnaryHeaderGrowthTableMaterial,Motion.delta,endCell,texRootHeaderOverwriteEcho]

end TwoTapes.Physical.Preparation
