module

public import WindowUnaryConsumedCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Physical rows on a verified token, independent of all doubling
proofs and of all accumulated run clocks. -/
theorem unaryCountSkipRow {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (ab ba : Table 6 a b)
    (onA : Bool) (x : Fin a) (y : Fin b)
    (token : U.token (U.keepB y) = true)
    (used : U.consumed y = true)
    (notLast : U.last (U.keepB y) = false) :
    unaryCountTable U ab ba (unaryCountPick onA) x y =
      ⟨unaryCountPick onA,x,y,.stay,.right⟩ := by
  cases onA <;> simp [unaryCountTable,unaryCountPick,token,used,notLast] <;> rfl

def unaryCountReturn (onA : Bool) : Fin 21 := if onA then 6 else 7

theorem unaryCountMarkRow {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (ab ba : Table 6 a b)
    (onA : Bool) (x : Fin a) (y : Fin b)
    (token : U.token (U.keepB y) = true)
    (unused : U.consumed y = false) :
    unaryCountTable U ab ba (unaryCountPick onA) x y =
      ⟨unaryCountReturn onA,x,U.putCount y true,.stay,.stay⟩ := by
  cases onA <;> simp [unaryCountTable,unaryCountPick,unaryCountReturn,token,unused] <;> rfl

theorem unaryCountExhaustRow {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (ab ba : Table 6 a b)
    (onA : Bool) (x : Fin a) (y : Fin b)
    (token : U.token (U.keepB y) = true)
    (used : U.consumed y = true)
    (last : U.last (U.keepB y) = true) :
    unaryCountTable U ab ba (unaryCountPick onA) x y =
      ⟨8,x,y,.stay,.stay⟩ := by
  cases onA <;> simp [unaryCountTable,unaryCountPick,token,used,last] <;> rfl

theorem unaryCountReturnRow {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (ab ba : Table 6 a b)
    (onA : Bool) (x : Fin a) (y : Fin b)
    (token : U.token (U.keepB y) = true) :
    unaryCountTable U ab ba (unaryCountReturn onA) x y =
      if U.first (U.keepB y) = true then
        ⟨unaryCountBank onA,x,y,.stay,.stay⟩
      else ⟨unaryCountReturn onA,x,y,.stay,.left⟩ := by
  cases onA <;> simp [unaryCountTable,unaryCountReturn,unaryCountBank,token] <;> rfl

theorem unaryCountFinishRow {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (ab ba : Table 6 a b)
    (x : Fin a) (y : Fin b) (token : U.token (U.keepB y) = true) :
    unaryCountTable U ab ba 8 x y =
      if U.first (U.keepB y) = true then ⟨9,x,y,.stay,.stay⟩
      else ⟨8,x,y,.stay,.left⟩ := by
  have localMode : (8 : Fin 21).val<9 := by decide
  unfold unaryCountTable
  dsimp only
  rw [ite_eq_left localMode,ite_eq_left token]; rfl

theorem unaryCountClearRow {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (ab ba : Table 6 a b)
    (x : Fin a) (y : Fin b) (token : U.token (U.keepB y) = true)
    (j s : Nat) (last : U.last (U.keepB y) = decide (j+1=s)) :
    unaryCountTable U ab ba (unaryCountClearMode j) x y =
      ⟨(if j+1=s then unaryCountRewindMode s else unaryCountClearMode (j+1)),
         x,U.putCount y false,.stay,(if j+1=s then .stay else .right)⟩ := by
  have sides : j%2=0 ∨ j%2=1 := by omega
  by_cases done : j+1=s
  · rcases sides with even | odd
    · have next : s%2=1 := by omega
      simp [unaryCountTable,unaryCountClearMode,unaryCountRewindMode,token,last,done,even,next]
    · have next : s%2=0 := by omega
      simp [unaryCountTable,unaryCountClearMode,unaryCountRewindMode,token,last,done,odd,next]
  · rcases sides with even | odd
    · have next : (j+1)%2=1 := by omega
      simp [unaryCountTable,unaryCountClearMode,token,last,done,even,next]
    · have next : (j+1)%2=0 := by omega
      simp [unaryCountTable,unaryCountClearMode,token,last,done,odd,next]

theorem unaryCountSeedRow {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (ab ba : Table 6 a b)
    (x : Fin a) (y : Fin b) (token : U.token (U.keepB y) = true) (s : Nat) :
    unaryCountTable U ab ba (unaryCountRewindMode s) x y =
      if U.first (U.keepB y) = true then
        ⟨unaryCountPick (unaryCountSeedOnA s),
          (if unaryCountSeedOnA s then U.singleA x else x),
          (if unaryCountSeedOnA s then y else U.singleB y),.stay,.stay⟩
      else ⟨unaryCountRewindMode s,x,y,.stay,.left⟩ := by
  have sides : s%2=0 ∨ s%2=1 := by omega
  rcases sides with even | odd
  · simp [unaryCountTable,unaryCountRewindMode,unaryCountPick,unaryCountSeedOnA,token,even]
  · simp [unaryCountTable,unaryCountRewindMode,unaryCountPick,unaryCountSeedOnA,token,odd]; rfl

end TwoTapes.Physical.Preparation
