module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal left-associated bank of the original selected signed
writeback: actual prefix19, stamp2, findW6, retained12, consume4,
findW6 and wall2. -/
def texActualMovingWritebackFlat51Material {a b : Nat}
    (A : Table 19 a b) (B : Table 2 a b) (C : Table 6 a b) (D : Table 12 a b)
    (E : Table 4 a b) (F : Table 6 a b) (G : Table 2 a b) : Table 51 a b :=
  let p21:=phaseSpliceTable A B (12:Fin 19) (0:Fin 2)
  let p27:=phaseSpliceTable p21 C (20:Fin 21) (0:Fin 6)
  let p39:=phaseSpliceTable p27 D (26:Fin 27) (0:Fin 12)
  let p43:=phaseSpliceTable p39 E (38:Fin 39) (0:Fin 4)
  let p49:=phaseSpliceTable p43 F (42:Fin 43) (0:Fin 6)
  phaseSpliceTable p49 G (48:Fin 49) (0:Fin 2)

/-- Same concrete rows grouped for the native first19 and native
retained32 measured run. Equality is proved rowwise below. -/
def texActualMovingWritebackGrouped51Material {a b : Nat}
    (A : Table 19 a b) (B : Table 2 a b) (C : Table 6 a b) (D : Table 12 a b)
    (E : Table 4 a b) (F : Table 6 a b) (G : Table 2 a b) : Table 51 a b :=
  let p8:=phaseSpliceTable B C (1:Fin 2) (0:Fin 6)
  let p20:=phaseSpliceTable p8 D (7:Fin 8) (0:Fin 12)
  let p24:=phaseSpliceTable p20 E (19:Fin 20) (0:Fin 4)
  let p30:=phaseSpliceTable p24 F (23:Fin 24) (0:Fin 6)
  let tail:=phaseSpliceTable p30 G (29:Fin 30) (0:Fin 2)
  phaseSpliceTable A tail (12:Fin 19) (0:Fin 32)

private theorem texActualMovingWritebackAssocRows0To8 {a b : Nat}
    (A : Table 19 a b) (B : Table 2 a b) (C : Table 6 a b) (D : Table 12 a b)
    (E : Table 4 a b) (F : Table 6 a b) (G : Table 2 a b)
    (q : Fin 51) (x : Fin a) (y : Fin b) (_lower : 0≤q.val) (upper : q.val≤8) :
    texActualMovingWritebackFlat51Material A B C D E F G q x y=texActualMovingWritebackGrouped51Material A B C D E F G q x y := by
  have rangeCases : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 ∨ q.val=4 ∨ q.val=5 ∨ q.val=6 ∨ q.val=7 ∨ q.val=8 := by omega
  rcases rangeCases with h0|h1|h2|h3|h4|h5|h6|h7|h8
  · have eq : q=(0:Fin 51) := Fin.ext h0
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(1:Fin 51) := Fin.ext h1
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(2:Fin 51) := Fin.ext h2
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(3:Fin 51) := Fin.ext h3
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(4:Fin 51) := Fin.ext h4
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(5:Fin 51) := Fin.ext h5
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(6:Fin 51) := Fin.ext h6
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(7:Fin 51) := Fin.ext h7
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(8:Fin 51) := Fin.ext h8
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]

private theorem texActualMovingWritebackAssocRows9To17 {a b : Nat}
    (A : Table 19 a b) (B : Table 2 a b) (C : Table 6 a b) (D : Table 12 a b)
    (E : Table 4 a b) (F : Table 6 a b) (G : Table 2 a b)
    (q : Fin 51) (x : Fin a) (y : Fin b) (lower : 9≤q.val) (upper : q.val≤17) :
    texActualMovingWritebackFlat51Material A B C D E F G q x y=texActualMovingWritebackGrouped51Material A B C D E F G q x y := by
  have rangeCases : q.val=9 ∨ q.val=10 ∨ q.val=11 ∨ q.val=12 ∨ q.val=13 ∨ q.val=14 ∨ q.val=15 ∨ q.val=16 ∨ q.val=17 := by omega
  rcases rangeCases with h9|h10|h11|h12|h13|h14|h15|h16|h17
  · have eq : q=(9:Fin 51) := Fin.ext h9
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(10:Fin 51) := Fin.ext h10
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(11:Fin 51) := Fin.ext h11
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(12:Fin 51) := Fin.ext h12
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(13:Fin 51) := Fin.ext h13
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(14:Fin 51) := Fin.ext h14
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(15:Fin 51) := Fin.ext h15
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(16:Fin 51) := Fin.ext h16
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(17:Fin 51) := Fin.ext h17
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]

private theorem texActualMovingWritebackAssocRows18To26 {a b : Nat}
    (A : Table 19 a b) (B : Table 2 a b) (C : Table 6 a b) (D : Table 12 a b)
    (E : Table 4 a b) (F : Table 6 a b) (G : Table 2 a b)
    (q : Fin 51) (x : Fin a) (y : Fin b) (lower : 18≤q.val) (upper : q.val≤26) :
    texActualMovingWritebackFlat51Material A B C D E F G q x y=texActualMovingWritebackGrouped51Material A B C D E F G q x y := by
  have rangeCases : q.val=18 ∨ q.val=19 ∨ q.val=20 ∨ q.val=21 ∨ q.val=22 ∨ q.val=23 ∨ q.val=24 ∨ q.val=25 ∨ q.val=26 := by omega
  rcases rangeCases with h18|h19|h20|h21|h22|h23|h24|h25|h26
  · have eq : q=(18:Fin 51) := Fin.ext h18
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode]
  · have eq : q=(19:Fin 51) := Fin.ext h19
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(20:Fin 51) := Fin.ext h20
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
  · have eq : q=(21:Fin 51) := Fin.ext h21
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
  · have eq : q=(22:Fin 51) := Fin.ext h22
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(23:Fin 51) := Fin.ext h23
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(24:Fin 51) := Fin.ext h24
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(25:Fin 51) := Fin.ext h25
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(26:Fin 51) := Fin.ext h26
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]

private theorem texActualMovingWritebackAssocRows27To35 {a b : Nat}
    (A : Table 19 a b) (B : Table 2 a b) (C : Table 6 a b) (D : Table 12 a b)
    (E : Table 4 a b) (F : Table 6 a b) (G : Table 2 a b)
    (q : Fin 51) (x : Fin a) (y : Fin b) (lower : 27≤q.val) (upper : q.val≤35) :
    texActualMovingWritebackFlat51Material A B C D E F G q x y=texActualMovingWritebackGrouped51Material A B C D E F G q x y := by
  have rangeCases : q.val=27 ∨ q.val=28 ∨ q.val=29 ∨ q.val=30 ∨ q.val=31 ∨ q.val=32 ∨ q.val=33 ∨ q.val=34 ∨ q.val=35 := by omega
  rcases rangeCases with h27|h28|h29|h30|h31|h32|h33|h34|h35
  · have eq : q=(27:Fin 51) := Fin.ext h27
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
  · have eq : q=(28:Fin 51) := Fin.ext h28
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(29:Fin 51) := Fin.ext h29
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(30:Fin 51) := Fin.ext h30
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(31:Fin 51) := Fin.ext h31
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(32:Fin 51) := Fin.ext h32
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(33:Fin 51) := Fin.ext h33
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(34:Fin 51) := Fin.ext h34
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(35:Fin 51) := Fin.ext h35
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem texActualMovingWritebackAssocRows36To44 {a b : Nat}
    (A : Table 19 a b) (B : Table 2 a b) (C : Table 6 a b) (D : Table 12 a b)
    (E : Table 4 a b) (F : Table 6 a b) (G : Table 2 a b)
    (q : Fin 51) (x : Fin a) (y : Fin b) (lower : 36≤q.val) (upper : q.val≤44) :
    texActualMovingWritebackFlat51Material A B C D E F G q x y=texActualMovingWritebackGrouped51Material A B C D E F G q x y := by
  have rangeCases : q.val=36 ∨ q.val=37 ∨ q.val=38 ∨ q.val=39 ∨ q.val=40 ∨ q.val=41 ∨ q.val=42 ∨ q.val=43 ∨ q.val=44 := by omega
  rcases rangeCases with h36|h37|h38|h39|h40|h41|h42|h43|h44
  · have eq : q=(36:Fin 51) := Fin.ext h36
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(37:Fin 51) := Fin.ext h37
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(38:Fin 51) := Fin.ext h38
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
  · have eq : q=(39:Fin 51) := Fin.ext h39
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
  · have eq : q=(40:Fin 51) := Fin.ext h40
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(41:Fin 51) := Fin.ext h41
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(42:Fin 51) := Fin.ext h42
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
  · have eq : q=(43:Fin 51) := Fin.ext h43
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
  · have eq : q=(44:Fin 51) := Fin.ext h44
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem texActualMovingWritebackAssocRows45To50 {a b : Nat}
    (A : Table 19 a b) (B : Table 2 a b) (C : Table 6 a b) (D : Table 12 a b)
    (E : Table 4 a b) (F : Table 6 a b) (G : Table 2 a b)
    (q : Fin 51) (x : Fin a) (y : Fin b) (lower : 45≤q.val) (_upper : q.val≤50) :
    texActualMovingWritebackFlat51Material A B C D E F G q x y=texActualMovingWritebackGrouped51Material A B C D E F G q x y := by
  have rangeCases : q.val=45 ∨ q.val=46 ∨ q.val=47 ∨ q.val=48 ∨ q.val=49 ∨ q.val=50 := by omega
  rcases rangeCases with h45|h46|h47|h48|h49|h50
  · have eq : q=(45:Fin 51) := Fin.ext h45
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(46:Fin 51) := Fin.ext h46
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(47:Fin 51) := Fin.ext h47
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceOldMode,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(48:Fin 51) := Fin.ext h48
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceNewMode ,←Nat.add_assoc]
  · have eq : q=(49:Fin 51) := Fin.ext h49
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceNewMode ,←Nat.add_assoc]
  · have eq : q=(50:Fin 51) := Fin.ext h50
    simp (config := { decide := true }) [eq,texActualMovingWritebackFlat51Material,texActualMovingWritebackGrouped51Material,
      phaseSpliceTable,phaseSpliceNewMode ,←Nat.add_assoc]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Literal all 51 rows agree with the measured grouping; no
replacement controller or extra launch row is introduced. -/
theorem texActualMovingWritebackLane51AssociationMaterial {a b : Nat}
    (A : Table 19 a b) (B : Table 2 a b) (C : Table 6 a b) (D : Table 12 a b)
    (E : Table 4 a b) (F : Table 6 a b) (G : Table 2 a b) :
    texActualMovingWritebackFlat51Material A B C D E F G=texActualMovingWritebackGrouped51Material A B C D E F G := by
  funext q x y
  by_cases h0:q.val≤8
  · exact texActualMovingWritebackAssocRows0To8 A B C D E F G q x y (by omega) h0
  · by_cases h1:q.val≤17
    · exact texActualMovingWritebackAssocRows9To17 A B C D E F G q x y (by omega) h1
    · by_cases h2:q.val≤26
      · exact texActualMovingWritebackAssocRows18To26 A B C D E F G q x y (by omega) h2
      · by_cases h3:q.val≤35
        · exact texActualMovingWritebackAssocRows27To35 A B C D E F G q x y (by omega) h3
        · by_cases h4:q.val≤44
          · exact texActualMovingWritebackAssocRows36To44 A B C D E F G q x y (by omega) h4
          · exact texActualMovingWritebackAssocRows45To50 A B C D E F G q x y (by omega) (by have h:=q.isLt; omega)

end TwoTapes.Physical.Preparation
