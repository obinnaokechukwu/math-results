module
public import WindowPhysicalConservativePhaseSplice
public import WindowTexOriginalActualFitStickySplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original literal flattened shift bank, abstracting only its five
already fixed local finite tables. The terminal offsets are the
exact paper construction's 12, 34, 4, 9, 14 state ranges. -/
def texActualShiftFlat73Material {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) : Table 73 a b :=
  let a46:=phaseSpliceTable A B (11:Fin 12) (0:Fin 34)
  let a50:=phaseSpliceTable a46 C (45:Fin 46) (0:Fin 4)
  let a59:=phaseSpliceTable a50 D (49:Fin 50) (0:Fin 9)
  texOriginalActualFitStickySplice a59 E (54:Fin 59) (58:Fin 59) (0:Fin 14) (0:Fin 14)

/-- Same rows grouped into the measured prefix12, middle38 and
tail23 banks. This definition alone does not claim equality. -/
def texActualShiftGrouped73Material {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) : Table 73 a b :=
  let middle:=phaseSpliceTable B C (33:Fin 34) (0:Fin 4)
  let tail:=texOriginalActualFitStickySplice D E (4:Fin 9) (8:Fin 9) (0:Fin 14) (0:Fin 14)
  let a50:=phaseSpliceTable A middle (11:Fin 12) (0:Fin 38)
  phaseSpliceTable a50 tail (49:Fin 50) (0:Fin 23)

private theorem texActualShiftAssocRows0To11 {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) (q : Fin 73) (x : Fin a) (y : Fin b)
    (_lower : 0≤q.val) (upper : q.val≤11) :
    texActualShiftFlat73Material A B C D E q x y=texActualShiftGrouped73Material A B C D E q x y := by
  have rangeCases : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 ∨ q.val=4 ∨ q.val=5 ∨ q.val=6 ∨ q.val=7 ∨ q.val=8 ∨ q.val=9 ∨ q.val=10 ∨ q.val=11 := by omega
  rcases rangeCases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11
  · have eq : q=(0:Fin 73) := Fin.ext h0
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(1:Fin 73) := Fin.ext h1
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(2:Fin 73) := Fin.ext h2
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(3:Fin 73) := Fin.ext h3
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(4:Fin 73) := Fin.ext h4
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(5:Fin 73) := Fin.ext h5
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(6:Fin 73) := Fin.ext h6
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(7:Fin 73) := Fin.ext h7
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(8:Fin 73) := Fin.ext h8
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(9:Fin 73) := Fin.ext h9
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(10:Fin 73) := Fin.ext h10
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode]
  · have eq : q=(11:Fin 73) := Fin.ext h11
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]

private theorem texActualShiftAssocRows12To23 {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) (q : Fin 73) (x : Fin a) (y : Fin b)
    (lower : 12≤q.val) (upper : q.val≤23) :
    texActualShiftFlat73Material A B C D E q x y=texActualShiftGrouped73Material A B C D E q x y := by
  have rangeCases : q.val=12 ∨ q.val=13 ∨ q.val=14 ∨ q.val=15 ∨ q.val=16 ∨ q.val=17 ∨ q.val=18 ∨ q.val=19 ∨ q.val=20 ∨ q.val=21 ∨ q.val=22 ∨ q.val=23 := by omega
  rcases rangeCases with h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23
  · have eq : q=(12:Fin 73) := Fin.ext h12
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(13:Fin 73) := Fin.ext h13
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(14:Fin 73) := Fin.ext h14
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(15:Fin 73) := Fin.ext h15
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(16:Fin 73) := Fin.ext h16
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(17:Fin 73) := Fin.ext h17
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(18:Fin 73) := Fin.ext h18
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(19:Fin 73) := Fin.ext h19
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(20:Fin 73) := Fin.ext h20
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(21:Fin 73) := Fin.ext h21
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(22:Fin 73) := Fin.ext h22
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(23:Fin 73) := Fin.ext h23
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]

private theorem texActualShiftAssocRows24To35 {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) (q : Fin 73) (x : Fin a) (y : Fin b)
    (lower : 24≤q.val) (upper : q.val≤35) :
    texActualShiftFlat73Material A B C D E q x y=texActualShiftGrouped73Material A B C D E q x y := by
  have rangeCases : q.val=24 ∨ q.val=25 ∨ q.val=26 ∨ q.val=27 ∨ q.val=28 ∨ q.val=29 ∨ q.val=30 ∨ q.val=31 ∨ q.val=32 ∨ q.val=33 ∨ q.val=34 ∨ q.val=35 := by omega
  rcases rangeCases with h24|h25|h26|h27|h28|h29|h30|h31|h32|h33|h34|h35
  · have eq : q=(24:Fin 73) := Fin.ext h24
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(25:Fin 73) := Fin.ext h25
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(26:Fin 73) := Fin.ext h26
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(27:Fin 73) := Fin.ext h27
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(28:Fin 73) := Fin.ext h28
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(29:Fin 73) := Fin.ext h29
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(30:Fin 73) := Fin.ext h30
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(31:Fin 73) := Fin.ext h31
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(32:Fin 73) := Fin.ext h32
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(33:Fin 73) := Fin.ext h33
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(34:Fin 73) := Fin.ext h34
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(35:Fin 73) := Fin.ext h35
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]

private theorem texActualShiftAssocRows36To45 {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) (q : Fin 73) (x : Fin a) (y : Fin b)
    (lower : 36≤q.val) (upper : q.val≤45) :
    texActualShiftFlat73Material A B C D E q x y=texActualShiftGrouped73Material A B C D E q x y := by
  have rangeCases : q.val=36 ∨ q.val=37 ∨ q.val=38 ∨ q.val=39 ∨ q.val=40 ∨ q.val=41 ∨ q.val=42 ∨ q.val=43 ∨ q.val=44 ∨ q.val=45 := by omega
  rcases rangeCases with h36|h37|h38|h39|h40|h41|h42|h43|h44|h45
  · have eq : q=(36:Fin 73) := Fin.ext h36
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(37:Fin 73) := Fin.ext h37
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(38:Fin 73) := Fin.ext h38
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(39:Fin 73) := Fin.ext h39
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(40:Fin 73) := Fin.ext h40
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(41:Fin 73) := Fin.ext h41
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(42:Fin 73) := Fin.ext h42
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(43:Fin 73) := Fin.ext h43
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(44:Fin 73) := Fin.ext h44
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(45:Fin 73) := Fin.ext h45
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode,←Nat.add_assoc]

private theorem texActualShiftAssocRows46To49 {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) (q : Fin 73) (x : Fin a) (y : Fin b)
    (lower : 46≤q.val) (upper : q.val≤49) :
    texActualShiftFlat73Material A B C D E q x y=texActualShiftGrouped73Material A B C D E q x y := by
  have rangeCases : q.val=46 ∨ q.val=47 ∨ q.val=48 ∨ q.val=49 := by omega
  rcases rangeCases with h46|h47|h48|h49
  · have eq : q=(46:Fin 73) := Fin.ext h46
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode,←Nat.add_assoc]
  · have eq : q=(47:Fin 73) := Fin.ext h47
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(48:Fin 73) := Fin.ext h48
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(49:Fin 73) := Fin.ext h49
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]

private theorem texActualShiftAssocRows50To58 {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) (q : Fin 73) (x : Fin a) (y : Fin b)
    (lower : 50≤q.val) (upper : q.val≤58) :
    texActualShiftFlat73Material A B C D E q x y=texActualShiftGrouped73Material A B C D E q x y := by
  have rangeCases : q.val=50 ∨ q.val=51 ∨ q.val=52 ∨ q.val=53 ∨ q.val=54 ∨ q.val=55 ∨ q.val=56 ∨ q.val=57 ∨ q.val=58 := by omega
  rcases rangeCases with h50|h51|h52|h53|h54|h55|h56|h57|h58
  · have eq : q=(50:Fin 73) := Fin.ext h50
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(51:Fin 73) := Fin.ext h51
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(52:Fin 73) := Fin.ext h52
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(53:Fin 73) := Fin.ext h53
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(54:Fin 73) := Fin.ext h54
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]
  · have eq : q=(55:Fin 73) := Fin.ext h55
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(56:Fin 73) := Fin.ext h56
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(57:Fin 73) := Fin.ext h57
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceOldMode,phaseSpliceNewMode]
  · have eq : q=(58:Fin 73) := Fin.ext h58
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]

private theorem texActualShiftAssocRows59To72 {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) (q : Fin 73) (x : Fin a) (y : Fin b)
    (lower : 59≤q.val) (_upper : q.val≤72) :
    texActualShiftFlat73Material A B C D E q x y=texActualShiftGrouped73Material A B C D E q x y := by
  have rangeCases : q.val=59 ∨ q.val=60 ∨ q.val=61 ∨ q.val=62 ∨ q.val=63 ∨ q.val=64 ∨ q.val=65 ∨ q.val=66 ∨ q.val=67 ∨ q.val=68 ∨ q.val=69 ∨ q.val=70 ∨ q.val=71 ∨ q.val=72 := by omega
  rcases rangeCases with h59|h60|h61|h62|h63|h64|h65|h66|h67|h68|h69|h70|h71|h72
  · have eq : q=(59:Fin 73) := Fin.ext h59
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]
  · have eq : q=(60:Fin 73) := Fin.ext h60
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(61:Fin 73) := Fin.ext h61
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(62:Fin 73) := Fin.ext h62
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(63:Fin 73) := Fin.ext h63
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(64:Fin 73) := Fin.ext h64
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(65:Fin 73) := Fin.ext h65
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(66:Fin 73) := Fin.ext h66
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(67:Fin 73) := Fin.ext h67
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(68:Fin 73) := Fin.ext h68
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(69:Fin 73) := Fin.ext h69
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(70:Fin 73) := Fin.ext h70
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(71:Fin 73) := Fin.ext h71
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · have eq : q=(72:Fin 73) := Fin.ext h72
    simp (config := { decide := true }) [eq,texActualShiftFlat73Material,texActualShiftGrouped73Material,
      phaseSpliceTable,texOriginalActualFitStickySplice,phaseSpliceNewMode,←Nat.add_assoc]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Explicit row equality for every finite control and arbitrary
scanned words, with no premise on any component row's data or
motions. This also checks both selected sticky terminal offsets.
Equality of the entire instructions, not just their costs, is
required before replacing grouping in the measured proof. -/
theorem texActualShiftFlatGroupedRowMaterial {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) (q : Fin 73) (x : Fin a) (y : Fin b) :
    texActualShiftFlat73Material A B C D E q x y=texActualShiftGrouped73Material A B C D E q x y := by
  have bound := q.isLt
  by_cases h0 : q.val≤11
  · exact texActualShiftAssocRows0To11 A B C D E q x y (by omega) h0
  ·
    by_cases h1 : q.val≤23
    · exact texActualShiftAssocRows12To23 A B C D E q x y (by omega) h1
    ·
      by_cases h2 : q.val≤35
      · exact texActualShiftAssocRows24To35 A B C D E q x y (by omega) h2
      ·
        by_cases h3 : q.val≤45
        · exact texActualShiftAssocRows36To45 A B C D E q x y (by omega) h3
        ·
          by_cases h4 : q.val≤49
          · exact texActualShiftAssocRows46To49 A B C D E q x y (by omega) h4
          ·
            by_cases h5 : q.val≤58
            · exact texActualShiftAssocRows50To58 A B C D E q x y (by omega) h5
            ·
              exact texActualShiftAssocRows59To72 A B C D E q x y (by omega) (by omega)

theorem texActualShiftFlatGroupedTableMaterial {a b : Nat}
    (A : Table 12 a b) (B : Table 34 a b) (C : Table 4 a b)
    (D : Table 9 a b) (E : Table 14 a b) :
    texActualShiftFlat73Material A B C D E=texActualShiftGrouped73Material A B C D E := by
  funext q x y
  exact texActualShiftFlatGroupedRowMaterial A B C D E q x y

end TwoTapes.Physical.Preparation
