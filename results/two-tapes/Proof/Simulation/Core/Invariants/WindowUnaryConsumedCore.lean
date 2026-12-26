module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Appendix A, Initialize a frame (1554–1566). The protected unary
header has first/last marks on the actual positive token cells. The
new consumed flag is scratch, never a header bit or a ruler bit. -/
structure UnaryCountCodec (a b pa pb : Nat) where
  keepA : Fin a → Fin pa
  keepB : Fin b → Fin pb
  token : Fin pb → Bool
  first : Fin pb → Bool
  last : Fin pb → Bool
  consumed : Fin b → Bool
  putCount : Fin b → Bool → Fin b
  countRead : ∀ y v, consumed (putCount y v) = v
  countKeep : ∀ y v, keepB (putCount y v) = keepB y
  singleA : Fin a → Fin a
  singleB : Fin b → Fin b
  seedKeepA : ∀ x, keepA (singleA x) = keepA x
  seedKeepB : ∀ y, keepB (singleB y) = keepB y
  seedCount : ∀ y, consumed (singleB y) = consumed y

def unaryCountAddress (B : Int) (i : Nat) : Int := B + Int.ofNat i

/-- Stronger concrete header ABI than the initial one-token bootstrap:
both endpoints are on the actual authorized tokens. No assertion is
made about cell B+s. -/
def unaryCountHeader {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (y : Int → Fin b) (B : Int) (s : Nat) : Prop :=
  ∀ i : Nat, i < s →
    let c := U.keepB (y (unaryCountAddress B i))
    U.token c = true ∧ U.first c = decide (i = 0) ∧ U.last c = decide (i+1 = s)

def unaryCountProgress {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (y : Int → Fin b) (B : Int) (s j : Nat) : Prop :=
  ∀ i : Nat, i < s → U.consumed (y (unaryCountAddress B i)) = decide (i < j)

def unaryCountPose {a b : Nat} (c : Configuration 21 a b)
    (q : Fin 21) (P : Int) : Configuration 21 a b :=
  ⟨q,c.tapeA,c.tapeB,c.headA,P⟩

def unaryCountPick (onA : Bool) : Fin 21 := if onA then 4 else 5

def unaryCountBank (onA : Bool) : Fin 21 := if onA then 11 else 16

/-- Physically switch on the true final row of a doubling bank.
A→B bank states 0..4 are 11..15; B→A are 16..20.
Old bank terminal 5 routes directly to the opposite token picker.
This is a row installation, not an extra run or a free head move. -/
def unaryCountBankMode (onA : Bool) (q : Fin 6) : Fin 21 :=
  if q = 5 then unaryCountPick (!onA)
  else Fin.ofNat 21 ((if onA then 11 else 16) + q.val)

def unaryCountBankPose {a b : Nat} (onA : Bool) (c : Configuration 6 a b) :
    Configuration 21 a b :=
  ⟨unaryCountBankMode onA c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- 0/1 clear/count parity; 2/3 return and seed; 4/5 pick an
unconsumed token; 6/7 return for a real double; 8 final return;
9 quiet; 10 fail closed. Either actual doubling table is dispatched
in the remaining states with both tape actions unchanged. -/
def unaryCountTable {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) : Table 21 a b :=
  fun q x y =>
    let h := U.keepB y
    if q.val < 9 then
      if U.token h = true then
        match q.val with
        | 0 =>
          let w := U.putCount y false
          if U.last h = true then ⟨3,x,w,.stay,.stay⟩
          else ⟨1,x,w,.stay,.right⟩
        | 1 =>
          let w := U.putCount y false
          if U.last h = true then ⟨2,x,w,.stay,.stay⟩
          else ⟨0,x,w,.stay,.right⟩
        | 2 =>
          if U.first h = true then ⟨5,x,U.singleB y,.stay,.stay⟩
          else ⟨2,x,y,.stay,.left⟩
        | 3 =>
          if U.first h = true then ⟨4,U.singleA x,y,.stay,.stay⟩
          else ⟨3,x,y,.stay,.left⟩
        | 4 =>
          if U.consumed y = false then ⟨6,x,U.putCount y true,.stay,.stay⟩
          else if U.last h = true then ⟨8,x,y,.stay,.stay⟩
          else ⟨4,x,y,.stay,.right⟩
        | 5 =>
          if U.consumed y = false then ⟨7,x,U.putCount y true,.stay,.stay⟩
          else if U.last h = true then ⟨8,x,y,.stay,.stay⟩
          else ⟨5,x,y,.stay,.right⟩
        | 6 =>
          if U.first h = true then ⟨11,x,y,.stay,.stay⟩
          else ⟨6,x,y,.stay,.left⟩
        | 7 =>
          if U.first h = true then ⟨16,x,y,.stay,.stay⟩
          else ⟨7,x,y,.stay,.left⟩
        | _ =>
          if U.first h = true then ⟨9,x,y,.stay,.stay⟩
          else ⟨8,x,y,.stay,.left⟩
      else ⟨10,x,y,.stay,.stay⟩
    else if q.val < 11 then ⟨q,x,y,.stay,.stay⟩
    else
      let onA := decide (q.val < 16)
      let raw := Fin.ofNat 6 (q.val - if onA then 11 else 16)
      let r := (if onA then ab else ba) raw x y
      ⟨unaryCountBankMode onA r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩

def unaryCountClearMode (j : Nat) : Fin 21 := if j % 2 = 0 then 0 else 1

def unaryCountRewindMode (s : Nat) : Fin 21 := if s % 2 = 0 then 2 else 3

def unaryCountSeedOnA (s : Nat) : Bool := decide (s % 2 = 1)

def unaryCountMarkClock : Nat → Nat
  | 0 => 0
  | n+1 => unaryCountMarkClock n + (2*n+2)

def unaryCountOverhead (s : Nat) : Nat :=
  2*s + unaryCountMarkClock s + 2*s

end TwoTapes.Physical.Preparation
