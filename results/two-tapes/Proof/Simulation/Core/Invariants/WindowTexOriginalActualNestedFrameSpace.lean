module
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A fixed expanded station and moving sleeve still preserves the
paper's recursive linear-space grant. The local area is genuine:
header s, 4L+1 parent stationary cells and (n+2)m window/saved/
sign/arithmetic cells. Child starts at Bc and owns its actual
smaller S*m cells. No runtime-dependent alphabet or space factor. -/
theorem texOriginalActualNestedFrameSpace (A1 Bp Bc Aj:Int)
    (s L m b j K n:Nat)(mp:0<m)(arity:2≤b)(scale:L=b*m)(sLe:s≤L)
    (live:j<b)(kp:8≤K)
    (layout:Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(n+2)*m))
    (aLayout:Aj=A1+Int.ofNat (j*(K*m))):
    let S:=n+15
    A1≤Aj∧Aj+Int.ofNat (K*m)≤A1+Int.ofNat (K*L)∧
    Bp<Bc-1∧Bc+Int.ofNat (S*m)≤Bp+Int.ofNat (S*L)∧
    Bp≤Bc-1∧Bc-1<Bp+Int.ofNat (S*L)∧
    A1+Int.ofNat (6*m)<A1+Int.ofNat (K*L) :=by
  intro S
  have two:2*m≤L:=by rw [scale]; exact Nat.mul_le_mul_right _ arity
  have lpos:0<L:=by omega
  have spread:(n+10)*(2*m)≤(n+10)*L:=Nat.mul_le_mul_left _ two
  have spreadEq:(n+10)*(2*m)=(n+2)*m+(n+15)*m+3*m:=by ring
  have totalEq:S*L=5*L+(n+10)*L:=by dsimp [S]; ring
  have total:s+(4*L+1+(n+2)*m)+S*m≤S*L:=by
    dsimp [S] at totalEq ⊢
    omega
  have slotsRoom:(j+1)*(K*m)≤b*(K*m):=Nat.mul_le_mul_right _ (by omega)
  have slotEq:(j+1)*(K*m)=j*(K*m)+K*m:=by rw [Nat.add_mul,Nat.one_mul]
  have allEq:b*(K*m)=K*L:=by rw [scale]; ac_rfl
  have stageRoom:8*m≤K*m:=Nat.mul_le_mul_right _ kp
  have frameRoom:K*m≤K*L:=Nat.mul_le_mul_left _ (by omega)
  simp only [Int.ofNat_eq_natCast] at layout aLayout ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [aLayout]; omega
  · rw [aLayout]
    rw [slotEq,allEq] at slotsRoom
    omega
  · rw [layout]; omega
  · rw [layout]
    omega
  · rw [layout]; omega
  · rw [layout]
    have h:0<S*m:=Nat.mul_pos (by dsimp [S]; omega) mp
    omega
  · omega

/-- The child inherits the actual parent's read/write lease through
literal half-open address containment. The one caller-peek cell
belongs to the parent, not the strict child. -/
theorem texOriginalActualNestedFrameGrants
    (A1 Bp Aj Bc:Int)(L m K S:Nat)
    (spaceA:A1≤Aj∧Aj+Int.ofNat (K*m)≤A1+Int.ofNat (K*L))
    (spaceB:Bp<Bc-1∧Bc+Int.ofNat (S*m)≤Bp+Int.ofNat (S*L))
    (ownsA ownsB writesA writesB:Int→Prop)
    (leaseA:∀z,A1≤z→z<A1+Int.ofNat (K*L) → ownsA z∧writesA z)
    (leaseB:∀z,Bp≤z→z<Bp+Int.ofNat (S*L) → ownsB z∧writesB z):
    (∀z,Aj≤z→z<Aj+Int.ofNat (K*m) → ownsA z∧writesA z)∧
    (∀z,Bc≤z→z<Bc+Int.ofNat (S*m) → ownsB z∧writesB z)∧
    (0<m→0<S → ownsB (Bc-1)∧writesB (Bc-1)):=by
  simp only [Int.ofNat_eq_natCast] at spaceA spaceB leaseA leaseB ⊢
  refine ⟨?_,?_,?_⟩
  · intro z lo hi; exact leaseA z (by omega) (by omega)
  · intro z lo hi; exact leaseB z (by omega) (by omega)
  · intro mp sp
    have h:0<S*m:=Nat.mul_pos sp mp
    exact leaseB (Bc-1) (by omega) (by omega)

/-- Exact canonical child cursor from the already measured earlier
child clocks. The source interval and driver credit are inherited,
not independently sampled. -/
theorem texOriginalActualNestedSourceInterval
    {Cmd:Type}(source:Nat→Option Cmd)(epochStart row slots L m j cursor ordinal childCursor childOrdinal:Nat)
    (width:L=slots*m)(live:j<slots)
    (rootCursor:cursor=epochStart+row*L)(credit:cursor≤ordinal+1)
    (arrivedCursor:childCursor=cursor+j*m)(arrivedOrdinal:childOrdinal=ordinal+j*m)
    (available:∀i<L,∃cmd,source (cursor+i)=some cmd):
    childCursor=epochStart+(row*slots+j)*m∧childCursor≤childOrdinal+1∧
    (∀i<m,∃cmd,source (childCursor+i)=some cmd):=by
  have offset:(j+1)*m≤slots*m:=Nat.mul_le_mul_right _ (by omega)
  have split:(j+1)*m=j*m+m:=by rw [Nat.add_mul,Nat.one_mul]
  rw [split,←width] at offset
  refine ⟨?_,?_,?_⟩
  · rw [arrivedCursor,rootCursor,width,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
  · rw [arrivedCursor,arrivedOrdinal]
    omega
  · intro i hi
    rw [arrivedCursor,Nat.add_assoc]
    exact available (j*m+i) (by omega)
end TwoTapes.Physical.Preparation
