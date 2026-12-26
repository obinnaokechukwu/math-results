module
public import WindowTexActualInitialSignedStationaryGeometryMaterial
public import WindowTexActualSelectedIncoming24MeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual incoming24 ownership and exact clock from genuine
selected dyadic parent rectangle. Both signed branches and
N=0/used=0 use the actual native geometry, including the one-past
B assignment landing. This gives precisely the physical spans
required by the measured bank, not an assumed future run. -/
theorem texActualEnlargedInitialIncoming24GrantsMaterial
    (A1 Dp : Int) (K N m L q used : Nat) (kp : 0<K) (mp : 0<m)
    (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m)
    (fit : used≤m) (reverse : Bool)
    (ownsA ownsB writesA : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i) ∧ writesA (A1+Int.ofNat i))
    (stationLease : ∀ z,Dp≤z→z≤Dp+Int.ofNat (4*L) → ownsB z) :
    let width:=K*m
    let A2:=A1+Int.ofNat width
    let mark:=Dp+Int.ofNat q
    let start:=if N=0∨used=0 then mark
      else signedRulerAddress mark (texWindowTemplateBMotion reverse) (3*m+1)
    let paid:=q+1+(if N=0∨used=0 then 1 else 6*m+2)+(N*(width+3)+1)
    m≤width ∧
    (∀ i≤N*width,ownsA (A2+Int.ofNat i)) ∧
    (∀ j<N,∀ i<m,writesA (A2+Int.ofNat (j*width+i))) ∧
    (∀ i≤q,ownsB (Dp+Int.ofNat i)) ∧
    (0<N→0<used→∀ i≤3*m+1,ownsB (signedRulerAddress mark (texWindowTemplateBMotion reverse) i)) ∧
    (∀ i≤N*used,ownsB (texWindowTemplateBAddress reverse start i)) ∧
    paid≤(K+12)*L := by
  intro width A2 mark start paid
  have wp : 0<width := Nat.mul_pos kp mp
  have widthRoom : m≤width := by
    have h:=Nat.mul_le_mul_right m kp
    simpa only [Nat.one_mul] using h
  have total : (N+2)*width=K*L := by
    rw [layout]
    dsimp [width]
    ac_rfl
  have big : (N+1)*width<(N+2)*width := Nat.mul_lt_mul_of_pos_right (by omega) wp
  have aAddr (i : Nat) : A2+Int.ofNat i=A1+Int.ofNat (width+i) := by
    dsimp [A2]
    exact Int.add_assoc _ _ _
  have gen:=texActualInitialSignedStationaryGeometryMaterial Dp (N+2) m L q used (by omega) mp layout lower upper fit reverse
  have nEq : N+2-2=N := by omega
  dsimp only at gen
  rw [nEq] at gen
  obtain ⟨qcap,fresh,source,_,_⟩:=gen
  refine ⟨widthRoom,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [aAddr]
    have cap : width+i≤(N+1)*width := by rw [Nat.add_mul,Nat.one_mul]; omega
    have lt:=cap.trans_lt big
    rw [total] at lt
    exact (parentA _ lt).1
  · intro j hj i hi
    rw [aAddr]
    have h : (j+1)*width≤N*width := Nat.mul_le_mul_right width (by omega)
    have step : (j+1)*width=j*width+width := Nat.succ_mul _ _
    rw [step] at h
    have cap : width+(j*width+i)≤(N+1)*width := by rw [Nat.add_mul,Nat.one_mul]; omega
    have lt:=cap.trans_lt big
    rw [total] at lt
    exact (parentA _ lt).2
  · intro i h
    exact stationLease _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      (Int.add_le_add_left (Int.ofNat_le.mpr (h.trans qcap)) Dp)
  · intro pn pu i h
    exact stationLease _ (fresh i h pn pu).1 (fresh i h pn pu).2
  · intro i h
    exact stationLease _ (source i h).1 (source i h).2
  · have twice : 2*m≤L := by
      rw [layout]
      exact Nat.mul_le_mul_right m (by omega)
    have Nm : N*m+2*m=L := by rw [←Nat.add_mul,←layout]
    have Ncount : N≤N*m := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N mp
    have Nwidth : N*width≤K*L := (Nat.mul_le_mul_right width (show N≤N+2 by omega)).trans (le_of_eq total)
    have freshCap : (if N=0∨used=0 then 1 else 6*m+2)≤4*L := by
      split <;> omega
    dsimp [paid]
    rw [Nat.mul_add,Nat.add_mul]
    omega

end TwoTapes.Physical.Preparation
