module
public import SharpSparseBases.AlgorithmTwoRawWidth
import Mathlib.Tactic

/-! # Closed polynomial clock for the actual first and paired expanded
physical address input, with no precomputed packet address. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Binary

private theorem degree_length {caps q : Degree} (h : BoundedDegree caps q) : q.length=caps.length := by
  induction caps generalizing q with
  | nil=>cases q <;> simp_all [BoundedDegree]
  | cons c cs ih=>
    cases q with
    | nil=>simp [BoundedDegree] at h
    | cons a as=>simp [ih h.2]

theorem htwoAddressTable_length (b : ℕ) (caps : Degree) :
    (AddressScan.records (AddressScan.degreeWords b (baseTable caps))).length=
      (degrees caps).length*(caps.length*b+1)+1 := by
  unfold AddressScan.records AddressScan.degreeWords baseTable
  simp only [List.map_map,Function.comp_def,List.length_append,List.length_flatMap,List.map_map,List.length_cons,AddressScan.encodeDegree_length]
  have h : ((degrees caps).map (fun q=>q.length*b+1)) =
      (degrees caps).map (fun _=>caps.length*b+1) := by
    apply List.map_congr_left
    intro q hq
    rw [degree_length ((mem_degrees caps q).mp hq)]
  rw [h]
  simp [List.sum_replicate,mul_comm]

def htwoAddressClockBound (N l B d D : ℕ) : ℕ :=
  let b:=B+1
  let w:=htwoCoefficientWidth N B
  let M:=4*(l+1)
  let A:=N*(3*D+2)
  let L0:=htwoRawBound N l 0 B d D
  let K:=D*(d*b+1)+1
  let P:=D*w+3*w+4
  let O:=1+A*(M*P+1)
  let Q:=L0+O+M*P+K+2*w
  let S:=(4*b+2)*d+3+(D+1)*(4*d*b+4*w+20)+2*w+3*w+15
  let t:=A*(M*(2*Q+3*w+5+1+S+10*(2*Q+3*S+1)+1)+4)+3
  let L:=L0+K+1
  t*(1+3*(2*(L+3*t)+3))

theorem htwoAddressClock_bound (N l B d D : ℕ) (caps : Degree) (fs : List Factor)
    (hN : fs.length=N) (hd : caps.length=d) (hD : (degrees caps).length=D)
    (hraw : (AddressAction.actionsWire (B+1) (htwoCoefficientWidth N B)
      (AddressAction.factorActions caps fs)).length≤htwoRawBound N l 0 B d D) :
    AddressAction.actionClock (B+1) (htwoCoefficientWidth N B) d (4*(l+1))
      (baseTable caps) (AddressAction.factorActions caps fs) [false] ≤ htwoAddressClockBound N l B d D := by
  have hA : (AddressAction.factorActions caps fs).length=N*(3*D+2) := by rw [AddressAction.factorActions_length,hN,hD]
  have hT : (baseTable caps).length=D := by simp [baseTable,hD]
  have htab := htwoAddressTable_length (B+1) caps
  rw [hd,hD] at htab
  unfold AddressAction.actionClock AddressAction.actionMajorant AddressAction.tickMajorant AddressAction.budgetMajorant
    AddressAction.termMajorant AddressAction.packetMax AddressAction.chunkMax AddressAction.inputLength htwoAddressClockBound
  unfold AddressAction.packetMax
  simp only [hA,hT,htab,List.length_singleton]
  gcongr

theorem firstTwoAddressClock_bound {N : ℕ} (l k B : ℕ) (f : Fin N→ℕ) (x : Fin N→ColumnKind)
    (hf : ∀ j,f j+l≤B) (hk : 0<k) (hkB : k≤B+1) (hlB : l≤B) :
    AddressAction.actionClock (B+1) (htwoCoefficientWidth N B) 2 (4*(l+1))
      (baseTable [l,k-1]) (AddressAction.factorActions [l,k-1] (firstTwoFactors l f x)) [false]
      ≤htwoAddressClockBound N l B 2 ((l+1)*k) := by
  apply htwoAddressClock_bound
  · simp [firstTwoFactors]
  · rfl
  · simp [degrees_length,Nat.sub_add_cancel (by omega : 1≤k)]
  · exact firstTwoRawBound l k B f x hf hk hkB hlB

theorem pairTwoAddressClock_bound {N : ℕ} (l k B : ℕ) (f : Fin N→ℕ) (x y : Fin N→ColumnKind)
    (hf : ∀ j,f j+l≤B) (hk : 0<k) (hkB : k≤B+1) (hlB : l≤B) :
    AddressAction.actionClock (B+1) (htwoCoefficientWidth N B) 3 (4*(l+1))
      (baseTable [l,k-1,k-1]) (AddressAction.factorActions [l,k-1,k-1] (pairTwoFactors l f x y)) [false]
      ≤htwoAddressClockBound N l B 3 ((l+1)*k*k) := by
  apply htwoAddressClock_bound
  · simp [pairTwoFactors]
  · rfl
  · simp [degrees_length,Nat.sub_add_cancel (by omega : 1≤k),Nat.mul_assoc]
  · exact pairTwoRawBound l k B f x y hf hk hkB hlB

end SharpSparseBases.Algorithm
