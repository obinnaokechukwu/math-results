module
public import SharpSparseBases.AlgorithmMachineCompactRow

/-! Scalar bounds for the compact raw-input producer, from physical
record lengths and exact entry/row clocks. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactBounds

def degreeLen (b d : ℕ) : ℕ := (2*b+2)*d+1
def monomialLen (b w d : ℕ) : ℕ := 2*degreeLen b d+2*w+3
def keyLen (b d : ℕ) : ℕ := 2*degreeLen b d+3
def factorLen (b w d M : ℕ) : ℕ := M*monomialLen b w d+1
def keysLen (b d D : ℕ) : ℕ := D*keyLen b d+1
def rowBound (b w d M D : ℕ) : ℕ :=
  D*(3*degreeLen b d+12+M*CompactEntry.onePrice b w d+factorLen b w d M)+keysLen b d D+6

theorem record_length (a c : List Bool) : (CompactRecord.record a c).length=2*a.length+2*c.length+3 := by
  simp [CompactRecord.record,AddressPacket.bitField_length];omega

theorem monomial_length (b w : ℕ) (m : Monomial) :
    (CompactEntry.monomialWire b w m).length=monomialLen b w m.1.length := by
  unfold CompactEntry.monomialWire monomialLen degreeLen
  rw [record_length,AddressPair.degreeSingle_length,List.length_reverse,bits_length]

theorem key_length (b : ℕ) (q : Degree) :
    (CompactRow.keyWire b q).length=keyLen b q.length := by
  unfold CompactRow.keyWire keyLen degreeLen
  rw [record_length,AddressPair.degreeSingle_length]
  simp

theorem degreeLen_mono (b : ℕ) {d e : ℕ} (h : d≤e) : degreeLen b d≤degreeLen b e := by
  unfold degreeLen
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1

theorem monomialLen_mono (b w : ℕ) {d e : ℕ} (h : d≤e) : monomialLen b w d≤monomialLen b w e := by
  unfold monomialLen
  have hh:=degreeLen_mono b h
  omega

theorem keyLen_mono (b : ℕ) {d e : ℕ} (h : d≤e) : keyLen b d≤keyLen b e := by
  unfold keyLen
  have hh:=degreeLen_mono b h
  omega

private theorem monomial_flat_bound (b w d : ℕ) (f : Factor) (h : ∀ m∈f,m.1.length≤d) :
    (f.flatMap (CompactEntry.monomialWire b w)).length≤f.length*monomialLen b w d := by
  induction f with
  | nil=>simp
  | cons m ms ih=>
    have hm:=monomialLen_mono b w (h m (by simp))
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,monomial_length,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem factorWire_bound (b w d M : ℕ) (f : Factor) (hM : f.length≤M) (h : ∀ m∈f,m.1.length≤d) :
    (CompactEntry.factorWire b w f).length≤factorLen b w d M := by
  unfold CompactEntry.factorWire factorLen
  simp only [List.length_append,List.length_singleton]
  exact Nat.add_le_add_right ((monomial_flat_bound b w d f h).trans (Nat.mul_le_mul_right _ hM)) 1

private theorem key_flat_bound (b d : ℕ) (qs : List Degree) (h : ∀ q∈qs,q.length≤d) :
    (qs.flatMap (CompactRow.keyWire b)).length≤qs.length*keyLen b d := by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    have hm:=keyLen_mono b (h q (by simp))
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,key_length,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem keysWire_bound (b d D : ℕ) (qs : List Degree) (hD : qs.length≤D) (h : ∀ q∈qs,q.length≤d) :
    (CompactRow.keysWire b qs).length≤keysLen b d D := by
  unfold CompactRow.keysWire keysLen
  simp only [List.length_append,List.length_singleton]
  exact Nat.add_le_add_right ((key_flat_bound b d qs h).trans (Nat.mul_le_mul_right _ hD)) 1

theorem entryPrice_mono (b w : ℕ) {d e : ℕ} (h : d≤e) :
    CompactEntry.onePrice b w d≤CompactEntry.onePrice b w e := by
  unfold CompactEntry.onePrice
  have h₁:=Nat.mul_le_mul_left (2*b+2) h
  have h₂:=Nat.mul_le_mul_left (8*b+8) h
  have h₃:=Nat.mul_le_mul_left (3*b+2) h
  omega

theorem rowQuery_bound (b w d M : ℕ) (q : Degree) (f : Factor) (hq : q.length≤d)
    (hM : f.length≤M) (hf : ∀ m∈f,m.1.length≤d) :
    CompactRow.onePrice b w f q ≤
      3*degreeLen b d+12+M*CompactEntry.onePrice b w d+factorLen b w d M := by
  have hl:=degreeLen_mono b hq
  have hp:=Nat.mul_le_mul hM (entryPrice_mono b w hq)
  have hf':=factorWire_bound b w d M f hM hf
  unfold CompactRow.onePrice degreeLen at *
  rw [AddressPair.degreeSingle_length]
  omega

private theorem row_sum_bound (b w d M : ℕ) (f : Factor) (qs : List Degree) (hq : ∀ q∈qs,q.length≤d)
    (hM : f.length≤M) (hf : ∀ m∈f,m.1.length≤d) :
    (qs.map (CompactRow.onePrice b w f)).sum≤
      qs.length*(3*degreeLen b d+12+M*CompactEntry.onePrice b w d+factorLen b w d M) := by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    have h₁:=rowQuery_bound b w d M q f (hq q (by simp)) hM hf
    have h₂:=ih (fun x hx=>hq x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem rowPrice_bound (b w d M D : ℕ) (f : Factor) (qs : List Degree)
    (hD : qs.length≤D) (hq : ∀ q∈qs,q.length≤d)
    (hM : f.length≤M) (hf : ∀ m∈f,m.1.length≤d) :
    CompactRow.rowPrice b w f qs≤rowBound b w d M D := by
  have h₁:=row_sum_bound b w d M f qs hq hM hf
  have h₂:=Nat.mul_le_mul_right (3*degreeLen b d+12+M*CompactEntry.onePrice b w d+factorLen b w d M) hD
  have h₃:=keysWire_bound b d D qs hD hq
  unfold CompactRow.rowPrice rowBound
  omega

end SharpSparseBases.Algorithm.Binary.CompactBounds
