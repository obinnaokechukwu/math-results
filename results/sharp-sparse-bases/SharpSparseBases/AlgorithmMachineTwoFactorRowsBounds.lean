module
public import SharpSparseBases.AlgorithmMachineTwoFactorRows
public import SharpSparseBases.AlgorithmTwoFactorShape
public import SharpSparseBases.AlgorithmMachineCompactBounds

/-! Source-bounded physical row/pair factor emitter at a common binary
word width. The source factorial bound supplies all actual fitting
premises. The preparation clock is explicitly polynomial in N,l,w. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFactorRowsBounds
open Turing
open ConditionalTM2 (Ticks)
open TwoFactorRows

theorem fits (w l f B : ℕ) (h : f+l≤B) (hw : B*B+2*B<w) :
    f+l<2^w ∧ ∀ j≤l, factorialWeight l j<2^w ∧
      factorialWeight l j*(f+j)<2^w ∧ factorialWeight l j*(f+j)*(f+j)<2^w := by
  have hpow : 2^(B*B+2*B)<2^w:=Nat.pow_lt_pow_right (by decide) hw
  have hB : B≤B*B+2*B:=by omega
  have hb : B<2^w := by
    have hp:=pow_two_ge_succ w
    omega
  refine ⟨by omega,?_⟩
  intro j hj
  let s:=f+l+1
  have hn:f+j≤s:=by omega
  have hs:1≤s:=by omega
  have hs2:s≤s^2:=by rw [pow_two];simpa using Nat.mul_le_mul_right s hs
  have hW:=factorialWeight_le_factorial l j
  have H:=htwo_weight_bound l f B h
  have h0 : factorialWeight l j≤l.factorial*s^2 := hW.trans (by
    have hh:=Nat.mul_le_mul_left l.factorial (hs.trans hs2)
    simpa using hh)
  have h1 : factorialWeight l j*(f+j)≤l.factorial*s^2:=
    Nat.mul_le_mul hW (hn.trans hs2)
  have h2 : factorialWeight l j*(f+j)*(f+j)≤l.factorial*s^2:=by
    rw [pow_two];exact (Nat.mul_le_mul (Nat.mul_le_mul hW hn) hn).trans_eq (by ring)
  exact ⟨h0.trans_lt (H.trans_lt hpow),h1.trans_lt (H.trans_lt hpow),h2.trans_lt (H.trans_lt hpow)⟩

theorem kind_length (k : TwoPlanList.Kind) : k.wire.length≤5 := by cases k <;> simp [TwoPlanList.Kind.wire]
theorem factor_length (w l : ℕ) (x : TwoPlanList.Kind×ℕ) :
    (CompactEntry.factorWire w w (factor l x)).length≤CompactBounds.factorLen w w 3 (4*(l+1)) := by
  rcases x with ⟨k,f⟩
  apply CompactBounds.factorWire_bound
  · cases k with
    | first c=>have h:=(firstMultiplicityFactor_shape l f c).1;change (firstMultiplicityFactor l f c).length≤_;omega
    | pair c d=>exact (pairMultiplicityFactor_shape l f c d).1
  · intro m hm
    cases k with
    | first c=>have h:=((firstMultiplicityFactor_shape l f c).2 m hm).1;omega
    | pair c d=>exact le_of_eq (((pairMultiplicityFactor_shape l f c d).2 m hm).1)

def iterationPoly (w l : ℕ) : ℕ :=
  l*(6*w+11)+3+l*(20*w^2+21*w+9)+2*w+7+
  (w+2)+(40*w^2+38*w+18+5+4*(27*w+3*w+56)+2)+1+
  (2*(2*w+l+5+1)+21)+(4*w+6)

set_option linter.unusedSimpArgs false in
theorem iteration_le (w l : ℕ) (k : TwoPlanList.Kind) :
    TwoFactorIteration.iterationBound w l k ≤ iterationPoly w l := by
  have hp : LocalRouteCopy.priceFrom TwoFactorIteration.route 0 (TwoFactorIteration.src w 0 l k)=
      2*(2*w+l+k.wire.length+1)+21 := by
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    omega
  have hk:=kind_length k
  have hprice:=TwoFactorialTerms.plan_price_bound w w k
  unfold TwoFactorIteration.iterationBound iterationPoly
  rw [hp]
  omega

def onePoly (w l : ℕ) : ℕ :=
  10+2*w+4+(2*(l+w)+9)+(l+1)*(iterationPoly w l+4*w+12)+2+
  2*CompactBounds.factorLen w w 3 (4*(l+1))+3+(2*w+5+(10+2*w+3)+5)

set_option linter.unusedSimpArgs false in
theorem one_le (w l : ℕ) (x : TwoPlanList.Kind×ℕ) : oneBound w l x≤onePoly w l := by
  have hp : LocalRouteCopy.priceFrom route 0 (prepSrc w l)=2*(l+w)+9 := by
    unfold LocalRouteCopy.priceFrom
    simp [route,prepSrc,bits_length]
    unfold LocalRouteCopy.priceFrom
    simp [route,prepSrc,bits_length]
    omega
  have hr : LocalRouteDrain.priceFrom 0 (retired w l x (columnWire w x).reverse)=
      2*w+x.1.wire.length+(columnWire w x).length+5 := by
    unfold LocalRouteDrain.priceFrom
    simp [retired,bits_length]
    unfold LocalRouteDrain.priceFrom
    simp [retired,bits_length]
    unfold LocalRouteDrain.priceFrom
    simp [retired,bits_length]
    unfold LocalRouteDrain.priceFrom
    simp [retired,bits_length]
    omega
  have hwire : (columnWire w x).length=2*x.1.wire.length+2*w+3 := by
    rw [columnWire,CompactBounds.record_length,bits_length]
  have hk:=kind_length x.1
  have hf:=factor_length w l x
  have hi:=iteration_le w l x.1
  have hloop:=Nat.mul_le_mul_left (l+1) (show TwoFactorIteration.iterationBound w l x.1+4*w+12 ≤ iterationPoly w l+4*w+12 by omega)
  unfold oneBound onePoly TwoFactorLoop.loopBound
  rw [hp,hr,hwire]
  omega

theorem rows_le (w l : ℕ) (xs : List (TwoPlanList.Kind×ℕ)) : rowsBound w l xs≤xs.length*onePoly w l+5 := by
  unfold rowsBound
  have h : (xs.map (oneBound w l)).sum≤xs.length*onePoly w l := by
    induction xs with
    | nil=>simp
    | cons x xs ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add (one_le w l x) ih).trans_eq (Nat.add_comm _ _)
  omega

def firstInputs {N : ℕ} (f : Fin N→ℕ) (k : Fin N→ColumnKind) : List (TwoPlanList.Kind×ℕ) :=
  List.ofFn fun j=>(.first (k j),f j)
def pairInputs {N : ℕ} (f : Fin N→ℕ) (x y : Fin N→ColumnKind) : List (TwoPlanList.Kind×ℕ) :=
  List.ofFn fun j=>(.pair (x j) (y j),f j)

theorem encoded_first_row (w l B : ℕ) {N : ℕ} (f : Fin N→ℕ) (k : Fin N→ColumnKind)
    (h : ∀ j,f j+l≤B) (hw : B*B+2*B<w) :
    ∃ t ≤ N*onePoly w l+5,Ticks (TM2.step machine) t (start w l (rowsWire w (firstInputs f k)) [false])
      (output w l [] (CompactFactor.factorsWire w w (List.ofFn fun j=>firstMultiplicityFactor l (f j) (k j)).reverse)) := by
  have hfit : ∀ x∈firstInputs f k, x.2+l<2^w ∧ ∀ j≤l, factorialWeight l j<2^w ∧
      factorialWeight l j*(x.2+j)<2^w ∧ factorialWeight l j*(x.2+j)*(x.2+j)<2^w := by
    intro x hx
    rw [firstInputs,List.mem_ofFn] at hx
    obtain ⟨j,rfl⟩:=hx
    exact fits w l (f j) B (h j) hw
  obtain ⟨t,ht,hT⟩:=encoded_factor_stream w l (firstInputs f k) (by omega) hfit
  have hh:=rows_le w l (firstInputs f k)
  simp [firstInputs] at hh
  refine ⟨t,ht.trans hh,?_⟩
  simpa [firstInputs,List.map_ofFn,factor,Function.comp_def] using hT

theorem encoded_pair_row (w l B : ℕ) {N : ℕ} (f : Fin N→ℕ) (x y : Fin N→ColumnKind)
    (h : ∀ j,f j+l≤B) (hw : B*B+2*B<w) :
    ∃ t ≤ N*onePoly w l+5,Ticks (TM2.step machine) t (start w l (rowsWire w (pairInputs f x y)) [false])
      (output w l [] (CompactFactor.factorsWire w w (List.ofFn fun j=>pairMultiplicityFactor l (f j) (x j) (y j)).reverse)) := by
  have hfit : ∀ a∈pairInputs f x y, a.2+l<2^w ∧ ∀ j≤l, factorialWeight l j<2^w ∧
      factorialWeight l j*(a.2+j)<2^w ∧ factorialWeight l j*(a.2+j)*(a.2+j)<2^w := by
    intro a ha
    rw [pairInputs,List.mem_ofFn] at ha
    obtain ⟨j,rfl⟩:=ha
    exact fits w l (f j) B (h j) hw
  obtain ⟨t,ht,hT⟩:=encoded_factor_stream w l (pairInputs f x y) (by omega) hfit
  have hh:=rows_le w l (pairInputs f x y)
  simp [pairInputs] at hh
  refine ⟨t,ht.trans hh,?_⟩
  simpa [pairInputs,List.map_ofFn,factor,Function.comp_def] using hT

end SharpSparseBases.Algorithm.Binary.TwoFactorRowsBounds
