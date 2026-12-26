module
public import SharpSparseBases.AlgorithmMachineRawPadding
public import SharpSparseBases.AlgorithmMachineAxisSelectedSource
public import SharpSparseBases.AlgorithmMachinePivotInteger
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisCompactWidth
open SharpSparseBases.Algorithm AxisClearedWeights
open scoped BigOperators

def rawNumbers {d:ℕ} (fr:Fin (d+2)→Fraction):List ℕ:=
  (List.ofFn fun i=>(fr i).numerator.toNat)++(List.ofFn fun i=>(fr i).denominator)
def costWire {d:ℕ} (fr:Fin (d+2)→Fraction):List Bool:=
  ((rawNumbers fr).map RawPadding.compactWord).flatMap FieldParse.wire
def augmentedSize {h d:ℕ} (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):ℕ:=
  RawPadding.compactSize N m sizes qs+(costWire fr).length

theorem field_width_le {d:ℕ} (fr:Fin (d+2)→Fraction) (x:ℕ) (hx:x∈rawNumbers fr):
    Nat.log 2 x+1≤(costWire fr).length:=by
  have hm:RawPadding.compactWord x∈(rawNumbers fr).map RawPadding.compactWord:=List.mem_map.mpr ⟨x,hx,rfl⟩
  have hw:(FieldParse.wire (RawPadding.compactWord x)).length≤(costWire fr).length:=by
    unfold costWire
    rw [List.length_flatMap]
    have haux (l:List (List Bool)) (a:List Bool) (h:a∈l):
        (FieldParse.wire a).length≤(l.map fun x=>(FieldParse.wire x).length).sum:=by
      induction l with
      | nil=>simp at h
      | cons x l ih=>
        simp only [List.mem_cons] at h
        simp only [List.map_cons,List.sum_cons]
        rcases h with rfl|hm
        · omega
        · have :=ih hm
          omega
    exact haux _ _ hm
  have hlen:=RawPadding.compactWord_length x
  simp only [FieldParse.wire,List.length_append,List.length_replicate,List.length_cons] at hw
  omega

theorem field_fits {d:ℕ} (fr:Fin (d+2)→Fraction) (x:ℕ) (hx:x∈rawNumbers fr):
    x<2^(costWire fr).length:=
  (Nat.lt_pow_succ_log_self (b:=2) (by decide) x).trans_le
    (Nat.pow_le_pow_right (by decide) (field_width_le fr x hx))

theorem source_fits {h d:ℕ} (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    let S:=augmentedSize N m sizes qs fr
    let w:=AxisSelectedWeight.sourceWidth d S
    common fr<2^w ∧
      (∀i,cleared fr i<2^w) ∧
      (∀i,(fr i).numerator.toNat<2^w) ∧
      (∀i,(fr i).denominator<2^w):=by
  intro S w
  have HS:(costWire fr).length≤S:=by dsimp [S,augmentedSize];omega
  have H(x:ℕ)(hx:x∈rawNumbers fr):x≤2^S:=
    (field_fits fr x hx).le.trans (Nat.pow_le_pow_right (by decide) HS)
  exact AxisSelectedWeight.sourceWidth_bounds fr S
    (fun i=>H _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    (fun i=>H _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))

theorem padded_cost_bound {d:ℕ} (fr:Fin (d+2)→Fraction) (w:ℕ):
    (((rawNumbers fr).map (bits w)).flatMap FieldParse.wire).length≤
      RawPadding.factor w*(costWire fr).length:=RawPadding.header_list_bound w (rawNumbers fr)

def pivotWidth (d S P:ℕ):ℕ:=AxisSelectedWeight.sourceWidth d S+P*P+5*P+d+20

theorem nat_le_pow (x:ℕ):x≤2^x:=by
  induction x with
  | zero=>decide
  | succ x ih=>
    have h:0<2^x:=by positivity
    rw [pow_succ]
    omega

theorem pivot_num_bound {C:ℕ} (P s:ℕ) (U:Finset (Fin C)) (ms:List (Finset (Fin C)))
    (hC:C≤P) (hs:s≤P) (hm:ms.length≤P):
    PivotInteger.coverageNum s U ms≤2^(P*P+P):=by
  calc _≤C*s^ms.length:=PivotInteger.coverageNum_le _ _ _
       _≤2^P*(2^P)^P:=Nat.mul_le_mul (hC.trans (nat_le_pow P))
          ((Nat.pow_le_pow_left (hs.trans (nat_le_pow P)) _).trans
            (Nat.pow_le_pow_right (by positivity) hm))
       _=_:=by rw [←pow_mul,←pow_add];congr 1;omega

theorem pivot_cross_bound {C:ℕ} (d S P s B W:ℕ) (U:Finset (Fin C)) (ms:List (Finset (Fin C)))
    (hC:C≤P) (hs:s≤P) (hm:ms.length≤P)
    (hB:B≤(P+d+1)*2^AxisSelectedWeight.sourceWidth d S)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S):
    s*(PivotInteger.costNum s B W ms.length*PivotInteger.coverageNum s U ms)<2^pivotWidth d S P:=by
  let w:=AxisSelectedWeight.sourceWidth d S
  have hp:P≤2^P:=nat_le_pow P
  have hD:P+d+1≤2^(P+d+1):=nat_le_pow _
  have hb:B≤2^(w+P+d+1):=by
    calc B≤(P+d+1)*2^w:=hB
      _≤2^(P+d+1)*2^w:=Nat.mul_le_mul_right _ hD
      _=_:=by rw [←pow_add];congr 1;omega
  have hc:PivotInteger.costNum s B W ms.length≤2^(w+2*P+d+2):=by
    unfold PivotInteger.costNum
    have h1:s*B≤2^P*2^(w+P+d+1):=Nat.mul_le_mul (hs.trans hp) hb
    have h2:ms.length*W≤2^P*2^w:=Nat.mul_le_mul (hm.trans hp) hW
    rw [←pow_add] at h1 h2
    have he:P+(w+P+d+1)=w+2*P+d+1:=by omega
    rw [he] at h1
    have hh:=h2.trans (Nat.pow_le_pow_right (by decide : 0<2) (show P+w≤w+2*P+d+1 by omega))
    rw [show w+2*P+d+2=(w+2*P+d+1)+1 by omega,pow_succ]
    omega
  calc _≤2^P*(2^(w+2*P+d+2)*2^(P*P+P)):=Nat.mul_le_mul (hs.trans hp)
          (Nat.mul_le_mul hc (pivot_num_bound P s U ms hC hs hm))
       _=2^(w+P*P+4*P+d+2):=by rw [←pow_add,←pow_add];congr 1;omega
       _<2^pivotWidth d S P:=Nat.pow_lt_pow_right (by decide) (by unfold pivotWidth;dsimp [w];omega)

end SharpSparseBases.Algorithm.Binary.AxisCompactWidth
