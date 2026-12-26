module
public import SharpSparseBases.AlgorithmMachineTwoWidthCircuit

/-! Fixed polynomial clock for the actual width circuit. The eleven
unary Horner gates operate on genuine bounded source operands and
all physically copied inputs are charged. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoWidthCircuit
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
def grow (A:ℕ):ℕ:=A*A+A
def gatePrice (A:ℕ):ℕ:=A*(2*A+3)+10*A+30
def cap (A:ℕ):ℕ→ℕ
 | 0=>A
 | n+1=>cap (grow A) n
theorem grow_le (A:ℕ):A≤grow A:=by unfold grow;omega
theorem cap_mono (A:ℕ) (q:ℕ):A≤cap A q:=by
  induction q generalizing A with
  | zero=>rfl
  | succ q ih=>exact (grow_le A).trans (ih (grow A))
theorem gatePrice_mono (a b:ℕ) (h:a≤b):gatePrice a≤gatePrice b:=by unfold gatePrice;gcongr

theorem copy_price_le {S:ℕ} (route:Fin 3→Fin S) (v:Fin S→ℕ) (A:ℕ) (hv:∀ j,v j≤A):
    LocalRouteCopy.priceFrom route 0 (UnaryHornerGate.words v)≤6*A+13:=by
  rw [LocalRouteCopy.priceFrom,dite_eq_left (by decide)]
  rw [LocalRouteCopy.priceFrom,dite_eq_left (by decide)]
  rw [LocalRouteCopy.priceFrom,dite_eq_right (by decide)]
  simp only [UnaryHornerGate.words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,List.length_replicate]
  change 2*v (route 0)+4+(2*v (route 1)+4+(2*v (route 2)+4+1))≤6*A+13
  have h0:=hv (route 0)
  have h1:=hv (route 1)
  have h2:=hv (route 2)
  omega

theorem gate_bound {S:ℕ} (route:Fin 3→Fin S) (v:Fin S→ℕ) (A:ℕ) (hv:∀j,v j≤A):
    UnaryHornerGate.price route v≤gatePrice A:=by
  have hc:=copy_price_le route v A hv
  have hm: v (route 0)*(2*v (route 1)+3)≤A*(2*A+3):=by gcongr;all_goals exact hv _
  have h1:=hv (route 1)
  have h2:=hv (route 2)
  unfold UnaryHornerGate.price gatePrice
  omega

theorem update_bound {S:ℕ} (g:UnaryHornerCircuit.Gate S) (v:Fin S→ℕ) (A:ℕ) (hv:∀j,v j≤A):
    ∀ j,UnaryHornerCircuit.update g v j≤grow A:=by
  intro j;unfold UnaryHornerCircuit.update
  by_cases h:j=g.dst
  · subst j;rw [Function.update_self]
    unfold UnaryHornerGate.result grow
    gcongr;all_goals exact hv _
  · rw [Function.update_of_ne h]
    exact (hv j).trans (grow_le A)

theorem price_bound {S L:ℕ} (g:Fin L→UnaryHornerCircuit.Gate S) (i:ℕ) (v:Fin S→ℕ) (A:ℕ) (hv:∀j,v j≤A):
    UnaryHornerCircuit.priceFrom g i v≤(L-i)*gatePrice (cap A (L-i))+1:=by
  by_cases hi:i<L
  · rw [UnaryHornerCircuit.priceFrom,dite_eq_left hi]
    let j:Fin L:=⟨i,hi⟩
    have h0:=gate_bound (g j).route v A hv
    have h1:=price_bound g (i+1) (UnaryHornerCircuit.update (g j) v) (grow A) (update_bound (g j) v A hv)
    have he:L-i=L-(i+1)+1:=by omega
    have hcap:cap A (L-i)=cap (grow A) (L-(i+1)):=by rw [he];rfl
    have hA:=cap_mono A (L-i)
    have hm:=gatePrice_mono A _ hA
    rw [he,Nat.add_mul,Nat.one_mul]
    change UnaryHornerGate.price (g j).route v+UnaryHornerCircuit.priceFrom g (i+1) (UnaryHornerCircuit.update (g j) v)≤_
    rw [←hcap] at h1
    rw [show cap A (L-(i+1)+1)=cap A (L-i) from by rw [←he]]
    omega
  · rw [UnaryHornerCircuit.priceFrom,dite_eq_right hi]
    have h:L-i=0:=by omega
    rw [h];simp
termination_by L-i

def clockBound (X:ℕ):ℕ:=11*gatePrice (cap (X+3) 11)+1
theorem encoded_bounded (N B R r X:ℕ) (hN:N≤X) (hB:B≤X) (hR:R≤X) (hr:r≤X):
    ∃ t≤clockBound X,Ticks (TM2.step machine) t (input N B R r) (output N B R r):=by
  have hv:∀ j:Fin S,values N B R r j≤X+3:=by intro j;fin_cases j <;> simp [values] <;> omega
  refine ⟨_,?_,encoded N B R r⟩
  simpa [clockBound] using price_bound gates 0 (values N B R r) (X+3) hv
theorem output_words (N B R r:ℕ):
    (output N B R r).stk (.source 11)=List.replicate (TwoCountJobs.width N B) false ∧
    (output N B R r).stk (.source 16)=List.replicate (TwoScoreSource.scaleWidth N B R r) false ∧
    (output N B R r).stk (.source 18)=List.replicate (TwoScoreSource.scaleWidth N B R r-TwoCountJobs.width N B) false:=by
  change List.replicate (result N B R r 11) false=_ ∧ List.replicate (result N B R r 16) false=_ ∧ List.replicate (result N B R r 18) false=_
  rw [width_word,scale_word,pad_word]
  exact ⟨rfl,rfl,rfl⟩
end SharpSparseBases.Algorithm.Binary.TwoWidthCircuit
