module
public import SharpSparseBases.AlgorithmMachineUnaryHornerCircuit
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesCandidateSource
import Mathlib.Tactic

/-! Literal polynomial source parameters, calculated in a static sequence
of actual unary Horner instructions. R,C,N,B,g,k are raw counts; the
zero register is empty and the one register is a single fixed symbol.
All other registers start physically empty. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorArithmeticCircuit
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open UnaryHornerCircuit
abbrev S:=38
abbrev L:=30
def gate (p a x dst:Fin S):Gate S:=⟨![p,a,x],dst⟩
def gates:Fin L→Gate S:=![
 gate 7 7 7 8, -- 2
 gate 8 7 7 9, -- 3
 gate 9 7 7 10, -- 4
 gate 2 7 10 11, -- N+4
 gate 3 11 6 12, -- B(N+4)
 gate 12 7 7 13, -- w
 gate 3 3 6 14, -- B²
 gate 2 2 6 15, -- N²
 gate 14 15 7 16, -- 1+B²N²
 gate 0 16 6 17, -- J count
 gate 0 0 6 18, -- R²
 gate 1 18 6 19, -- K count
 gate 17 7 19 20, -- total count
 gate 4 7 5 21, -- g+k
 gate 21 7 12 22, -- g+k+B(N+4)
 gate 22 7 9 23, -- J width factor
 gate 17 23 6 24, -- J width
 gate 12 7 9 25, -- K width factor
 gate 19 25 6 26, -- K width
 gate 24 7 26 27, -- J+K width
 gate 27 7 21 28, -- +g+k
 gate 28 7 9 29, -- signed term width
 gate 3 2 6 30, -- B*N
 gate 29 7 30 31, -- integerWidth
 gate 20 31 20 32, -- term*A+term
 gate 32 7 8 33, -- V-w
 gate 33 7 13 34, -- V
 gate 5 7 8 35, -- k+2
 gate 4 5 6 36, -- g*k
 gate 20 7 6 37] -- duplicate term count for index
def seed (R C N B g k:ℕ):Fin S→ℕ:=fun q=>if h:q.val<8 then
  (![R,C,N,B,g,k,0,1] : Fin 8→ℕ) ⟨q.val,h⟩ else 0
theorem fresh (R C N B g k:ℕ):freshFrom gates 0 (seed R C N B g k):=by
  intro j _
  fin_cases j <;> rfl
theorem gate_inj:Function.Injective (fun j=>(gates j).dst):=by
  intro a b h
  have he:∀ j:Fin L,(gates j).dst.val=j.val+8:=by intro j;fin_cases j <;> rfl
  apply Fin.ext
  have h':=(congrArg Fin.val h)
  rw [he a,he b] at h';omega
def values (R C N B g k:ℕ):Fin S→ℕ:=evalFrom gates 0 (seed R C N B g k)
theorem encoded (R C N B g k:ℕ):
    Ticks (TM2.step (machine gates)) (priceFrom gates 0 (seed R C N B g k))
      (cfg (some (entry 0)) (seed R C N B g k)) (cfg none (values R C N B g k)):=
  encoded_from gates 0 (seed R C N B g k) (fresh R C N B g k) gate_inj

def expected (R C N B g k:ℕ):Fin S→ℕ:=
  let n4:=N+4
  let w0:=B*n4
  let w:=w0+1
  let b2:=B*B
  let n2:=N*N
  let prod:=b2*n2+1
  let jc:=R*prod
  let r2:=R*R
  let kc:=C*r2
  let tc:=jc+kc
  let gk:=g+k
  let ja0:=gk+w0
  let ja:=ja0+3
  let jw:=jc*ja
  let ka:=w0+3
  let kw:=kc*ka
  let a0:=jw+kw
  let a1:=a0+gk
  let a2:=a1+3
  let bn:=B*N
  let a:=a2+bn
  let v0:=tc*a+tc
  let vw:=v0+2
  let v:=vw+w
  ![R,C,N,B,g,k,0,1,2,3,4,n4,w0,w,b2,n2,prod,jc,r2,kc,tc,gk,ja0,ja,jw,ka,kw,a0,a1,a2,bn,a,v0,vw,v,k+2,g*k,tc]
def partialVals (R C N B g k i:ℕ):Fin S→ℕ:=fun q=>if q.val < i + 8 then expected R C N B g k q else 0
theorem source_before (j:Fin L) (r:Fin 3):((gates j).route r).val<j.val+8:=by
  fin_cases j <;> fin_cases r <;> decide
theorem destination (j:Fin L):(gates j).dst.val=j.val+8:=by fin_cases j <;> rfl
theorem gate_exact (R C N B g k:ℕ) (j:Fin L):
    UnaryHornerGate.result (gates j).route (expected R C N B g k)=expected R C N B g k (gates j).dst:=by
  fin_cases j <;> simp [UnaryHornerGate.result,gates,gate,expected]
theorem partial_seed (R C N B g k:ℕ):partialVals R C N B g k 0=seed R C N B g k:=by
  funext j;fin_cases j <;> rfl
theorem partial_step (R C N B g k:ℕ) (j:Fin L):
    update (gates j) (partialVals R C N B g k j.val)=partialVals R C N B g k (j.val+1):=by
  have hres:UnaryHornerGate.result (gates j).route (partialVals R C N B g k j.val)=expected R C N B g k (gates j).dst:=by
    rw [←gate_exact R C N B g k j]
    unfold UnaryHornerGate.result partialVals
    rw [ite_eq_left (source_before j 0),ite_eq_left (source_before j 1),ite_eq_left (source_before j 2)]
  funext q
  by_cases hq:q=(gates j).dst
  · subst q;rw [update,Function.update_self,hres,partialVals,ite_eq_left (by rw [destination];omega)]
  · rw [update,Function.update_of_ne hq,partialVals,partialVals]
    have hval:q.val≠j.val+8:=by intro e;apply hq;apply Fin.ext;rw [destination];exact e
    by_cases hh:q.val<j.val+8
    · rw [ite_eq_left hh,ite_eq_left (by omega)]
    · rw [ite_eq_right hh,ite_eq_right (by omega)]
theorem eval_exact_from (R C N B g k i:ℕ):
    evalFrom gates i (partialVals R C N B g k i)=expected R C N B g k:=by
  by_cases h:i<L
  · rw [evalFrom,dite_eq_left h,partial_step]
    exact eval_exact_from R C N B g k (i+1)
  · rw [evalFrom,dite_eq_right h]
    funext j;unfold partialVals
    have hj:j.val<38:=j.isLt
    change ¬i<30 at h
    rw [ite_eq_left (by omega)]
termination_by L-i
theorem values_exact (R C N B g k:ℕ):values R C N B g k=expected R C N B g k:=by
  unfold values;rw [←partial_seed,eval_exact_from]
set_option linter.unusedTactic false in
theorem exact_widths (R C N B g k:ℕ):
    values R C N B g k 13=B*(N+4)+1 ∧
    values R C N B g k 20=RawArgmax.termCount R C N B ∧
    values R C N B g k 34=PrefixSelect.integerCandidateWidth R C N B g k ∧
    values R C N B g k 33+B*(N+4)+1=PrefixSelect.integerCandidateWidth R C N B g k ∧
    values R C N B g k 35=k+2 ∧ values R C N B g k 36=g*k ∧ values R C N B g k 37=RawArgmax.termCount R C N B:=by
  rw [values_exact]
  simp [expected,RawArgmax.termCount,PrefixSelect.integerCandidateWidth,RawScoreLoop.integerWidth,signedTermWidth,Jmean_width,Kmean_width,clearedWidth]
  repeat' apply And.intro
  all_goals first | exact True.intro | ring
end SharpSparseBases.Algorithm.Binary.DescriptorArithmeticCircuit
