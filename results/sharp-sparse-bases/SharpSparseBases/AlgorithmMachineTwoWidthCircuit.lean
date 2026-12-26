module
public import SharpSparseBases.AlgorithmMachineUnaryHornerCircuit
public import SharpSparseBases.AlgorithmMachineTwoScoreSource

/-! Physical computation of exact per-trial H2 coefficient and
comparison widths from the four original unary dimensions. All
intermediate registers are written by actual Horner machine gates;
no precomputed width or exponent-scale oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoWidthCircuit
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open TwoCountJobs TwoScoreSource
abbrev S:=19
abbrev L:=11
abbrev Bank:=UnaryHornerCircuit.Bank S
abbrev Phase:=UnaryHornerCircuit.Phase L
abbrev Cfg:=UnaryHornerCircuit.Cfg S L
def gate (a b c q:Fin S):UnaryHornerCircuit.Gate S:=⟨![a,b,c],q⟩
def gates:Fin L→UnaryHornerCircuit.Gate S:=
  ![gate 5 5 0 8,gate 5 3 2 9,gate 1 8 9 10,gate 4 10 1 11,
    gate 7 6 0 12,gate 12 6 0 13,gate 1 12 13 14,gate 1 11 14 15,
    gate 2 15 3 16,gate 2 14 3 17,gate 1 11 17 18]
def values (N B R r:ℕ):Fin S→ℕ:=![0,1,2,3,N,B,R,r,0,0,0,0,0,0,0,0,0,0,0]
def result (N B R r:ℕ):Fin S→ℕ:=UnaryHornerCircuit.evalFrom gates 0 (values N B R r)
def machine:=UnaryHornerCircuit.machine gates
def input (N B R r:ℕ):Cfg:=UnaryHornerCircuit.cfg (some (UnaryHornerCircuit.entry (L:=L) 0)) (values N B R r)
def output (N B R r:ℕ):Cfg:=UnaryHornerCircuit.cfg none (result N B R r)
theorem fresh (N B R r:ℕ):UnaryHornerCircuit.freshFrom gates 0 (values N B R r):=by
  intro j _;fin_cases j <;> rfl
theorem dst_injective:Function.Injective (fun j=>(gates j).dst):=by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction
theorem encoded (N B R r:ℕ):
    Ticks (TM2.step machine) (UnaryHornerCircuit.priceFrom gates 0 (values N B R r)) (input N B R r) (output N B R r):=
  UnaryHornerCircuit.encoded_from gates 0 (values N B R r) (fresh N B R r) dst_injective

private def stages (N B R r:ℕ):Fin 12→Fin S→ℕ:=
  ![![0,1,2,3,N,B,R,r,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,2,3,N,B,R,r,B*B,0,0,0,0,0,0,0,0,0,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,0,0,0,0,0,0,0,0,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),0,0,0,0,0,0,0,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),N*(B*B+(B*3+2))+1,0,0,0,0,0,0,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),N*(B*B+(B*3+2))+1,r*R,0,0,0,0,0,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),N*(B*B+(B*3+2))+1,r*R,r*R*R,0,0,0,0,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),N*(B*B+(B*3+2))+1,r*R,r*R*R,r*R+r*R*R,0,0,0,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),N*(B*B+(B*3+2))+1,r*R,r*R*R,r*R+r*R*R,N*(B*B+(B*3+2))+1+(r*R+r*R*R),0,0,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),N*(B*B+(B*3+2))+1,r*R,r*R*R,r*R+r*R*R,N*(B*B+(B*3+2))+1+(r*R+r*R*R),2*(N*(B*B+(B*3+2))+1+(r*R+r*R*R))+3,0,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),N*(B*B+(B*3+2))+1,r*R,r*R*R,r*R+r*R*R,N*(B*B+(B*3+2))+1+(r*R+r*R*R),2*(N*(B*B+(B*3+2))+1+(r*R+r*R*R))+3,2*(r*R+r*R*R)+3,0],
    ![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),N*(B*B+(B*3+2))+1,r*R,r*R*R,r*R+r*R*R,N*(B*B+(B*3+2))+1+(r*R+r*R*R),2*(N*(B*B+(B*3+2))+1+(r*R+r*R*R))+3,2*(r*R+r*R*R)+3,N*(B*B+(B*3+2))+1+(2*(r*R+r*R*R)+3)]]
private theorem stage_step0 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 0) (stages N B R r 0)=stages N B R r 1:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step1 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 1) (stages N B R r 1)=stages N B R r 2:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step2 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 2) (stages N B R r 2)=stages N B R r 3:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step3 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 3) (stages N B R r 3)=stages N B R r 4:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step4 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 4) (stages N B R r 4)=stages N B R r 5:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step5 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 5) (stages N B R r 5)=stages N B R r 6:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step6 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 6) (stages N B R r 6)=stages N B R r 7:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step7 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 7) (stages N B R r 7)=stages N B R r 8:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step8 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 8) (stages N B R r 8)=stages N B R r 9:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step9 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 9) (stages N B R r 9)=stages N B R r 10:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff] <;> norm_num

private theorem stage_step10 (N B R r:ℕ):
    UnaryHornerCircuit.update (gates 10) (stages N B R r 10)=stages N B R r 11:=by
  funext j
  fin_cases j <;> simp [UnaryHornerCircuit.update,UnaryHornerGate.result,gates,gate,stages,Function.update,Fin.ext_iff]

private theorem eval_exact (N B R r:ℕ):result N B R r=![0,1,2,3,N,B,R,r,B*B,B*3+2,B*B+(B*3+2),N*(B*B+(B*3+2))+1,r*R,r*R*R,r*R+r*R*R,N*(B*B+(B*3+2))+1+(r*R+r*R*R),2*(N*(B*B+(B*3+2))+1+(r*R+r*R*R))+3,2*(r*R+r*R*R)+3,N*(B*B+(B*3+2))+1+(2*(r*R+r*R*R)+3)]:=by
  change UnaryHornerCircuit.evalFrom gates 0 (stages N B R r 0)=stages N B R r 11
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨0,by decide⟩) (stages N B R r 0)=stages N B R r 1 from stage_step0 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨1,by decide⟩) (stages N B R r 1)=stages N B R r 2 from stage_step1 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨2,by decide⟩) (stages N B R r 2)=stages N B R r 3 from stage_step2 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨3,by decide⟩) (stages N B R r 3)=stages N B R r 4 from stage_step3 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨4,by decide⟩) (stages N B R r 4)=stages N B R r 5 from stage_step4 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨5,by decide⟩) (stages N B R r 5)=stages N B R r 6 from stage_step5 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨6,by decide⟩) (stages N B R r 6)=stages N B R r 7 from stage_step6 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨7,by decide⟩) (stages N B R r 7)=stages N B R r 8 from stage_step7 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨8,by decide⟩) (stages N B R r 8)=stages N B R r 9 from stage_step8 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨9,by decide⟩) (stages N B R r 9)=stages N B R r 10 from stage_step9 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_left (by decide),show UnaryHornerCircuit.update (gates ⟨10,by decide⟩) (stages N B R r 10)=stages N B R r 11 from stage_step10 N B R r]
  rw [UnaryHornerCircuit.evalFrom,dite_eq_right (by decide)]

theorem width_word (N B R r:ℕ):result N B R r 11=width N B:=by
  rw [eval_exact]
  change N*(B*B+(B*3+2))+1=_
  unfold width htwoCoefficientWidth
  ring
theorem scale_word (N B R r:ℕ):result N B R r 16=scaleWidth N B R r:=by
  rw [eval_exact]
  change 2*(N*(B*B+(B*3+2))+1+(r*R+r*R*R))+3=_
  unfold scaleWidth htwoCompareWidth htwoWeightWidth htwoAggregateWidth htwoCoefficientWidth
  ring
theorem pad_word (N B R r:ℕ):result N B R r 18=scaleWidth N B R r-width N B:=by
  rw [eval_exact]
  change N*(B*B+(B*3+2))+1+(2*(r*R+r*R*R)+3)=_
  have hw:=scale_word N B R r
  have hW:=width_word N B R r
  rw [eval_exact] at hw hW
  change 2*(N*(B*B+(B*3+2))+1+(r*R+r*R*R))+3=scaleWidth N B R r at hw
  change N*(B*B+(B*3+2))+1=width N B at hW
  rw [←hw,←hW]
  omega
end SharpSparseBases.Algorithm.Binary.TwoWidthCircuit
