module
public import SharpSparseBases.AlgorithmMachinePivotAllCompact
public import SharpSparseBases.AlgorithmTwoDirectTrials
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy SharpSparseBases
open Turing ConditionalTM2
open PivotRawAttemptMachine PivotRawAttemptRoute
variable {R r N:ℕ}
def twoB : Fin 0→ℕ:=fun i=>Fin.elim0 i
def twoEquiv : ∀i:Fin 0,TwoZ i≃Fin (twoB i):=fun i=>Fin.elim0 i
def twoOrder : ∀i:Fin 0,List (TwoZ i):=canonical twoB twoEquiv
def directJobs (R:ℕ):List (Job R TwoZ):=PivotParameterOrder.attempts R 0 twoOrder
def directIncidence (T:TwoTable R r N) (a:Fin r):List (GridCell (Fin R) (Fin N) TwoZ):=
 List.ofFn fun x=>(x,emptyMiddle,T.F x a emptyMiddle)
theorem incidence_exact (T:TwoTable R r N):∀a q,q∈directIncidence T a↔q∈solvedGrid T a:=by
 intro a q;rcases q with ⟨x,z,y⟩
 have hz:z=emptyMiddle:=funext fun i=>Fin.elim0 i
 subst z
 rw [mem_solvedGrid];simp [directIncidence,List.mem_ofFn]
 exact eq_comm
theorem solved_class_zero (T:TwoTable R r N):
 dyadicClass (solvedGrid T) 0=MarkedCells (solvedGrid T):=by
 ext q
 unfold dyadicClass
 rw [Finset.mem_filter]
 constructor
 · exact fun h=>h.1
 · intro h
   obtain ⟨a,ha⟩:=(mem_MarkedCells_iff _ _).mp h
   have he:Marks (solvedGrid T) q={a}:=by
     ext b
     constructor
     · intro hb
       have h1: q∈solvedGrid T a:=(Finset.mem_filter.mp ha).2
       have h2:q∈solvedGrid T b:=(Finset.mem_filter.mp hb).2
       have H:T.F q.1 a q.2.1=T.F q.1 b q.2.1:=(mem_solvedGrid _ _ _ _ _).mp h1 |>.symm.trans ((mem_solvedGrid _ _ _ _ _).mp h2)
       simp [T.injective_target q.1 q.2.1 H]
     · intro hb;have H:b=a:=Finset.mem_singleton.mp hb;subst b;exact ha
   exact ⟨h,by rw [he];simp⟩
theorem directJobs_exact (T:TwoTable R r N):
 (directJobs R).filterMap (resultTrial (solvedGrid T) Finset.univ (fun _=>1) 1)=directPivotTrials T:=by
 have hr:restrictRemaining (solvedGrid T) Finset.univ=solvedGrid T:=by funext a;simp [restrictRemaining]
 unfold directJobs PivotParameterOrder.attempts directPivotTrials
 simp only [show 0+1=1 from rfl,List.range_one,List.flatMap_cons,List.flatMap_nil,List.append_nil,enumeratePi,List.filterMap_flatMap,List.filterMap_map,Function.comp_def,resultTrial,hr,solved_class_zero]
theorem directTail_exact (T:TwoTable R r N):
 runTail twoOrder (solvedGrid T) Finset.univ (fun _=>1) 1 (directJobs R) [false]=
 TrialList.queueWire ((directPivotTrials T).reverse.map (fun t=>Recount.sourceRow (GreedyBox.canonicalOrder twoOrder) t.box)):=by
 rw [runTail_exact,directJobs_exact,queueWire_exact,List.flatMap_map]
theorem directJobs_le (R r:ℕ):
 (directJobs R).length≤(PivotParameterOrder.attempts R r twoOrder).length:=by
 unfold directJobs
 rw [show twoOrder=(fun i=>List.ofFn (twoEquiv i).symm) from rfl,PivotParameterOrder.attempts_length,PivotParameterOrder.attempts_length]
 simp;gcongr;exact Nat.le_mul_of_pos_left R (by omega)
theorem directParam_exact (R:ℕ):
 paramWire twoEquiv (directJobs R)=
 ((List.ofFn fun p:Fin R=>p).flatMap (fun p=>(List.range (R-1)).map fun s=>PivotParameterOrder.keyRecord [0,p.val,s])).flatten++[false]:=by
 unfold paramWire directJobs PivotParameterOrder.attempts
 simp [enumeratePi,PivotParameterOrder.attemptKey,List.flatMap_def,List.map_map,Function.comp_def]


theorem two_labels (R N:ℕ):
 GreedyBox.canonicalOrder (R:=R) (N:=N) twoOrder=
   (List.ofFn fun x:Fin R=>Sum.inl x)++(List.ofFn fun y:Fin N=>Sum.inr (Sum.inr y)):=by
 simp [GreedyBox.canonicalOrder,twoOrder]
theorem two_weights (R N w:ℕ):
 WeightScan.rawWeights w ((GreedyBox.canonicalOrder (R:=R) (N:=N) twoOrder).map
   (PivotBaseDot.axisWeight 1 (fun i:Fin 0=>Fin.elim0 i) 1))=WeightScan.rawWeights w (List.replicate (R+N) 1):=by
 congr 1
 rw [two_labels,List.map_append,List.map_ofFn,List.map_ofFn]
 simp only [PivotBaseDot.axisWeight,Function.comp_def,List.ofFn_const]
 rw [List.replicate_add]
theorem directJobs_length (R:ℕ):(directJobs R).length=R*(R-1):=by
 unfold directJobs
 rw [show twoOrder=(fun i=>List.ofFn (twoEquiv i).symm) from rfl,PivotParameterOrder.attempts_length]
 simp
theorem directParams_empty (R:ℕ) (h:R≤1):paramWire twoEquiv (directJobs R)=[false]:=by
 have hz:(directJobs R).length=0:=by rw [directJobs_length,show R-1=0 by omega,Nat.mul_zero]
 have he:=List.length_eq_zero_iff.mp hz
 simp [paramWire,he]
theorem encoded_direct_params (R P:ℕ) (hR:2≤R) (hP:R≤P):
 let dims:=PivotParameterOrder.physicalRad twoB R 0
 ∃t≤(directJobs R).length*LengthOdometerLoop.stageClock 3 P+1,
 Ticks (TM2.step LengthOdometerLoop.machine) t
   (LengthOdometerLoop.cfg (some (.emit (LengthTupleEncode.start 3))) none (LocalOdometer.initialState dims) [false])
   (LengthOdometerLoop.cfg none (some true) (LocalOdometer.iterate (LocalOdometer.initialState dims) (directJobs R).length) (paramWire twoEquiv (directJobs R))):=by
 intro dims
 have hpos:∀i,0<dims i:=by
   intro i;fin_cases i
   · change 0<R-1;omega
   · change 0<R;omega
   · change 0<1;omega
 have hupper:∀i,dims i≤P:=by
   intro i;fin_cases i
   · change R-1≤P;omega
   · exact hP
   · change 1≤P;omega
 exact PivotParameterOrder.encoded_attempts twoEquiv R 0 P hpos hupper
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
