module
public import SharpSparseBases.AlgorithmMachineDirectPivotHostSource
public import SharpSparseBases.AlgorithmMachineAdaptivePivotBranch
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectPivotHost
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm PivotAttemptCycle
noncomputable section
deriving instance Fintype for Phase
end
instance:Inhabited Control:=⟨.done⟩
theorem finite_support:∃S,TM1.Supports (tr DirectPivotHost.machine) S:=SingletonTape.finite_support _

def prepP (P w:ℕ):ℕ:=6*P+10+(3*P+4)+(3*P+4)+(2*w+5)+(3*w+4)+(2*w+3)+
 (2*P)*(6*w+11)+7+1
theorem prep_bound (R N r P w:ℕ) (hR:R≤P) (hN:N≤P) (hr:r≤P):
 prepClock R N r w≤prepP P w:=by
 rw [prepClock,AuxiliaryCostWire.price_bits]
 have H:(List.ofFn (rad R N)).sum=R+N:=by simp [rad,List.ofFn_succ]
 rw [H]
 have hT:PivotTokenFields.cost (dimensions R N r) 0=2*R+3+(2*N+3)+(2*r+3):=by
   simp [PivotTokenFields.cost,dimensions,List.ofFn_succ]
   omega
 rw [hT]
 have hm:=Nat.mul_le_mul_right (6*w+11) (show R+N≤2*P by omega)
 unfold prepP
 omega

def paramP (P:ℕ):ℕ:=2*(2*P+4)+1+1+3+2+1+P*P*LengthOdometerLoop.stageClock 3 P+2
theorem param_bound (R N P:ℕ) (hR:R≤P) (hN:N≤P):
 paramClock R N P≤paramP P:=by
 have hcopy:=PivotRawParams.copy_price_bound (rad R N) P (by intro i;fin_cases i <;> assumption)
 have hjobs:(directJobs R).length≤P*P:=by
   rw [directJobs_length]
   exact Nat.mul_le_mul hR (by omega)
 have hmul:=Nat.mul_le_mul_right (LengthOdometerLoop.stageClock 3 P) hjobs
 unfold paramClock paramP
 omega

def preP (P w:ℕ):ℕ:=prepP P w+DirectRequestLoop.clockP P+paramP P+
 compactClock 0 P w (DirectRequestLoop.requestSize P)
def inputP (P w:ℕ):ℕ:=inputBound P P P w (DirectRequestLoop.tableSize P)
def hostP (P w:ℕ):ℕ:=preP P w+Fintype.card Bank*(inputP P w+preP P w*4+1)+2
theorem host_bound {R r N:ℕ} (T:TwoTable R r N) (P w:ℕ) (hR:R≤P) (hr:r≤P) (hN:N≤P):
 hostClock R N r w (sourceTable T).length P≤hostP P w:=by
 have htable: (sourceTable T).length≤DirectRequestLoop.tableSize P:=DirectRequestLoop.table_bound T P hR hr hN
 have hpre:preDrainClock R N r w (sourceTable T).length P≤preP P w:=by
   unfold preDrainClock preP
   have h1:=prep_bound R N r P w hR hN hr
   have h2:DirectRequestLoop.clock R r N (sourceTable T).length≤DirectRequestLoop.clockP P:=
     DirectRequestLoop.clock_mono hR hr hN htable
   have h3:=param_bound R N P hR hN
   omega
 have hin:inputBound R N r w (sourceTable T).length≤ inputP P w:=by unfold inputP inputBound;omega
 unfold hostClock hostP
 gcongr

set_option maxHeartbeats 3000000 in
theorem encoded_source_compact_one_tape {R r N:ℕ} (T:TwoTable R r N) (S P w:ℕ)
 (hw:AxisCompactWidth.pivotWidth 0 S P≤w) (hwpos:0<w) (hP:P<2^w)
 (hR:R≤P) (hr:r≤P) (hN:N≤P) (hRpos:0<R) (hNpos:0<N):
 ∃z:TapeCfg Alphabet Control Register,∃n≤SingletonTape.ordinaryClock (inputP P w) (hostP P w) 4,
 TrCfg (output (sourceTable T) R N r w (expected T)) z ∧
 Ticks (TM1.step (tr DirectPivotHost.machine)) n
   (packedTape (inputP P w) (input (sourceTable T) R N r w)) z:=by
 obtain ⟨n,hn,h⟩:=encoded_source T S P w hw hwpos hP hR hr hN hRpos hNpos
 have htable:(sourceTable T).length≤DirectRequestLoop.tableSize P:=DirectRequestLoop.table_bound T P hR hr hN
 have hin:inputBound R N r w (sourceTable T).length≤ inputP P w:=by unfold inputP inputBound;omega
 have hb:Bounded (input (sourceTable T) R N r w).stk (inputP P w):=fun j=>(input_bound _ _ _ _ _ j).trans hin
 exact SingletonTape.translated DirectPivotHost.machine _ _ _ n _ 4 hb (hn.trans (host_bound T P w hR hr hN)) stack_calls h
end SharpSparseBases.Algorithm.Binary.DirectPivotHost
