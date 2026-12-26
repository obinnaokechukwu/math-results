module
public import SharpSparseBases.AlgorithmMachinePivotAttemptWidth
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy
open PivotRawAttemptRoute PivotRawAttemptMachine LocalOdometer
open Turing ConditionalTM2
open scoped BigOperators
def rawBudget {d:ℕ} (r:Fin (d+2)→ℕ) (R N C P w L:ℕ) (req:List Recount.Request) (res:List Bool):ℕ:=
 Fintype.card (AtomBank d)*(2*L+4)+2+
   ((d+4)*(2*P+3)+1+(2*(R-1)+5)+(d*(2*P+5)+1)+
    (3*P+10+2*P*(2*w+3))+
    (ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1+
     ClassDense.clock (d+2) P (List.ofFn r).sum (capacity (initialState r)) w P req res+1+
     2*(Recount.recountWire req).length+req.length+5)+1)+
   (Fintype.card (SrcBank d)*(2*L+4)+2)+PivotDensePrepared.densePriceP (d+2) R N C P w L+1
def decodeBudget (d P:ℕ):ℕ:=(d+3)*(4*(P+1)+4)+2+(d+2)+(P+3)
def recordBudget (d P:ℕ):ℕ:=1+(d+3)*(2*(P+1)+1)
def cycleBudget (d P L U tailLimit rawClock:ℕ):ℕ:=
 let n:=1+decodeBudget d P+Fintype.card (RawBank d)*(2*L+4)+2+rawClock
 n+(Fintype.card (Bank d)*(U+n*4+1)+1)+2*(tailLimit+2)
theorem token_budget {d:ℕ} (src:Fin (d+4)→List Bool) (P:ℕ) (h:∀i,(src i).length≤P):
 PivotTokenFields.cost src 0≤(d+4)*(2*P+3):=by
 unfold PivotTokenFields.cost
 simp only [List.drop_zero,List.sum_ofFn]
 calc
   _ ≤ ∑ _i:Fin (d+4), (2*P+3) :=Finset.sum_le_sum (fun i _=>by have :=h i;omega)
   _ = _ := by simp
theorem mask_budget {d:ℕ} (lo hi:Fin d→ℕ) (P:ℕ) (h:∀i,lo i+hi i≤P):
 PivotRankMaskLoop.cost lo hi d≤d*(2*P+5):=by
 unfold PivotRankMaskLoop.cost
 rw [List.take_of_length_le (by simp)]
 simp only [List.sum_ofFn]
 calc
   _ ≤ ∑ _i:Fin d,(2*P+5):=Finset.sum_le_sum (fun i _=>by have :=h i;omega)
   _ = _ := by simp
theorem class_mono (K P L Cap w v:ℕ) (req:List Recount.Request) (res:List Bool) (hv:v≤P):
 ClassDense.clock K P L Cap w v req res≤ClassDense.clock K P L Cap w P req res:=by
 unfold ClassDense.clock ClassList.oneClock LevelMatch.clock
 exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _
theorem raw_clock_le {d:ℕ} (r:Fin (d+2)→ℕ) (R N C P w L s v:ℕ) (req:List Recount.Request) (res:List Bool)
 (tokenSrc':Fin (d+4)→List Bool) (lo hi:Fin d→ℕ)
 (hToken:∀i,(tokenSrc' i).length≤P) (hLo:∀i,lo i+hi i≤P) (hs:s≤P) (hv:v≤P):
 Fintype.card (AtomBank d)*(2*L+4)+2+
   (PivotTokenFields.cost tokenSrc' 0+1+(2*(R-1)+5)+(PivotRankMaskLoop.cost lo hi d+1)+
    (3*s+10+2*s*(2*w+3))+
    (ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1+
     ClassDense.clock (d+2) P (List.ofFn r).sum (capacity (initialState r)) w v req res+1+
     2*(Recount.recountWire req).length+req.length+5)+1)+
   (Fintype.card (SrcBank d)*(2*L+4)+2)+PivotDensePrepared.densePriceP (d+2) R N C P w L+1 ≤rawBudget r R N C P w L req res:=by
 have h1:=token_budget tokenSrc' P hToken
 have h2:=mask_budget lo hi P hLo
 have h3:=class_mono (d+2) P (List.ofFn r).sum (capacity (initialState r)) w v req res hv
 have h4:=Nat.mul_le_mul_right (2*w+3) (Nat.mul_le_mul_left 2 hs)
 unfold rawBudget
 omega
theorem decode_budget {d:ℕ} (x:Fin (d+3)→ℕ) (P:ℕ) (hx:∀i,x i≤P):
 decodePrice x≤decodeBudget d P:=by
 have hh:RawHeader.costFrom (PivotAttemptDecode.positiveFields x) 0≤(d+3)*(4*(P+1)+4):=by
   unfold RawHeader.costFrom RawHeader.pending
   simp only [List.drop_zero,List.map_ofFn,List.sum_ofFn]
   calc
     _ ≤ ∑ _i:Fin (d+3),(4*(P+1)+4):=Finset.sum_le_sum (fun i _=>by simp [PivotAttemptDecode.positiveFields];have :=hx i;omega)
     _ = _:=by simp
 unfold decodePrice decodeBudget
 have :=hx (Fin.last (d+2));omega
theorem record_budget {d:ℕ} (x:Fin (d+3)→ℕ) (P:ℕ) (hx:∀i,x i≤P):
 (PivotParameterOrder.keyRecord (List.ofFn x)).length≤recordBudget d P:=by
 unfold PivotParameterOrder.keyRecord recordBudget
 simp only [List.length_cons,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
 have hh:∑ i:Fin (d+3),(FieldParse.wire (List.replicate (x i+1) false)).length≤(d+3)*(2*(P+1)+1):=by
   calc
    _≤∑ _i:Fin (d+3),(2*(P+1)+1):=Finset.sum_le_sum (fun i _=>by simp [FieldParse.wire];have :=hx i;omega)
    _=_:=by simp
 omega
theorem cycle_budget_le {d:ℕ} (static raw:RawBank d→List Bool) (x:Fin (d+3)→ℕ) (suffix:List Bool)
 (P L U tailLimit t rawClock outLength:ℕ) (hx:∀i,x i≤P)
 (hRoute:∀j,Sum.elim static (decoded x suffix) (route j)=raw j) (hRaw:∀j,(raw j).length≤L)
 (ht:t≤rawClock) (ho:outLength≤tailLimit):
 cyclePrice static x suffix t U outLength≤cycleBudget d P L U tailLimit rawClock:=by
 have hD:=decode_budget x P hx
 have hCopy:=route_price_bound (@route d) (Sum.elim static (decoded x suffix)) L (fun j=>by rw [hRoute];exact hRaw j)
 let n:=1+decodePrice x+PivotAllFanout.price (@route d) (Sum.elim static (decoded x suffix))+t
 let n':=1+decodeBudget d P+Fintype.card (RawBank d)*(2*L+4)+2+rawClock
 have hn:n≤n':=by unfold n n';omega
 have hN:U+n*4+1≤U+n'*4+1:=by omega
 have hh:=Nat.mul_le_mul_left (Fintype.card (Bank d)) hN
 change n+(Fintype.card (Bank d)*(U+n*4+1)+1)+2*(outLength+2)≤n'+(Fintype.card (Bank d)*(U+n'*4+1)+1)+2*(tailLimit+2)
 omega
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
