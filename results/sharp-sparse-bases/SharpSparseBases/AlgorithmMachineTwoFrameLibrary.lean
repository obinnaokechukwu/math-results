module
public import SharpSparseBases.AlgorithmMachineTwoFramePlanTrial
public import SharpSparseBases.AlgorithmMachineTwoTemplateBits

/-! Canonical deduplicated physical source-word inventory. Finite
routing never requires a precomputed frame, and all dynamic words
are either actual original data or simple parameter-derived words. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFrameLibrary
open TwoFramePlanInitial TwoCountJobs TwoScoreSource TwoTableLoopSource
inductive Base
  | empty | falseOne | falseTwo | zeroN | zeroR | zeroC | zeroB | zeroT
  | radixR | radixC | zeroW | oneW | revOneW | zeroV | revOneV | denomOne
  | pad | future (initial:Bool) | cap (initial pair:Bool) | query (initial pair:Bool)
  | table | dense (side:Bool) | tail
  deriving DecidableEq,Fintype

def field (initial pair:Bool) (i:Fin 12):Base:=
  if i=0 then .cap initial pair else if i=1 then .falseOne else if i=2 then .zeroW
  else if i=3 then .falseOne else if i=5 then .falseTwo else if i=6 then .query initial pair
  else if i=7 then .falseOne else if i=8 then .zeroW else if i=9 then .pad
  else if i=10 then .revOneV else .empty
def word (initial pair:Bool):TwoFramePlanCore.Word→Base
  | .empty=>.empty | .falseOne=>.falseOne | .zeroN=>.zeroN
  | .zeroW=>.zeroW | .oneW=>.oneW | .revOneW=>.revOneW | .ell=>.future initial
  | .field i=>field initial pair i | .table=>.table | .prefix=>.falseOne | .row _=>.empty
def branch (initial pair:Bool):TwoFramePlanBranch.Code→Base
  | .empty=>.empty | .table=>.table | .falseOne=>.falseOne
  | .raw j=>word initial pair j
  | .radixHi i=>if i=0 then .radixR else if i=2 then .radixC else if pair then .radixR else .empty
def sample:TwoFramePlanInitial.Key→Base
  | .empty=>.empty | .zeroV=>.zeroV | .denomOne=>.denomOne
  | .zeroN=>.zeroN | .zeroB=>.zeroB | .branch init pair j=>branch init pair j
def route:TwoFramePlanTrial.Key→Base
  | .sample j=>sample j | .empty=>.empty | .zeroN=>.zeroN | .zeroR=>.zeroR
  | .zeroC=>.zeroC | .zeroT=>.zeroT | .dense b=>.dense b | .tail=>.tail
def deg (initial pair:Bool) (B k:ℕ):Degree:=
  let l:=if initial then B else B-1
  if pair then [l,k-1,k-1] else [l,k-1]
def value (N R r B k t:ℕ) (tab I M out:List Bool):Base→List Bool
  | .empty=>[] | .falseOne=>[false] | .falseTwo=>[false,false]
  | .zeroN=>List.replicate N false | .zeroR=>List.replicate R false
  | .zeroC=>List.replicate r false | .zeroB=>List.replicate B false
  | .zeroT=>List.replicate t false | .radixR=>List.replicate (R-1) false
  | .radixC=>List.replicate (r-1) false | .zeroW=>bits (width N B) 0
  | .oneW=>bits (width N B) 1 | .revOneW=>(bits (width N B) 1).reverse
  | .zeroV=>bits (scaleWidth N B R r) 0 | .revOneV=>(bits (scaleWidth N B R r) 1).reverse
  | .denomOne=>MultiplierProduct.wire (scaleWidth N B R r) [1]
  | .pad=>List.replicate (scaleWidth N B R r-width N B) false
  | .future b=>List.replicate (if b then B else B-1) true
  | .cap a b=>OdometerInit.capsWire (deg a b B k)
  | .query a b=>AddressPair.degreeSingle (width N B) (deg a b B k)
  | .table=>tab | .dense false=>I | .dense true=>M | .tail=>out

set_option maxHeartbeats 500000 in
theorem field_exact (N R r B k t:ℕ) (tab I M out:List Bool) (init pair:Bool) (j:Fin 12):
    staticFields (N:=N) pair B (scaleWidth N B R r) (if init then B else B-1) k 1 j=
      value N R r B k t tab I M out (field init pair j):=by
  have hw:width N B ≤ scaleWidth N B R r:=TwoScoreSource.scaleWidth_le N B R r
  fin_cases j <;> first
    | rfl
    | (cases init <;> cases pair <;> rfl)
    | (simp [staticFields,rawFields,field,value,Nat.add_sub_of_le hw,OnesWire.bits_zero_word])
theorem word_exact (N R r B k t:ℕ) (tab I M out:List Bool) (init pair:Bool) (j:TwoFramePlanCore.Word):
    TwoFramePlanCore.value N (width N B) (if init then B else B-1)
      (staticFields (N:=N) pair B (scaleWidth N B R r) (if init then B else B-1) k 1) tab [false] [] [] j=
      value N R r B k t tab I M out (word init pair j):=by
  cases j with
  | field j=>exact field_exact N R r B k t tab I M out init pair j
  | row b=>cases b <;> rfl
  | _=>rfl
theorem branch_exact (N R r B k t:ℕ) (tab I M out:List Bool) (init pair:Bool) (j:TwoFramePlanBranch.Code):
    TwoFramePlanInitial.denote N R r B k tab (.branch init pair j)=
      value N R r B k t tab I M out (branch init pair j):=by
  cases j with
  | raw j=>exact word_exact N R r B k t tab I M out init pair j
  | radixHi j=>fin_cases j <;> cases pair <;> rfl
  | _=>rfl
theorem sample_exact (N R r B k t:ℕ) (tab I M out:List Bool) (j:TwoFramePlanInitial.Key):
    TwoFramePlanInitial.denote N R r B k tab j=value N R r B k t tab I M out (sample j):=by
  cases j with
  | branch init pair j=>exact branch_exact N R r B k t tab I M out init pair j
  | _=>rfl
theorem route_exact (N R r B k t:ℕ) (tab I M out:List Bool) (j:TwoFramePlanTrial.Key):
    TwoFramePlanTrial.value N R r B k t tab I M out j=value N R r B k t tab I M out (route j):=by
  cases j with
  | sample j=>exact sample_exact N R r B k t tab I M out j
  | dense b=>cases b <;> rfl
  | _=>rfl
end SharpSparseBases.Algorithm.Binary.TwoFrameLibrary
