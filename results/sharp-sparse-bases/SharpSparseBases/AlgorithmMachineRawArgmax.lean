module
public import SharpSparseBases.AlgorithmMachineRawArgmaxHead

/-! Full actual shared-stream scan over finite candidates, with exact
stable first maximum and physically retained winner token. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000

def scan (ds:List ℕ) (side:Bool) (best:Option Candidate):List Candidate→Bool×Option Candidate
  | []=>(side,best)
  | c::cs=>scan ds (advance ds side best c) (some (choose ds best c)) cs
def price (w:ℕ) (ds:List ℕ) (L:ℕ) (cs:List Candidate):ℕ:=
  (cs.map (headPrice w ds L)).sum+3
def output (side:Bool) (w:ℕ) (ds:List ℕ) (best:Option Candidate):Cfg:=
  ⟨none,if best.isSome then some side else none,
    paired side (bits w 0) (MultiplierProduct.wire w ds) [] [] []
      (bestPos w ds best) (bestNeg w ds best) [] (bestToken best)⟩

set_option linter.unusedSimpArgs false in
theorem finish (side:Bool) (w:ℕ) (ds:List ℕ) (best:Option Candidate) (r:Register):
    Ticks (TM2.step machine) 3 (ready side w ds [false] best r) (output side w ds best) := by
  let s:=(output side w ds best).stk
  let q:=if best.isSome then some side else none
  have hs:(paired side (bits w 0) (MultiplierProduct.wire w ds) [false] [] [] (bestPos w ds best) (bestNeg w ds best) [] (bestToken best)) streamBank=[false]:=by cases side <;> rfl
  have h₁:TM2.step machine (ready side w ds [false] best r)=
      some (active (.done side best.isSome) (some false) s):=by
    simp only [TM2.step,TM2.stepAux,ready,active,machine,hs,List.head?_cons,List.tail_cons]
    rw [stream_replace]
    rfl
  have h₂:TM2.step machine (active (.done side best.isSome) (some false) s)=some (active .halted q s):=rfl
  have h₃:TM2.step machine (active .halted q s)=some (output side w ds best):=rfl
  exact Ticks.cons h₁ (Ticks.cons h₂ (ticks_one h₃))

theorem choose_guard (w:ℕ) (ds:List ℕ) (best:Option Candidate) (c:Candidate)
    (hc:c.guard w ds) (hb:∀ old∈best,old.guard w ds): (choose ds best c).guard w ds := by
  cases best with
  | none=>exact hc
  | some old=>
    have h:=hb old (by simp)
    change (if keep ds c old then old else c).guard w ds
    split <;> assumption
theorem choose_token_bound (ds:List ℕ) (best:Option Candidate) (c:Candidate) (L:ℕ)
    (hc:c.token.length≤L) (hb:(bestToken best).length≤L):
    (choose ds best c).token.length≤L := by
  cases best with
  | none=>exact hc
  | some old=>
    change (if keep ds c old then old else c).token.length≤L
    split
    · exact hb
    · exact hc

theorem encoded_from (side:Bool) (w:ℕ) (ds:List ℕ) (L:ℕ) (best:Option Candidate) (cs:List Candidate) (r:Register)
    (hc:∀ c∈cs,c.valid w ds ∧ c.guard w ds ∧ c.token.length≤L)
    (hb:∀ old∈best,old.guard w ds)
    (hL:(bestToken best).length≤L):
    ∃ n≤price w ds L cs,Ticks (TM2.step machine) n (ready side w ds (wire cs) best r)
      (output (scan ds side best cs).1 w ds (scan ds side best cs).2) := by
  induction cs generalizing side best r with
  | nil=>exact ⟨3,by simp [price],finish side w ds best r⟩
  | cons c cs ih=>
    have h:=hc c (by simp)
    obtain ⟨n,hn,r',ht⟩:=head_run side w ds c best (wire cs) r L h.1 h.2.1 hb hL
    have hb':∀ old∈some (choose ds best c),old.guard w ds:=by
      intro old ho
      have he:old=choose ds best c:=by simpa using ho.symm
      exact he.symm ▸ choose_guard w ds best c h.2.1 hb
    have hL':(bestToken (some (choose ds best c))).length≤L:=choose_token_bound ds best c L h.2.2 hL
    obtain ⟨m,hm,hu⟩:=ih (advance ds side best c) (some (choose ds best c)) r'
      (fun x hx=>hc x (by simp [hx])) hb' hL'
    have hw:wire (c::cs)=c.wire++wire cs:=by simp [wire,List.append_assoc]
    rw [hw]
    refine ⟨n+m,?_,ticks_join ht hu⟩
    have he:price w ds L (c::cs)=headPrice w ds L c+price w ds L cs:=by simp [price,Nat.add_assoc]
    rw [he]
    omega

theorem encoded (w:ℕ) (ds:List ℕ) (L:ℕ) (cs:List Candidate)
    (hc:∀ c∈cs,c.valid w ds ∧ c.guard w ds ∧ c.token.length≤L):
    ∃ n≤price w ds L cs,Ticks (TM2.step machine) n (input w ds cs)
      (output (scan ds false none cs).1 w ds (scan ds false none cs).2) :=
  encoded_from false w ds L none cs none hc (by simp) (by simp [bestToken])

end SharpSparseBases.Algorithm.Binary.RawArgmax
