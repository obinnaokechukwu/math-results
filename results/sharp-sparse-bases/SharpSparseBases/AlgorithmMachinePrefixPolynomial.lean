module
public import SharpSparseBases.AlgorithmMachineRawArgmaxPolynomial
import Mathlib.Tactic

/-! Polynomial clock for an actual raw-source weighted first argmax
and prefix append. The candidate generator is not included here. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixSelect
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
theorem prefixWire_bound (pre:List ℕ) (L:ℕ) (h:∀ r∈pre,r≤L):
    (PrefixRankAppend.wire pre).length≤pre.length*(L+2)+1 := by
  induction pre with
  | nil=>simp [PrefixRankAppend.wire]
  | cons r rs ih=>
    have hr:=h r (by simp)
    have hs:=ih (fun r hr=>h r (by simp [hr]))
    unfold PrefixRankAppend.wire at hs ⊢
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul,Recount.addrWire,List.length_replicate,List.length_nil] at *
    omega

def priceLimit (v J s L K P:ℕ):ℕ:=
  RawArgmax.priceLimit v J s L K+2*(P*(L+2)+1)+L+2*v+13
def inputLimit (v J s L K D P:ℕ):ℕ:=
  RawArgmax.inputLimit v J s L K D+P*(L+2)+1
def clockLimit (v J s L K D P:ℕ):ℕ:=
  priceLimit v J s L K P*(1+4*(2*(inputLimit v J s L K D P+priceLimit v J s L K P*4)+3))
theorem uniform_clock (v J s L K D P:ℕ) (ds:List ℕ) (cs:List RawArgmax.Candidate)
    (pre:List ℕ) (j:ℕ) (hc:∀ c∈cs,c.DimBounds ds J s L)
    (hK:cs.length≤K) (hD:ds.length≤D) (hP:pre.length≤P) (hpre:∀ r∈pre,r≤L) (hj:j≤L):
    clock v ds L cs pre j≤clockLimit v J s L K D P := by
  have hw:=(prefixWire_bound pre L hpre).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hP) 1)
  have hp:RawArgmax.price v ds L cs≤RawArgmax.priceLimit v J s L K:=by
    exact (RawArgmax.uniform_price v J s L ds cs hc).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) _)
  have hi:RawArgmax.inputLength v ds cs≤RawArgmax.inputLimit v J s L K D:=by
    unfold RawArgmax.inputLimit
    exact (RawArgmax.uniform_input v J s L ds cs hc).trans (by gcongr)
  have hprice:price v ds L cs pre j≤priceLimit v J s L K P:=by unfold price priceLimit;omega
  have hin:inputLength v ds cs pre ≤ inputLimit v J s L K D P:=by unfold inputLength inputLimit;omega
  unfold clock clockLimit
  dsimp only
  gcongr

def weightedClock (R C N b g k:ℕ):ℕ:=
  let V:=RawArgmax.sourceWidth R C N b g k
  let J:=RawArgmax.termCount R C N b
  let S:=RawArgmax.sourceScalar R C N b g k
  clockLimit V J S N N J b

theorem weighted_step_uniform_one_tape {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))) (xs:List (ColumnToken b N))
    (hs:∀ s∈ss,s.length≤N) (hl:pre.length+1+ss.length≤b)
    (hne:AllNonempty ss) (hx:xs≠[]) (hxs:xs.length≤N):
    let ts:=signedTerms b g k I marks
    let V:=RawArgmax.sourceWidth R C N b g k
    let ds:=SelectedMultiplier.denominators ts
    let c:=RawArgmax.sourceCandidate (k+2) (N+4) 0 (9*(N+1)) V pre ss ts rankToken
    let cs:=xs.map c
    ∃ x,argmax (fun x=>evalScore ts (pre++[x]) ss) xs=some x ∧
      ∃ z:TapeCfg Alphabet Phase Register,∃ t≤weightedClock R C N b g k,
        TrCfg (output (RawArgmax.scan ds false none cs).1 V ds (ranks (pre++[x]))) z ∧
        Ticks (TM1.step (tr machine)) t (packedTape (inputLength V ds cs (ranks pre)) (input V ds cs (ranks pre))) z := by
  intro ts V ds c cs
  have hcount:ts.length=RawArgmax.termCount R C N b:=signedTerms_length g k I marks
  have hV:clearedWidth ts.length (signedTermWidth R C N b g k) (b*(N+4)+1)+1=V:=by rw [hcount];rfl
  have h:=weighted_step_one_tape hN g k I marks pre ss xs hs hl hne hx
  dsimp only at h
  rw [hV] at h
  obtain ⟨x,hx,z,t,ht,hr,htrace⟩:=h
  refine ⟨x,hx,z,t,ht.trans ?_,hr,htrace⟩
  change clock V ds N cs (ranks pre) x.2.val≤_
  unfold weightedClock
  dsimp only
  apply uniform_clock
  · intro a ha
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ha
    exact RawArgmax.sourceCandidate_dims hN g k I marks pre ss y hs hl
  · simpa [cs] using hxs
  · simp [ds,SelectedMultiplier.denominators,hcount]
  · simp [ranks];omega
  · intro r hr
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hr
    exact Nat.le_of_lt y.2.isLt
  · exact Nat.le_of_lt x.2.isLt
end SharpSparseBases.Algorithm.Binary.PrefixSelect
