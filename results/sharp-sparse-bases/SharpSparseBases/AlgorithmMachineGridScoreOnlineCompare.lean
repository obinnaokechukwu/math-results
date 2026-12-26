module
public import SharpSparseBases.AlgorithmMachineGridScoreOnlineBounds
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOnline
open GridJobs
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem raw_fold_compare (F:Finset (GridCell X Y Z)) (S T:GridSupports Z b) (baseS:SupportAssignment S)
    (baseT:SupportAssignment T) (h:∀s,(S s).card=(T s).card) (B RT:ℕ) (qs:List (Job X Y b a))
    (hqs:qs.Perm ((Finset.univ:Finset (Job X Y b a)).toList)):
    let A:=(qs.map (rawAtom F S baseS B RT)).foldl step zero
    let B':=(qs.map (rawAtom F T baseT B RT)).foldl step zero
    gridEvaluate F S baseS a B RT≤gridEvaluate F T baseT a B RT ↔
      A.pos+B'.neg≤B'.pos+A.neg:=by
  dsimp only
  let A:=(qs.map (rawAtom F S baseS B RT)).foldl step zero
  let B':=(qs.map (rawAtom F T baseT B RT)).foldl step zero
  obtain ⟨hvA,hA⟩:=raw_fold_source F S baseS B RT qs hqs
  obtain ⟨hvB,hB⟩:=raw_fold_source F T baseT B RT qs hqs
  have hden:A.den=B'.den:=raw_fold_den_congr F S T baseS baseT h B RT qs
  change value A=gridEvaluate F S baseS a B RT at hvA
  change value B'=gridEvaluate F T baseT a B RT at hvB
  rw [←hvA,←hvB]
  change value A≤value B' ↔ _
  unfold value
  rw [←hden]
  have hp:(0:ℚ)<A.den:=by exact_mod_cast hA
  rw [div_le_div_iff_of_pos_right hp]
  constructor
  · intro hh
    exact_mod_cast (show (A.pos:ℚ)+B'.neg≤B'.pos+A.neg by linarith)
  · intro hh
    have H:(A.pos:ℚ)+B'.neg≤B'.pos+A.neg:=by exact_mod_cast hh
    linarith

omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem raw_source_prefix (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT p c:ℕ) (hB:B≤2^c) (hRT:RT≤2^c) (hs:∀s,(S s).card≤2^p)
    (qs:List (Job X Y b a)) (J:ℕ) (hJ:qs.length≤J) (k:ℕ):
    let L:=p*(2*(a+1)*d)+c
    let pre:=qs.take k
    let s:=(pre.map (rawAtom F S base B RT)).foldl step zero
    s.Budget (2^L) pre.length ∧
      s.den<2^(scoreWidth J L) ∧ s.pos<2^(scoreWidth J L) ∧ s.neg<2^(scoreWidth J L) :=by
  dsimp only
  let L:=p*(2*(a+1)*d)+c
  let pre:=qs.take k
  let s:=(pre.map (rawAtom F S base B RT)).foldl step zero
  have hpre:∀q∈pre.map (rawAtom F S base B RT),q.num≤2^L ∧ q.den≤2^L:=by
    intro q hq
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hq
    exact rawAtom_bound F S base B RT p c hB hRT hs j
  have hb:s.Budget (2^L) pre.length:=by
    simpa [s] using fold_budget zero (pre.map (rawAtom F S base B RT)) (2^L) 0 (zero_budget _) hpre
  refine ⟨hb,?_⟩
  exact state_budget_fit s J L pre.length (by change (qs.take k).length≤J;rw [List.length_take];exact (Nat.min_le_right _ _).trans hJ) hb

omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem raw_source_next_words (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT p c:ℕ) (hB:B≤2^c) (hRT:RT≤2^c) (hs:∀s,(S s).card≤2^p)
    (qs:List (Job X Y b a)) (J:ℕ) (hJ:qs.length≤J) (k:ℕ) (hk:k<qs.length):
    let L:=p*(2*(a+1)*d)+c
    let w:=scoreWidth J L
    let s:=((qs.take k).map (rawAtom F S base B RT)).foldl step zero
    let q:=rawAtom F S base B RT qs[k]
    s.den<2^w ∧ s.pos<2^w ∧ s.neg<2^w ∧ q.num<2^w ∧ q.den<2^w ∧
    s.den*q.num<2^w ∧ (step s q).den<2^w ∧ (step s q).pos<2^w ∧ (step s q).neg<2^w:=by
  dsimp only
  let L:=p*(2*(a+1)*d)+c
  let s:=((qs.take k).map (rawAtom F S base B RT)).foldl step zero
  let q:=rawAtom F S base B RT qs[k]
  have hb:= (raw_source_prefix F S base B RT p c hB hRT hs qs J hJ k).1
  have hlen:(qs.take k).length=k:=by simp [List.length_take,Nat.min_eq_left hk.le]
  rw [hlen] at hb
  have hq:=rawAtom_bound F S base B RT p c hB hRT hs qs[k]
  exact step_words_fit s q J L k (by omega) hb hq.1 hq.2

end SharpSparseBases.Algorithm.Binary.GridOnline
