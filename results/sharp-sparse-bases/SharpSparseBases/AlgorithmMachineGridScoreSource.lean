module
public import SharpSparseBases.AlgorithmMachineGridScoreLoop
public import SharpSparseBases.AlgorithmMachineLocalGridClear
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open scoped BigOperators
open GridScoreLoop
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

noncomputable def term (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (q:Job X Y b a):GridScoreLoop.Term :=
  by classical exact ⟨decide (0≤(coefficient B RT q).num),
    num F S base q * (coefficient B RT q).num.natAbs,
    ((Finset.univ.erase q).toList).map (effectiveDen S B RT)⟩

noncomputable def termList (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a:ℕ):List GridScoreLoop.Term :=
  (Finset.univ : Finset (Job X Y b a)).toList.map (term F S base B RT)

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem term_mag (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (q:Job X Y b a):
    (term F S base B RT q).num*(term F S base B RT q).factors.prod=clearedMag F S base B RT q := by
  classical
  simp [term,clearedMag,complement]

theorem pos_fold (p:ℕ) (ts:List GridScoreLoop.Term):
    totalPos p ts=p+(ts.map fun t=>if t.pos then t.num*t.factors.prod else 0).sum:=by
  induction ts generalizing p with
  | nil=>simp [totalPos]
  | cons t ts ih=>simp [totalPos,ih,newPos];cases t.pos <;> simp [Nat.add_comm,Nat.add_assoc]

theorem neg_fold (n:ℕ) (ts:List GridScoreLoop.Term):
    totalNeg n ts=n+(ts.map fun t=>if t.pos then 0 else t.num*t.factors.prod).sum:=by
  induction ts generalizing n with
  | nil=>simp [totalNeg]
  | cons t ts ih=>simp [totalNeg,ih,newNeg];cases t.pos <;> simp [Nat.add_comm,Nat.add_assoc]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem termList_parts (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a:ℕ):
    totalPos 0 (termList F S base B RT a)=positivePart F S base B RT a ∧
    totalNeg 0 (termList F S base B RT a)=negativePart F S base B RT a := by
  classical
  rw [pos_fold,neg_fold]
  simp only [zero_add,termList,List.map_map]
  constructor
  · unfold positivePart
    rw [Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Function.comp_apply,term_mag]
    by_cases h:0≤(coefficient B RT q).num <;> simp [term,h]
  · unfold negativePart
    rw [Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Function.comp_apply,term_mag]
    by_cases h:0≤(coefficient B RT q).num <;> simp [term,h]

theorem valid_of_totals (w p n:ℕ) (ts:List GridScoreLoop.Term)
    (hterms:∀t∈ts,t.num<2^w ∧ ∀y∈t.factors,0<y ∧ y<2^w)
    (hp:totalPos p ts<2^w) (hn:totalNeg n ts<2^w):
    valid w p n ts := by
  induction ts generalizing p n with
  | nil=>trivial
  | cons t ts ih=>
    have ht:=hterms t (by simp)
    simp only [totalPos,totalNeg] at hp hn
    refine ⟨ht.1,ht.2,?_,ih (newPos p t) (newNeg n t) (fun q hq=>hterms q (by simp [hq])) hp hn⟩
    rw [pos_fold] at hp
    rw [neg_fold] at hn
    cases hs:t.pos <;> simp [hs,newPos,newNeg] at hp hn ⊢ <;> omega

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem source_term_valid (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a w:ℕ)
    (hn:∀q:Job X Y b a,num F S base q*(coefficient B RT q).num.natAbs<2^w)
    (hd:∀q:Job X Y b a,effectiveDen S B RT q<2^w)
    (hp:positivePart F S base B RT a<2^w) (hm:negativePart F S base B RT a<2^w):
    valid w 0 0 (termList F S base B RT a) := by
  apply valid_of_totals
  · intro t ht
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
    refine ⟨hn q,?_⟩
    intro y hy
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hy
    exact ⟨effectiveDen_pos S base B RT j,hd j⟩
  · rw [(termList_parts F S base B RT a).1]; exact hp
  · rw [(termList_parts F S base B RT a).2]; exact hm

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem encoded_grid_score (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a w:ℕ)
    (hn:∀q:Job X Y b a,num F S base q*(coefficient B RT q).num.natAbs<2^w)
    (hd:∀q:Job X Y b a,effectiveDen S B RT q<2^w)
    (hp:positivePart F S base B RT a<2^w) (hm:negativePart F S base B RT a<2^w):
    let ts:=termList F S base B RT a
    let f:Flags:=(false,false)
    ∃ t≤price w ts, ∃ v,
      ConditionalTM2.Ticks (Turing.TM2.step GridScoreLoop.machine) t
        (GridScoreLoop.cfg (some (.head f)) none w 0 0 f (stream w ts) [] [])
        (GridScoreLoop.cfg none v w (positivePart F S base B RT a) (negativePart F S base B RT a)
          (finalFlags f ts) [] [] []) ∧
      ((positivePart F S base B RT a:ℚ)-(negativePart F S base B RT a:ℚ)) /
        commonDen (X:=X) (Y:=Y) S B RT a=gridEvaluate F S base a B RT := by
  dsimp only
  obtain ⟨t,ht,v,hr⟩:=encoded_terms w 0 0 (false,false) (termList F S base B RT a) none
    (source_term_valid F S base B RT a w hn hd hp hm)
  rw [(termList_parts F S base B RT a).1,(termList_parts F S base B RT a).2] at hr
  exact ⟨t,ht,v,hr,cleared_grid_score F S base B RT a⟩

end SharpSparseBases.Algorithm.Binary.GridJobs
