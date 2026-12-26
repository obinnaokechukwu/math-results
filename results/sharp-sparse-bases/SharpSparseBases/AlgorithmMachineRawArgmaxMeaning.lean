module
public import SharpSparseBases.AlgorithmMachineRawArgmax
public import SharpSparseBases.AlgorithmMachineRawScoreLoopSource

/-! The physical left-to-right scan is exactly the source first-max
right-recursion, including all ties. A candidate's raw signed integer
score order is the source rational order for common remaining supports. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax

def prefer {α:Type} (f:α→ℚ) (a b:α):α:=if f b≤f a then a else b
theorem prefer_assoc {α:Type} (f:α→ℚ) (a b c:α) :
    prefer f (prefer f a b) c=prefer f a (prefer f b c) := by
  unfold prefer
  by_cases hab:f b≤f a <;> by_cases hbc:f c≤f b <;> by_cases hac:f c≤f a <;>
    simp [hab,hbc,hac] <;> linarith
def prefixBest {α:Type} (f:α→ℚ) (b:Option α) (x:α):Option α :=
  some (b.elim x (fun a=>prefer f a x))
def combineBest {α:Type} (f:α→ℚ) (a b:Option α):Option α :=
  match a,b with
  | none,b=>b
  | a,none=>a
  | some a,some b=>some (prefer f a b)
theorem combine_assoc {α:Type} (f:α→ℚ) (a b c:Option α) :
    combineBest f (combineBest f a b) c=combineBest f a (combineBest f b c) := by
  cases a <;> cases b <;> cases c <;> simp [combineBest,prefer_assoc]
theorem argmax_cons {α:Type} (f:α→ℚ) (x:α) (xs:List α):
    argmax f (x::xs)=combineBest f (some x) (argmax f xs):=by
  cases h:argmax f xs with
  | none=>simp [argmax,h,combineBest]
  | some y=>by_cases hh:f y≤f x <;> simp [argmax,h,combineBest,prefer,hh]
theorem fold_argmax {α:Type} (f:α→ℚ) (b:Option α) (xs:List α):
    xs.foldl (prefixBest f) b=combineBest f b (argmax f xs) := by
  induction xs generalizing b with
  | nil=>cases b <;> rfl
  | cons x xs ih=>
    rw [List.foldl_cons,ih,argmax_cons,←combine_assoc]
    cases b <;> rfl
theorem keep_iff (ds:List ℕ) (c old:Candidate) :
    keep ds c old=true ↔ c.score ds≤old.score ds := by
  unfold keep Candidate.score
  rw [decide_eq_true_eq,sub_le_sub_iff]
  exact_mod_cast Iff.rfl
theorem choose_equiv (ds:List ℕ) (b:Option Candidate) (c:Candidate):
    some (choose ds b c)=prefixBest (Candidate.score ds) b c := by
  cases b with
  | none=>rfl
  | some old=>
    unfold choose prefixBest prefer
    by_cases h:keep ds c old=true
    · have hh: c.score ds≤old.score ds:=(keep_iff ds c old).mp h
      simp [h,hh]
    · have hh:¬c.score ds≤old.score ds:=fun he=>h ((keep_iff ds c old).mpr he)
      simp [h,hh]
theorem scan_value (ds:List ℕ) (side:Bool) (b:Option Candidate) (cs:List Candidate):
    (scan ds side b cs).2=cs.foldl (prefixBest (Candidate.score ds)) b := by
  induction cs generalizing side b with
  | nil=>rfl
  | cons c cs ih=>rw [scan,ih,choose_equiv,List.foldl_cons]
theorem scan_argmax (ds:List ℕ) (side:Bool) (cs:List Candidate):
    (scan ds side none cs).2=argmax (Candidate.score ds) cs := by
  rw [scan_value,fold_argmax];rfl

def sourceCandidate {α:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α))
    (ts:List (CoefficientTerm α)) (token:α→List Bool) (x:α):Candidate :=
  ⟨token x,RawScoreLoop.sourceJobs b T W M V (pre++[x]) ss ts⟩
theorem sourceCandidate_order {α:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α))
    (ts:List (CoefficientTerm α)) (token:α→List Bool) (x y:α)
    (hn:AllNonempty ss):
    let C:=sourceCandidate b T W M V pre ss ts token
    let ds:=SelectedMultiplier.denominators ts
    (C x).score ds≤(C y).score ds ↔ evalScore ts (pre++[x]) ss≤evalScore ts (pre++[y]) ss := by
  intro C ds
  rw [←keep_iff]
  unfold keep
  rw [decide_eq_true_eq]
  change RawScoreLoop.sumPos ds (C x).jobs+RawScoreLoop.sumNeg ds (C y).jobs≤
    RawScoreLoop.sumPos ds (C y).jobs+RawScoreLoop.sumNeg ds (C x).jobs ↔ _
  have hpx:=RawScoreLoop.sourceJobs_pos b T W M V (pre++[x]) ss ts
  have hpy:=RawScoreLoop.sourceJobs_pos b T W M V (pre++[y]) ss ts
  have hnx:=RawScoreLoop.sourceJobs_neg b T W M V (pre++[x]) ss ts
  have hny:=RawScoreLoop.sourceJobs_neg b T W M V (pre++[y]) ss ts
  change RawScoreLoop.sumPos ds (RawScoreLoop.sourceJobs b T W M V (pre++[x]) ss ts)+
    RawScoreLoop.sumNeg ds (RawScoreLoop.sourceJobs b T W M V (pre++[y]) ss ts)≤
    RawScoreLoop.sumPos ds (RawScoreLoop.sourceJobs b T W M V (pre++[y]) ss ts)+
    RawScoreLoop.sumNeg ds (RawScoreLoop.sourceJobs b T W M V (pre++[x]) ss ts) ↔ _
  rw [hpx,hpy,hnx,hny]
  exact (score_compare_parts ts (pre++[x]) (pre++[y]) ss hn).symm
theorem argmax_map_order {α β:Type} (f:α→ℚ) (g:β→ℚ) (C:α→β)
    (h:∀ x y,g (C x)≤g (C y)↔f x≤f y) (xs:List α) :
    argmax g (xs.map C)=(argmax f xs).map C := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.map_cons,argmax,ih,argmax]
    cases ho:argmax f xs with
    | none=>rfl
    | some y=>by_cases hh:f y≤f x <;> simp [hh,h y x]
theorem sourceCandidate_argmax {α:Type} (b T W M V:ℕ) (pre:List α) (ss:List (List α))
    (ts:List (CoefficientTerm α)) (token:α→List Bool) (xs:List α) (hn:AllNonempty ss):
    let C:=sourceCandidate b T W M V pre ss ts token
    let ds:=SelectedMultiplier.denominators ts
    (scan ds false none (xs.map C)).2=(argmax (fun x=>evalScore ts (pre++[x]) ss) xs).map C := by
  intro C ds
  rw [scan_argmax]
  exact argmax_map_order _ _ C (fun x y=>sourceCandidate_order b T W M V pre ss ts token x y hn) xs

end SharpSparseBases.Algorithm.Binary.RawArgmax
