module
public import SharpSparseBases.AlgorithmMachineRawArgmaxCompare

/-! One complete raw candidate head, including paid source-token load,
initial zero words, source coefficient score, and stable best update. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000

def Candidate.pos (c:Candidate) (ds:List ℕ):ℕ:=RawScoreLoop.sumPos ds c.jobs
def Candidate.neg (c:Candidate) (ds:List ℕ):ℕ:=RawScoreLoop.sumNeg ds c.jobs
def Candidate.score (ds:List ℕ) (c:Candidate):ℚ:=(c.pos ds:ℚ)-(c.neg ds:ℚ)
def Candidate.valid (w:ℕ) (ds:List ℕ) (c:Candidate):Prop :=
  (∀ j∈c.jobs,j.Valid ds ∧ j.accWidth=w) ∧
  c.pos ds<2^w ∧ c.neg ds<2^w
def Candidate.guard (w:ℕ) (ds:List ℕ) (c:Candidate):Prop :=
  2*c.pos ds<2^w ∧ 2*c.neg ds<2^w
def keep (ds:List ℕ) (c old:Candidate):Bool := decide (c.pos ds+old.neg ds≤old.pos ds+c.neg ds)
def choose (ds:List ℕ) (best:Option Candidate) (c:Candidate):Candidate :=
  match best with | none=>c | some old=>if keep ds c old then old else c
def advance (ds:List ℕ) (side:Bool) (best:Option Candidate) (c:Candidate):Bool :=
  match best with | none=> !side | some old=>nextSide side (keep ds c old)
def bestPos (w:ℕ) (ds:List ℕ) (best:Option Candidate):List Bool :=
  best.elim [] (fun c=>bits w (c.pos ds))
def bestNeg (w:ℕ) (ds:List ℕ) (best:Option Candidate):List Bool :=
  best.elim [] (fun c=>bits w (c.neg ds))
def bestToken (best:Option Candidate):List Bool:=best.elim [] Candidate.token
def ready (side:Bool) (w:ℕ) (ds:List ℕ) (stream:List Bool) (best:Option Candidate) (r:Register):Cfg:=
  active (.next side best.isSome) r
    (paired side (bits w 0) (MultiplierProduct.wire w ds) stream [] []
      (bestPos w ds best) (bestNeg w ds best) [] (bestToken best))
def headPrice (w:ℕ) (ds:List ℕ) (L:ℕ) (c:Candidate):ℕ :=
  RawScoreLoop.price ds c.jobs+44*w+3*c.token.length+L+61
theorem stream_replace (side:Bool) (z den stream next np nn op on nt ot:List Bool) :
    Function.update (paired side z den stream np nn op on nt ot) streamBank next=
      paired side z den next np nn op on nt ot := by
  funext j
  cases side <;> cases j with
  | raw k=>cases k with
    | inl k=>rfl
    | inr k=>cases k <;> rename_i b <;> cases b <;> rfl
  | token b=>cases b <;> rfl
  | _=>rfl
set_option linter.unusedSimpArgs false in
theorem header_step (side hasOld:Bool) (z den stream op on ot:List Bool) (r:Register):
    TM2.step machine (active (.next side hasOld) r (paired side z den (true::stream) [] [] op on [] ot))=
      some (active (.token side hasOld .marker) (some true) (paired side z den stream [] [] op on [] ot)) := by
  have h:(paired side z den (true::stream) [] [] op on [] ot) streamBank=true::stream:=by cases side <;> rfl
  simp only [TM2.step,TM2.stepAux,machine,active,h,List.head?_cons,List.tail_cons]
  rw [stream_replace]

theorem head_run (side:Bool) (w:ℕ) (ds:List ℕ) (c:Candidate) (best:Option Candidate)
    (tail:List Bool) (r:Register) (L:ℕ)
    (hc:c.valid w ds) (hg:c.guard w ds)
    (hb:∀ old∈best,old.guard w ds)
    (hL:(bestToken best).length≤L) :
    ∃ n≤headPrice w ds L c,∃ r',Ticks (TM2.step machine) n
      (ready side w ds (c.wire++tail) best r)
      (ready (advance ds side best c) w ds tail (some (choose ds best c)) r') := by
  let z:=bits w 0
  let den:=MultiplierProduct.wire w ds
  let stream:=c.jobs.flatMap RawScoreLoop.Job.wire++false::tail
  let wire:=CoeffLoad.bitField c.token.reverse++stream
  let op:=bestPos w ds best
  let on:=bestNeg w ds best
  let ot:=bestToken best
  have hh:=header_step side best.isSome z den wire op on ot r
  have ht:=token_stage side best.isSome z den stream [] [] op on c.token ot (some true)
  have h1:=copy_stage side best.isSome true z den stream [] [] op on c.token ot (some false) rfl
  have h2:=copy_stage side best.isSome false z den stream z [] op on c.token ot none rfl
  obtain ⟨n,hn,hs⟩:=score_stage side best.isSome w ds c.jobs tail op on c.token ot hc.1 hc.2.1 hc.2.2
  have hrun:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_one hh) ht) h1) h2) hs
  have hwire:c.wire++tail=true::wire:=by simp [Candidate.wire,wire,stream,List.append_assoc]
  change Ticks (TM2.step machine) _ (active (.next side best.isSome) r
    (paired side z den (true::wire) [] [] op on [] ot)) _ at hrun
  rw [←hwire] at hrun
  change Ticks (TM2.step machine) _ (ready side w ds (c.wire++tail) best r)
    (active (scoreNext side best.isSome (some false)) (some false)
      (paired side z den tail (bits w (c.pos ds)) (bits w (c.neg ds)) op on c.token ot)) at hrun
  cases best with
  | none=>
    have he: (paired side z den tail (bits w (c.pos ds)) (bits w (c.neg ds)) op on c.token ot)=
      paired (!side) z den tail [] [] (bits w (c.pos ds)) (bits w (c.neg ds)) [] c.token :=
      paired_flip _ _ _ _ _ _ _ _ _ _
    rw [he] at hrun
    refine ⟨_,?_,some false,hrun⟩
    unfold headPrice z
    simp only [bits_length] at *
    omega
  | some old=>
    have ho:=hb old (by simp)
    have hc₁:c.pos ds+old.neg ds<2^w:=by unfold Candidate.guard at hg ho;omega
    have hc₂:old.pos ds+c.neg ds<2^w:=by unfold Candidate.guard at hg ho;omega
    obtain ⟨m,hm,hcmp⟩:=compare_stage side w (c.pos ds) (c.neg ds) (old.pos ds) (old.neg ds)
      den tail c.token old.token hc₁ hc₂
    let K:=keep ds c old
    have hret:=retire_stage side K z den tail (bits w (c.pos ds)) (bits w (c.neg ds))
      (bits w (old.pos ds)) (bits w (old.neg ds)) c.token old.token
    have hall:=ticks_join (ticks_join hrun hcmp) hret
    refine ⟨1+(2*c.token.length+2)+(3*z.length+4)+(3*z.length+4)+n+m+((if K then c.token.length else old.token.length)+1),?_,none,?_⟩
    · unfold headPrice z
      simp only [bits_length] at *
      have hT:old.token.length≤L:=hL
      have hR:(if K then c.token.length else old.token.length)≤c.token.length+L:=by
        split <;> omega
      omega
    · change Ticks (TM2.step machine) _ (ready side w ds (c.wire++tail) (some old) r) (ready (nextSide side K) w ds tail (some (if K then old else c)) none)
      unfold ready
      rw [show bestPos w ds (some (if K then old else c))=(if K then bits w (old.pos ds) else bits w (c.pos ds)) by cases K <;> rfl,
        show bestNeg w ds (some (if K then old else c))=(if K then bits w (old.neg ds) else bits w (c.neg ds)) by cases K <;> rfl,
        show bestToken (some (if K then old else c))=(if K then old.token else c.token) by cases K <;> rfl]
      exact hall

end SharpSparseBases.Algorithm.Binary.RawArgmax
