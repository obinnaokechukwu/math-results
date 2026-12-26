module
public import SharpSparseBases.AlgorithmMachineCoeffTermTape
public import SharpSparseBases.AlgorithmMachineMulAddFrame

/-! # Exact complete physical owner state of a coefficient term.
Only a retained factor, the restored previous table and the new
accumulator survive. Reuse must physically drain or move these owners. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffTerm
open Turing
open ConditionalTM2 (Ticks ticks_join)
open StackLinker

def afterRead (w c a v : ℕ) (pre tail : List Bool) : ∀ k,List (Alphabet k) :=
  owners (MulAdd.input w c v a).stk (pre++bits w v++tail) [] [] [] []

def afterTerm (w c a v : ℕ) (pre tail : List Bool) : ∀ k,List (Alphabet k) :=
  owners (MulAdd.afterAdd w c v a) (pre++bits w v++tail) [] [] [] []

private theorem read_projection (s : ∀ k,List (Alphabet k)) (b : RowLookup.Bank) :
    project readLayout s b=s (readSlot b) := by
  change (s (readSlot b)).map id=_
  simp

theorem read_stage_all (w c a v : ℕ) (pre tail : List Bool) :
    Ticks (TM2.step machine) (2*pre.length+3*w+5)
      (input w c a pre (bits w v) tail) ⟨some calcStart,none,afterRead w c a v pre tail⟩ := by
  let start:=input w c a pre (bits w v) tail
  have hread:=RowLookup.lookup_run pre (bits w v) tail
  have hr : Related readLayout Phase.read (fun _=>calcStart)
      (RowLookup.input pre (bits w v) tail) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [read_projection]
    cases k <;> rfl
  obtain ⟨t,ht,hview,hframe⟩:=halt_to_next readLayout Phase.read (fun _=>calcStart)
    RowLookup.machine machine (fun _=>rfl) hread hr
  have hcalcFrame (k : MulAdd.Bank) (hk : k≠.mul .factor) :
      t (.mulAdd k)=start.stk (.mulAdd k) := by
    apply hframe
    intro j
    cases j with
    | out=>exact fun he=>hk (Bank.mulAdd.inj he)
    | _=>intro he;cases he
  have he : t=afterRead w c a v pre tail := by
    funext k
    cases k with
    | mulAdd k=>
      by_cases hk : k=.mul .factor
      · subst k
        have h:=congrFun hview RowLookup.Bank.out
        rw [read_projection] at h
        exact h
      · rw [hcalcFrame k hk]
        change Function.update (MulAdd.input w c 0 a).stk (.mul .factor) [] k=_
        rw [Function.update_of_ne hk]
        cases k with
        | mul b=>cases b <;> first | rfl | contradiction
        | _=>rfl
    | row=>
      have h:=congrFun hview RowLookup.Bank.data
      rw [read_projection] at h
      exact h
    | skip=>
      have h:=congrFun hview RowLookup.Bank.skip
      rw [read_projection] at h
      exact h
    | width=>
      have h:=congrFun hview RowLookup.Bank.width
      rw [read_projection] at h
      exact h
    | work=>
      have h:=congrFun hview RowLookup.Bank.work
      rw [read_projection] at h
      exact h
    | reversed=>
      have h:=congrFun hview RowLookup.Bank.reversed
      rw [read_projection] at h
      exact h
  rw [he] at ht
  simpa [bits_length] using ht

private theorem calc_projection (s : ∀ k,List (Alphabet k)) (b : MulAdd.Bank) :
    project calcLayout s b=s (.mulAdd b) := by
  change (s (.mulAdd b)).map id=_
  simp

theorem coefficient_term_all (w c a v : ℕ) (hc : c<2^w) (hv : v<2^w) (h : c*v+a<2^w)
    (pre tail : List Bool) :
    ∃ n≤2*pre.length+20*w^2+29*w+17,∃ r,
      Ticks (TM2.step machine) n (input w c a pre (bits w v) tail)
        ⟨none,r,afterTerm w c a v pre tail⟩ := by
  have hrd:=read_stage_all w c a v pre tail
  obtain ⟨m,hm,r,hs⟩:=MulAdd.multiply_accumulate_all w c v a hc hv h
  have hrel : Related calcLayout Phase.compute (fun _=>.done)
      (MulAdd.input w c v a) ⟨some calcStart,none,afterRead w c a v pre tail⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    rw [calc_projection]
    rfl
  obtain ⟨u,hu,hout,hfr⟩:=halt_to_next calcLayout Phase.compute (fun _=>.done)
    MulAdd.machine machine (fun _=>rfl) hs hrel
  have he : u=afterTerm w c a v pre tail := by
    funext k
    cases k with
    | mulAdd k=>
      have hh:=congrFun hout k
      rw [calc_projection] at hh
      exact hh
    | row=>exact hfr _ (by intro b;change Bank.row≠Bank.mulAdd b;intro h;cases h)
    | skip=>exact hfr _ (by intro b;change Bank.skip≠Bank.mulAdd b;intro h;cases h)
    | width=>exact hfr _ (by intro b;change Bank.width≠Bank.mulAdd b;intro h;cases h)
    | work=>exact hfr _ (by intro b;change Bank.work≠Bank.mulAdd b;intro h;cases h)
    | reversed=>exact hfr _ (by intro b;change Bank.reversed≠Bank.mulAdd b;intro h;cases h)
  rw [he] at hu
  have hh : TM2.step machine ⟨some .done,r,afterTerm w c a v pre tail⟩=
      some ⟨none,r,afterTerm w c a v pre tail⟩ := rfl
  exact ⟨_,by omega,r,ticks_join (ticks_join hrd hu) (ConditionalTM2.ticks_one hh)⟩

end SharpSparseBases.Algorithm.Binary.CoeffTerm
