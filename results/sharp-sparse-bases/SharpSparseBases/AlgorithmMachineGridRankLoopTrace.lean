module
public import SharpSparseBases.AlgorithmMachineGridRankLoop
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankLoop
open Turing ConditionalTM2 StackLinker GridCandidateMaster GridSharedScore
theorem candidate_run {d a:ℕ} (axis:Fin d) (ha:0<a) (first:Bool)
    (s t:GridCandidateMaster.Bank d a→List Bool) (hi:List Bool) (n:ℕ)
    (hc:Ticks (TM2.step (GridCandidateMaster.machine axis ha)) n
      (GridCandidateMaster.cfg (some (.fix first (.code .first))) none s) (GridCandidateMaster.cfg none none t)):
    Ticks (TM2.step (machine axis ha)) n
      (cfg (some (.candidate (.fix first (.code .first)))) none s hi)
      (cfg (some .advance) none t hi):=by
  have hb:Related (candidateLayout d a) .candidate (fun _=>.advance)
      (GridCandidateMaster.cfg (some (.fix first (.code .first))) none s)
      (cfg (some (.candidate (.fix first (.code .first)))) none s hi):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (s k).map id=s k;simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (candidateLayout d a) Phase.candidate (fun _=>.advance)
    (GridCandidateMaster.machine axis ha) (machine axis ha) (fun _=>rfl) hc hb
  have he:z=cfg (some .advance) none t hi:=by
    rcases z with ⟨p,r,stk⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some .advance at hp;change r=none at hv
    subst p;subst r
    congr 1
    funext k
    cases k with
    | inl k=>have e:=congrFun hpr k
             change (stk (.inl k)).map id=t k at e
             simpa [owners] using e
    | inr k=>have e:=hf (.inr k) (by intro j;simp [candidateLayout])
             cases k <;> exact e
  exact he ▸ hz
theorem prepare_run {d a:ℕ} (axis:Fin d) (ha:0<a) (s:GridCandidateMaster.Bank d a→List Bool) (n:ℕ)
    (h:s (GridCandidateMaster.size axis)=RowLookup.tokens n) (hn:0<n):
    Ticks (TM2.step (machine axis ha)) (2*n+4)
      (cfg (some (.prepare .take)) none s [])
      (cfg (some (.candidate (.fix true (.code .first)))) none s (RowLookup.tokens (n-1))):=by
  have hc:=CompactCopy.encoded_copy (RowLookup.tokens n) [] none
  simp only [List.append_nil,RowLookup.tokens,List.length_replicate] at hc
  have hb:Related (prepareLayout d a axis) Phase.prepare (fun _=>.first)
      (CompactCopy.cfg .take none (RowLookup.tokens n) [] []) (cfg (some (.prepare .take)) none s []):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    cases k with
    | source=>change (s (GridCandidateMaster.size axis)).map id=RowLookup.tokens n;simpa using h
    | out=>rfl
    | work=>rfl
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (prepareLayout d a axis) Phase.prepare (fun _=>.first)
    CompactCopy.machine (machine axis ha) (fun _=>rfl) hc hb
  have he:z=cfg (some .first) none s (RowLookup.tokens n):=by
    rcases z with ⟨p,r,stk⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some .first at hp;change r=none at hv
    subst p;subst r;congr 1;funext j
    cases j with
    | inl j=>
      by_cases e:j=GridCandidateMaster.size axis
      · subst j
        have hh:=congrFun hpr CompactCopy.Bank.source
        change (stk (.inl (GridCandidateMaster.size axis))).map id=RowLookup.tokens n at hh
        have ee:stk (.inl (GridCandidateMaster.size axis))=RowLookup.tokens n:=by simpa using hh
        exact ee.trans h.symm
      · exact hf (.inl j) (by intro k;cases k <;> simp [prepareLayout,prepareSlot,e])
    | inr j=>cases j with
      | remaining=>
        have hh:=congrFun hpr CompactCopy.Bank.out
        change (stk (.inr .remaining)).map id=RowLookup.tokens n at hh
        simpa [owners] using hh
      | work=>
        have hh:=congrFun hpr CompactCopy.Bank.work
        change (stk (.inr .work)).map id=[] at hh
        simpa [owners] using hh
  rw [he] at hz
  have hword:RowLookup.tokens n=false::RowLookup.tokens (n-1):=by
    have e:n=(n-1)+1:=by omega
    conv_lhs=>rw [e]
    rfl
  have hstep:TM2.step (machine axis ha) (cfg (some .first) none s (RowLookup.tokens n))=
    some (cfg (some (.candidate (.fix true (.code .first)))) none s (RowLookup.tokens (n-1))):=by
    rw [hword]
    simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    funext k;cases k with
    | inl k=>simp [owners]
    | inr k=>cases k <;> simp [owners]
  convert ticks_join hz (ticks_one hstep) using 1
theorem advance_run {d a:ℕ} (axis:Fin d) (ha:0<a) (s:GridCandidateMaster.Bank d a→List Bool) (hi:List Bool) (r:Reg):
    Ticks (TM2.step (machine axis ha)) 1 (cfg (some .advance) r s (false::hi))
      (cfg (some (.candidate (.fix false (.code .first)))) none
        (Function.update s currentRank (false::s currentRank)) hi):=by
  apply ticks_one
  simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  funext k
  cases k with
  | inl k=>by_cases e:k=currentRank
           · subst k;simp [owners]
           · simp [e,owners]
  | inr k=>cases k <;> simp [owners]
theorem advance_done {d a:ℕ} (axis:Fin d) (ha:0<a) (s:GridCandidateMaster.Bank d a→List Bool) (r:Reg):
    Ticks (TM2.step (machine axis ha)) 1 (cfg (some .advance) r s [])
      (cfg (some (.commit (.code .first))) none s []):=by
  apply ticks_one
  simp [TM2.step,TM2.stepAux,machine,cfg,owners]
end SharpSparseBases.Algorithm.Binary.GridRankLoop
