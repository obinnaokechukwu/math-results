module
public import SharpSparseBases.AlgorithmMachineGridSlotsLoop
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSlotsLoop
open Turing ConditionalTM2 StackLinker GridSharedScore GridCandidateMaster
theorem slot_run {d a:ℕ} (axis:Fin d) (ha:0<a)
    (s t:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ) (hi:List Bool) (result:Fin d→List Bool) (n:ℕ)
    (hc:Ticks (TM2.step (GridRankLoop.machine axis ha)) n
      (GridRankLoop.cfg (some (.prepare .take)) none s []) (GridRankLoop.cfg none none t [])):
    Ticks (TM2.step (machine ha)) n (cfg (some (.slot axis (.prepare .take))) none s count hi result)
      (cfg (some (.advance axis)) none t count hi result):=by
  have hp (u:GridCandidateMaster.Bank d a→List Bool):
      project (slotLayout d a) (owners u count hi result)=GridRankLoop.owners u []:=by
    funext k;change (GridRankLoop.owners u [] k).map id=_;simp
  have hb:Related (slotLayout d a) (.slot axis) (fun _=>.advance axis)
      (GridRankLoop.cfg (some (.prepare .take)) none s []) (cfg (some (.slot axis (.prepare .take))) none s count hi result):=⟨rfl,rfl,hp s⟩
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (slotLayout d a) (.slot axis) (fun _=>.advance axis)
    (GridRankLoop.machine axis ha) (machine ha) (fun _=>rfl) hc hb
  have he:z=cfg (some (.advance axis)) none t count hi result:=by
    rcases z with ⟨p,r,stk⟩
    obtain ⟨hl,hv,hpr⟩:=hr
    change p=some (.advance axis) at hl;change r=none at hv
    subst p;subst r;congr 1
    have eh:project (slotLayout d a) stk=GridRankLoop.owners t []:=hpr
    rw [relocated_after (slotLayout d a) (owners s count hi result) stk (GridRankLoop.owners t []) (fun _=>rfl) eh hf]
    apply match_stage _ _ _ _ (fun _=>rfl) (hp t)
    intro k hk
    cases k with
    | inl k=>exact False.elim (hk k rfl)
    | inr k=>cases k <;> rfl
  exact he ▸ hz
theorem prepare_run {d a:ℕ} (axis:Fin d) (ha:0<a) (s:GridCandidateMaster.Bank d a→List Bool)
    (count:Fin d→ℕ) (result:Fin d→List Bool) (hn:0<count axis):
    Ticks (TM2.step (machine ha)) (2*count axis+4)
      (cfg (some (.prepare axis .take)) none s count [] result)
      (cfg (some (.slot axis (.prepare .take))) none s count (RowLookup.tokens (count axis-1)) result):=by
  let n:=count axis
  have hc:=CompactCopy.encoded_copy (RowLookup.tokens n) [] none
  simp only [List.append_nil,RowLookup.tokens,List.length_replicate] at hc
  have hp (hi:List Bool):
      project (prepareLayout d a axis) (owners s count hi result)=CompactCopy.owners (RowLookup.tokens n) [] hi:=by
    funext k
    change (owners s count hi result (prepareSlot axis k)).map id=_
    rw [List.map_id];cases k <;> rfl
  have hb:Related (prepareLayout d a axis) (.prepare axis) (fun _=>.first axis)
      (CompactCopy.cfg .take none (RowLookup.tokens n) [] []) (cfg (some (.prepare axis .take)) none s count [] result):=⟨rfl,rfl,hp []⟩
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (prepareLayout d a axis) (.prepare axis) (fun _=>.first axis)
    CompactCopy.machine (machine ha) (fun _=>rfl) hc hb
  have he:z=cfg (some (.first axis)) none s count (RowLookup.tokens n) result:=by
    rcases z with ⟨p,r,stk⟩
    obtain ⟨hl,hv,hpr⟩:=hr
    change p=some (.first axis) at hl;change r=none at hv
    subst p;subst r;congr 1
    have eh:project (prepareLayout d a axis) stk=CompactCopy.owners (RowLookup.tokens n) [] (RowLookup.tokens n):=hpr
    rw [relocated_after (prepareLayout d a axis) (owners s count [] result) stk _ (fun _=>rfl) eh hf]
    apply match_stage _ _ _ _ (fun _=>rfl) (hp (RowLookup.tokens n))
    intro k hk
    cases k with
    | inl k=>rfl
    | inr k=>cases k with
      | remaining=>exact False.elim (hk .out rfl)
      | _=>rfl
  rw [he] at hz
  have hword:RowLookup.tokens n=false::RowLookup.tokens (n-1):=by
    have e:n=(n-1)+1:=by change 0<n at hn;omega
    conv_lhs=>rw [e]
    rfl
  have hstep:TM2.step (machine ha) (cfg (some (.first axis)) none s count (RowLookup.tokens n) result)=
    some (cfg (some (.slot axis (.prepare .take))) none s count (RowLookup.tokens (n-1)) result):=by
    rw [hword]
    simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    funext k
    cases k with
    | inl k=>simp [owners]
    | inr k=>cases k <;> simp [owners]
  convert ticks_join hz (ticks_one hstep) using 1
theorem advance_run {d a:ℕ} (axis:Fin d) (ha:0<a) (s:GridCandidateMaster.Bank d a→List Bool)
    (count:Fin d→ℕ) (hi:List Bool) (result:Fin d→List Bool):
    Ticks (TM2.step (machine ha)) 1 (cfg (some (.advance axis)) none s count (false::hi) result)
      (cfg (some (.slot axis (.prepare .take))) none
        (Function.update s (.inr (.write (.inl .index))) (false::s (.inr (.write (.inl .index))))) count hi result):=by
  apply ticks_one
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,indexBank]
  funext k
  cases k with
  | inr k=>cases k <;> simp [owners]
  | inl k=>cases k with
    | inr k=>cases k <;> simp [owners,GridRankLoop.owners]
    | inl k=>by_cases e:k=(Sum.inr (GridCandidateMaster.Extra.write (.inl .index)))
             · subst k;simp [owners,GridRankLoop.owners]
             · simp [owners,GridRankLoop.owners,e]
theorem advance_done {d a:ℕ} (axis:Fin d) (ha:0<a) (s:GridCandidateMaster.Bank d a→List Bool)
    (count:Fin d→ℕ) (result:Fin d→List Bool):
    Ticks (TM2.step (machine ha)) 1 (cfg (some (.advance axis)) none s count [] result)
      (cfg (some (.clear axis)) none s count [] result):=by
  apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners]
theorem clear_run {d a:ℕ} (axis:Fin d) (ha:0<a) (s:GridCandidateMaster.Bank d a→List Bool)
    (count:Fin d→ℕ) (result:Fin d→List Bool) (xs:List Bool) (r:Reg):
    let idx:GridCandidateMaster.Bank d a:=.inr (.write (.inl .index))
    Ticks (TM2.step (machine ha)) (xs.length+1)
      (cfg (some (.clear axis)) r (Function.update s idx xs) count [] result)
      (cfg (some (afterAxis axis)) none (Function.update s idx []) count [] result):=by
  dsimp only
  induction xs generalizing r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,indexBank,GridRankLoop.owners]
  | cons x xs ih=>
    have h:TM2.step (machine ha)
        (cfg (some (.clear axis)) r (Function.update s (.inr (.write (.inl .index))) (x::xs)) count [] result)=
        some (cfg (some (.clear axis)) (some x) (Function.update s (.inr (.write (.inl .index))) xs) count [] result):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,indexBank,GridRankLoop.owners]
      funext k
      cases k with
      | inr k=>cases k <;> simp [owners]
      | inl k=>cases k with
        | inr k=>cases k <;> simp [owners,GridRankLoop.owners]
        | inl k=>by_cases e:k=(Sum.inr (GridCandidateMaster.Extra.write (.inl .index)))
                 · subst k;simp [owners,GridRankLoop.owners]
                 · simp [owners,GridRankLoop.owners,e]
    exact Ticks.cons h (ih (some x))
end SharpSparseBases.Algorithm.Binary.GridSlotsLoop
