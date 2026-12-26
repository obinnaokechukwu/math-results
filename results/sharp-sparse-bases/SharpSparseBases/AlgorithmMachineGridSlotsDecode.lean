module
public import SharpSparseBases.AlgorithmMachineGridSlotsLoopTrace
public import SharpSparseBases.AlgorithmMachineGridFinalRanksSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSlotsLoop
open Turing ConditionalTM2 StackLinker GridCandidateMaster GridSharedScore
def decodedFrame {d a:ℕ} (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ)
    (ranks:Fin d→List Bool) (k:ℕ):Bank d a→List Bool
  | .inl (.inl (.inl (.inl (.support j))))=>if j.val<k then [] else s (GridCandidateMaster.support j)
  | .inr (.result j)=>if j.val<k then ranks j else []
  | j=>owners s count [] (fun _=>[]) j
def rawCfg {d a:ℕ} (p:Option (Phase d a)) (r:Reg) (s:Bank d a→List Bool):TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) Reg:=⟨p,r,s⟩
theorem decodedFrame_zero {d a:ℕ} (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ) (ranks:Fin d→List Bool):
    decodedFrame s count ranks 0=owners s count [] (fun _=>[]):=by
  funext k
  cases k with
  | inr k=>cases k <;> simp [decodedFrame,owners]
  | inl k=>cases k with
    | inr k=>rfl
    | inl k=>cases k with
      | inr k=>rfl
      | inl k=>cases k with
        | inr k=>rfl
        | inl k=>cases k <;> simp [decodedFrame,owners,GridRankLoop.owners,GridCandidateMaster.support]
theorem decoded_source {d a:ℕ} (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ)
    (ranks:Fin d→List Bool) (k:ℕ) (i:Fin d):
    decodedFrame s count ranks k (sourceBank i)=if i.val<k then [] else s (GridCandidateMaster.support i):=rfl
theorem decoded_result {d a:ℕ} (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ)
    (ranks:Fin d→List Bool) (k:ℕ) (i:Fin d):
    decodedFrame s count ranks k (.inr (.result i))=if i.val<k then ranks i else []:=rfl
theorem decode_project {d a:ℕ} (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ)
    (ranks:Fin d→List Bool) (i:Fin d):
    project (decodeLayout d a i) (decodedFrame s count ranks i.val)=
      GridFinalRanks.owners (s (GridCandidateMaster.support i)) [] []:=by
  funext k;change (decodedFrame s count ranks i.val (decodeSlot i k)).map id=_
  rw [List.map_id];cases k <;> simp [decodeSlot,decodedFrame,sourceBank,GridCandidateMaster.support,GridFinalRanks.owners,owners]
theorem decode_after {d a:ℕ} (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ)
    (ranks:Fin d→List Bool) (i:Fin d):
    stageAfter (decodeLayout d a i) (decodedFrame s count ranks i.val) (GridFinalRanks.owners [] [] (ranks i))=
      decodedFrame s count ranks (i.val+1):=by
  apply match_stage _ _ _ _ (fun _=>rfl)
  · funext k;change (decodedFrame s count ranks (i.val+1) (decodeSlot i k)).map id=_
    rw [List.map_id];cases k <;> simp [decodeSlot,decodedFrame,sourceBank,GridCandidateMaster.support,GridFinalRanks.owners,owners]
  · intro k hk
    have he (j:Fin d) (h:j≠i):j.val < i.val+1↔j.val < i.val:=by
      have e:j.val≠i.val:=fun e=>h (Fin.ext e)
      omega
    cases k with
    | inr k=>cases k with
      | result j=>
        have h:j≠i:=fun e=>hk .out (by subst j;rfl)
        change (if j.val < i.val+1 then ranks j else [])=(if j.val < i.val then ranks j else [])
        simp only [he j h]
      | _=>rfl
    | inl k=>cases k with
      | inr k=>rfl
      | inl k=>cases k with
        | inr k=>rfl
        | inl k=>cases k with
          | inr k=>rfl
          | inl k=>cases k with
            | support j=>
              have h:j≠i:=fun e=>hk .source (by subst j;rfl)
              change (if j.val < i.val+1 then [] else s (GridCandidateMaster.support j))=
                (if j.val < i.val then [] else s (GridCandidateMaster.support j))
              simp only [he j h]
            | _=>rfl
theorem decode_run {d a:ℕ} (ha:0<a) (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ)
    (ranks:Fin d→List Bool) (i:Fin d) (t:ℕ)
    (hc:Ticks (TM2.step GridFinalRanks.machine) t
      (GridFinalRanks.cfg (some .header) none (s (GridCandidateMaster.support i)) [] [])
      (GridFinalRanks.cfg none none [] [] (ranks i))):
    Ticks (TM2.step (machine ha)) t
      (rawCfg (some (.decode i .header)) none (decodedFrame s count ranks i.val))
      (rawCfg (some (afterDecode i)) none (decodedFrame s count ranks (i.val+1))):=by
  have hb:Related (decodeLayout d a i) (.decode i) (fun _=>afterDecode i)
      (GridFinalRanks.cfg (some .header) none (s (GridCandidateMaster.support i)) [] [])
      (rawCfg (some (.decode i .header)) none (decodedFrame s count ranks i.val)):=
    ⟨rfl,rfl,decode_project s count ranks i⟩
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (decodeLayout d a i) (.decode i) (fun _=>afterDecode i)
    GridFinalRanks.machine (machine ha) (fun _=>rfl) hc hb
  have he:z=rawCfg (some (afterDecode i)) none (decodedFrame s count ranks (i.val+1)):=by
    rcases z with ⟨p,r,stk⟩
    obtain ⟨hl,hv,hpr⟩:=hr
    change p=some (afterDecode i) at hl;change r=none at hv
    subst p;subst r;congr 1
    rw [relocated_after (decodeLayout d a i) (decodedFrame s count ranks i.val) stk (GridFinalRanks.owners [] [] (ranks i)) (fun _=>rfl) hpr hf,decode_after]
  exact he ▸ hz
theorem decode_all {d a:ℕ} (ha:0<a) (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ)
    (ranks:Fin d→List Bool) (C:ℕ)
    (hc:∀i,∃ t≤C,Ticks (TM2.step GridFinalRanks.machine) t
      (GridFinalRanks.cfg (some .header) none (s (GridCandidateMaster.support i)) [] [])
      (GridFinalRanks.cfg none none [] [] (ranks i))):
    ∃ t≤d*C+2,
      Ticks (TM2.step (machine ha)) t (cfg (some .slotsDone) none s count [] (fun _=>[]))
        (rawCfg none none (decodedFrame s count ranks d)):=by
  have henter:TM2.step (machine ha) (cfg (some .slotsDone) none s count [] (fun _=>[]))=
      some (rawCfg (some (beginDecode d a)) none (decodedFrame s count ranks 0)):=by rw [decodedFrame_zero];rfl
  have hhalt:TM2.step (machine ha) (rawCfg (some .done) none (decodedFrame s count ranks d))=
      some (rawCfg none none (decodedFrame s count ranks d)):=rfl
  by_cases hd:0<d
  · have hpref (i:ℕ) (hi:i < d):∃ t ≤ i*C,
        Ticks (TM2.step (machine ha)) t
          (rawCfg (some (beginDecode d a)) none (decodedFrame s count ranks 0))
          (rawCfg (some (.decode ⟨i,hi⟩ .header)) none (decodedFrame s count ranks i)):=by
      induction i with
      | zero=>unfold beginDecode;rw [dite_eq_left hd];exact ⟨0,by simp,.nil _⟩
      | succ i ih=>
        let j:Fin d:=⟨i,by omega⟩
        obtain ⟨t,ht,h₀⟩:=ih j.isLt
        obtain ⟨u,hu,hc'⟩:=hc j
        have h₁:=decode_run ha s count ranks j u hc'
        have he:afterDecode (a:=a) j=.decode ⟨i+1,hi⟩ .header:=by unfold afterDecode;rw [dite_eq_left hi]
        rw [he] at h₁
        exact ⟨t+u,by rw [Nat.succ_mul];omega,ticks_join h₀ h₁⟩
    let j:Fin d:=⟨d-1,by omega⟩
    obtain ⟨t,ht,h₀⟩:=hpref j.val j.isLt
    obtain ⟨u,hu,hc'⟩:=hc j
    have h₁:=decode_run ha s count ranks j u hc'
    have e:j.val+1=d:=by dsimp [j];omega
    have he:afterDecode (a:=a) j=.done:=by unfold afterDecode;rw [dite_eq_right (by omega)]
    rw [he,e] at h₁
    have hm:j.val*C+C=d*C:=by simpa [Nat.add_mul] using congrArg (fun x=>x*C) e
    exact ⟨1+t+u+1,by omega,ticks_join (ticks_join (ticks_join (ticks_one henter) h₀) h₁) (ticks_one hhalt)⟩
  · have e:d=0:=by omega
    subst d
    exact ⟨2,by simp,ticks_join (ticks_one henter) (ticks_one hhalt)⟩
end SharpSparseBases.Algorithm.Binary.GridSlotsLoop
