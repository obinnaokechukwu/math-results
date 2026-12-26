module
public import SharpSparseBases.AlgorithmMachineGridCandidateMaster
public import SharpSparseBases.AlgorithmMachineStackPrefixLink
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open Turing ConditionalTM2 StackLinker GridSharedScore
def cfg {d a:ℕ} (q:Option (Phase d a)) (r:Reg) (s:Bank d a→List Bool):TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) Reg:=⟨q,r,s⟩
theorem relocated_stage {d a:ℕ} {K Q:Type} [DecidableEq K]
    (i:Fin d) (ha:0<a) (e:Layout (fun _:K=>Bool) (Alphabet (d:=d) (a:=a)))
    (he:∀j,e.symbols j=Equiv.refl Bool) (tag:Q→Phase d a) (finish:Reg→Phase d a)
    (child:Q→TM2.Stmt (fun _:K=>Bool) Q Reg)
    (code:∀q,machine i ha (tag q)=relocate e tag finish (child q))
    (q:Q) (r r':Reg) (s:Bank d a→List Bool) (u v:K→List Bool) (t:ℕ)
    (hp:project e s=u)
    (h:Ticks (TM2.step child) t ⟨some q,r,u⟩ ⟨none,r',v⟩):
    Ticks (TM2.step (machine i ha)) t (cfg (some (tag q)) r s)
      (cfg (some (finish r')) r' (stageAfter e s v)):=by
  have hb:Related e tag finish (⟨some q,r,u⟩:TM2.Cfg (fun _:K=>Bool) Q Reg) (cfg (some (tag q)) r s):=⟨rfl,rfl,hp⟩
  obtain ⟨z,hz,hr,hf⟩:=relocate_run e tag finish child (machine i ha) code h hb
  have heq:z=cfg (some (finish r')) r' (stageAfter e s v):=by
    rcases z with ⟨p,reg,stk⟩
    obtain ⟨hl,hv,hpr⟩:=hr
    change p=some (finish r') at hl;change reg=r' at hv
    subst p;subst reg
    have h:=relocated_after e s stk v he hpr hf
    subst stk;rfl
  exact heq ▸ hz
theorem fix_run {d a:ℕ} (i:Fin d) (ha:0<a) (first:Bool) (r:Reg)
    (s:Bank d a→List Bool) (u v:GridSelectedSupportWrite.Bank→List Bool) (t:ℕ)
    (hp:project (writeLayout d a i false) s=u)
    (hc:Ticks (TM2.step GridSelectedSupportWrite.machine) t ⟨some (.code .first),r,u⟩ ⟨none,none,v⟩):
    Ticks (TM2.step (machine i ha)) t (cfg (some (.fix first (.code .first))) r s)
      (cfg (some (.score first (scoreStart d a))) none (stageAfter (writeLayout d a i false) s v)):=
  relocated_stage i ha _ (fun _=>rfl) (.fix first) (fun _=>.score first (scoreStart d a))
    GridSelectedSupportWrite.machine (fun _=>rfl) _ _ _ _ _ _ _ hp hc
theorem score_run {d a:ℕ} (i:Fin d) (ha:0<a) (first p:Bool)
    (s:Bank d a→List Bool) (u v:GridSourceMaster.Bank d a→List Bool) (t:ℕ)
    (hp:project (scoreLayout d a) s=u)
    (hc:Ticks (TM2.step (GridSourceMaster.machine d a ha)) t
      ⟨some (scoreStart d a),none,u⟩ ⟨some (.done p),none,v⟩):
    Ticks (TM2.step (machine i ha)) (t+1) (cfg (some (.score first (scoreStart d a))) none s)
      (cfg (some (if first then .copy p true (.copy .pos .take) else .choose p (.compare (.compare (.copy .a (.read false)))))) none
        (stageAfter (scoreLayout d a) s v)):=by
  let e:=scoreLayout d a
  let tag:=Phase.score (d:=d) (a:=a) first
  let finish:=fun _:Reg=>Phase.done (d:=d) (a:=a)
  have hb:Related e tag finish (⟨some (scoreStart d a),none,u⟩:TM2.Cfg (fun _:GridSourceMaster.Bank d a=>Bool) (GridSourceMaster.Phase d a) Reg)
      (cfg (some (.score first (scoreStart d a))) none s):=⟨rfl,rfl,hp⟩
  obtain ⟨z,hz,hr,hf⟩:=relocate_active_prefix e tag finish (GridSourceMaster.machine d a ha) (machine i ha)
    (fun q=>∃ b,q=GridSharedMaster.Phase.done b)
    (by rintro q ⟨b,rfl⟩;rfl)
    (by intro q h;cases q with
        | done b=>exact False.elim (h ⟨b,rfl⟩)
        | run j b q=>rfl)
    hc rfl hb
  have he:z=cfg (some (.score first (.done p))) none (stageAfter e s v):=by
    rcases z with ⟨q,r,stk⟩
    obtain ⟨hl,hv,hpr⟩:=hr
    change q=some (.score first (.done p)) at hl;change r=none at hv
    subst q;subst r
    have h:=relocated_after e s stk v (fun _=>rfl) hpr hf
    subst stk;rfl
  rw [he] at hz
  have hstep:TM2.step (machine i ha) (cfg (some (.score first (.done p))) none (stageAfter e s v))=
    some (cfg (some (if first then .copy p true (.copy .pos .take) else .choose p (.compare (.compare (.copy .a (.read false)))))) none (stageAfter e s v)):=rfl
  exact ticks_join hz (ticks_one hstep)
theorem choose_run {d a:ℕ} (i:Fin d) (ha:0<a) (p keep:Bool)
    (s:Bank d a→List Bool) (u v:GridSelectRank.Bank→List Bool) (t:ℕ)
    (hp:project (chooseLayout d a p) s=u)
    (hc:Ticks (TM2.step GridSelectRank.machine) t
      ⟨some (.compare (.compare (.copy .a (.read false)))),none,u⟩ ⟨none,some keep,v⟩):
    Ticks (TM2.step (machine i ha)) (t+1)
      (cfg (some (.choose p (.compare (.compare (.copy .a (.read false)))))) none s)
      (cfg (some (if keep then .restore .skip else .copy p false (.copy .pos .take))) (some keep)
        (stageAfter (chooseLayout d a p) s v)):=by
  have h:=relocated_stage i ha _ (fun _=>rfl) (.choose p) (fun r=>.afterChoose p (r.getD false))
    GridSelectRank.machine (fun _=>rfl) _ _ _ _ _ _ _ hp hc
  have he:TM2.step (machine i ha)
      (cfg (some (.afterChoose p keep)) (some keep) (stageAfter (chooseLayout d a p) s v))=
      some (cfg (some (if keep then .restore .skip else .copy p false (.copy .pos .take))) (some keep) (stageAfter (chooseLayout d a p) s v)):=rfl
  exact ticks_join h (ticks_one he)
theorem copy_run {d a:ℕ} (i:Fin d) (ha:0<a) (p first:Bool) (r:Reg)
    (s:Bank d a→List Bool) (u v:GridBestCopy.Bank→List Bool) (t:ℕ)
    (hp:project (copyLayout d a p) s=u)
    (hc:Ticks (TM2.step (GridBestCopy.machine first)) t ⟨some (.copy .pos .take),r,u⟩ ⟨none,none,v⟩):
    Ticks (TM2.step (machine i ha)) t (cfg (some (.copy p first (.copy .pos .take))) r s)
      (cfg (some (.restore .skip)) none (stageAfter (copyLayout d a p) s v)):=
  relocated_stage i ha _ (fun _=>rfl) (.copy p first) (fun _=>.restore .skip)
    (GridBestCopy.machine first) (fun _=>rfl) _ _ _ _ _ _ _ hp hc
theorem restore_run {d a:ℕ} (i:Fin d) (ha:0<a) (r:Reg)
    (s:Bank d a→List Bool) (u v:GridSupportReplace.Bank→List Bool) (t:ℕ)
    (hp:project (restoreLayout d a i) s=u)
    (hc:Ticks (TM2.step GridSupportReplace.machine) t ⟨some .skip,r,u⟩ ⟨none,none,v⟩):
    Ticks (TM2.step (machine i ha)) t (cfg (some (.restore .skip)) r s)
      (cfg (some (.reset resetStart)) none (stageAfter (restoreLayout d a i) s v)):=
  relocated_stage i ha _ (fun _=>rfl) .restore (fun _=>.reset resetStart)
    GridSupportReplace.machine (fun _=>rfl) _ _ _ _ _ _ _ hp hc
theorem reset_run {d a:ℕ} (i:Fin d) (ha:0<a) (r:Reg)
    (s:Bank d a→List Bool) (u v:GridLedgerReset.Bank→List Bool) (t:ℕ)
    (hp:project (resetLayout d a) s=u)
    (hc:Ticks (TM2.step GridLedgerReset.machine) t ⟨some resetStart,r,u⟩ ⟨none,none,v⟩):
    Ticks (TM2.step (machine i ha)) (t+1) (cfg (some (.reset resetStart)) r s)
      (cfg none none (stageAfter (resetLayout d a) s v)):=by
  have h:=relocated_stage i ha _ (fun _=>rfl) .reset (fun _=>.done)
    GridLedgerReset.machine (fun _=>rfl) _ _ _ _ _ _ _ hp hc
  exact ticks_join h (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
