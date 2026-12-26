module
public import SharpSparseBases.AlgorithmMachineGridRankLoopTrace
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankLoop
open Turing ConditionalTM2 StackLinker GridCandidateMaster GridSharedScore GridJobs GridOnline GridDynamicOwners GridSupportLookup
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem commit_run {d a:ℕ} (axis:Fin d) (ha:0<a) (s t:GridCandidateMaster.Bank d a→List Bool)
    (u v:GridSelectedSupportWrite.Bank→List Bool) (n:ℕ)
    (hi:StackLinker.project (GridCandidateMaster.writeLayout d a axis true) s=u)
    (ho:StackLinker.project (GridCandidateMaster.writeLayout d a axis true) t=v)
    (hf:∀k,(∀j,k≠GridCandidateMaster.writeSlot axis true j)→t k=s k)
    (hc:Ticks (TM2.step GridSelectedSupportWrite.machine) n ⟨some (.code .first),none,u⟩ ⟨none,none,v⟩):
    Ticks (TM2.step (machine axis ha)) n (cfg (some (.commit (.code .first))) none s [])
      (cfg (some (.clean (FiniteDrain.start D))) none t []):=by
  have hp (s:GridCandidateMaster.Bank d a→List Bool):
      project (commitLayout d a axis) (owners s [])=project (GridCandidateMaster.writeLayout d a axis true) s:=rfl
  have hb:Related (commitLayout d a axis) Phase.commit (fun _=>.clean (FiniteDrain.start D))
      (⟨some (.code .first),none,u⟩:GridSelectedSupportWrite.Cfg) (cfg (some (.commit (.code .first))) none s []):=⟨rfl,rfl,(hp s).trans hi⟩
  obtain ⟨z,hz,hr,hframe⟩:=relocate_run (commitLayout d a axis) Phase.commit (fun _=>.clean (FiniteDrain.start D))
    GridSelectedSupportWrite.machine (machine axis ha) (fun _=>rfl) hc hb
  have he:z=cfg (some (.clean (FiniteDrain.start D))) none t []:=by
    rcases z with ⟨p,r,stk⟩
    obtain ⟨hl,hv,hpr⟩:=hr
    change p=some (.clean (FiniteDrain.start D)) at hl;change r=none at hv
    subst p;subst r;congr 1
    have eh:project (commitLayout d a axis) stk=v:=hpr
    have eq1:=relocated_after (commitLayout d a axis) (owners s []) stk v (fun _=>rfl) eh hframe
    rw [eq1]
    apply match_stage _ _ _ _ (fun _=>rfl) ((hp t).trans ho)
    intro k hk
    cases k with
    | inr k=>cases k <;> rfl
    | inl k=>exact hf k (fun j e=>hk j (congrArg Sum.inl e))
  exact he ▸ hz
theorem source_commit (L:Limits b sizes R N a) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)) (hfull:S ⟨i,j⟩=Finset.univ)
    (data:List Bool) (cur:ℕ) (P N':List Bool):
    let rad:=LocalGridLookup.rad d R N sizes
    let best:=(alphabet i z.val).val
    let sup:=supportCodes S alphabet base
    let sup':=supportCodes (fixSupport S ⟨i,j⟩ z) alphabet (fixedBase S ⟨i,j⟩ z base)
    let l:=ledgerWords L.w zero false
    ∃ n≤2*L.U+9+replaceP L.U,
      Ticks (TM2.step (machine i L.ha)) n
        (cfg (some (.commit (.code .first))) none (words b R N a L.w L.B L.RT rad data sup l j.val cur best P N') [])
        (cfg (some (.clean (FiniteDrain.start D))) none (words b R N a L.w L.B L.RT rad data sup' l j.val cur best P N') []):=by
  dsimp only
  let rad:=LocalGridLookup.rad d R N sizes
  let best:=(alphabet i z.val).val
  let sup:=supportCodes S alphabet base
  let base':=fixedBase S ⟨i,j⟩ z base
  let sup':=supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base'
  let l:=ledgerWords L.w zero false
  obtain ⟨n,hn,hc⟩:=GridSelectedSupportWrite.encoded_source_fix S base h alphabet i j z base' none (L.hspos i)
  have hi:=write_project b R N a L.w L.B L.RT rad data sup l j.val cur best P N' i true
  have ho:=write_project b R N a L.w L.B L.RT rad data sup' l j.val cur best P N' i true
  have he:rad i.castSucc.succ=sizes i:=axis_rad i
  rw [he] at hi ho
  have hf (k:GridCandidateMaster.Bank d a) (hk:∀j,k≠GridCandidateMaster.writeSlot i true j):
      words b R N a L.w L.B L.RT rad data sup' l j.val cur best P N' k=
      words b R N a L.w L.B L.RT rad data sup l j.val cur best P N' k:=by
    unfold sup'
    rw [support_fix_all S alphabet base h i j z base',update_support_words]
    apply Function.update_of_ne
    exact hk (.inl .source)
  have ht:=commit_run i L.ha _ _ _ _ n hi ho hf hc
  rw [raw_code_zero S alphabet base i j hfull] at hn
  have hprice:=source_replace_bound L S alphabet base i j 0 (if sizes i=1 then 0 else best+1) (Nat.zero_le _) (source_code_bound L i (alphabet i z.val))
  have hb:best≤L.U:=(alphabet i z.val).isLt.le.trans (L.hsize i)
  change n≤2*best+9+GridSupportReplace.price ((supportCodes S alphabet base i).take j.val) 0 (if sizes i=1 then 0 else best+1) at hn
  exact ⟨n,by omega,ht⟩
def cleanWords (cur best:ℕ) (P N':List Bool):Clean→List Bool
  | .current=>RowLookup.tokens cur
  | .best=>RowLookup.tokens best
  | .pos=>P
  | .neg=>N'
theorem clean_project {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (l:Ledger) (idx cur best:ℕ) (P N':List Bool):
    project (cleanLayout d a) (owners (words b R N a w B RT rad data sup l idx cur best P N') [])=
      cleanWords cur best P N':=by
  funext k
  change (owners (words b R N a w B RT rad data sup l idx cur best P N') [] (cleanSlot k)).map id=_
  rw [List.map_id];cases k <;> rfl
theorem clean_run_source {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (l:Ledger) (idx cur best:ℕ) (P N':List Bool)
    (axis:Fin d) (ha:0<a) (V:ℕ) (hcur:cur≤V) (hbest:best≤V) (hP:P.length≤V) (hN:N'.length≤V):
    ∃ n≤Fintype.card Clean*(V+1)+2,
      Ticks (TM2.step (machine axis ha)) n
        (cfg (some (.clean (FiniteDrain.start D))) none (words b R N a w B RT rad data sup l idx cur best P N') [])
        (cfg none none (words b R N a w B RT rad data sup l idx 0 0 [] []) []):=by
  let s:=words b R N a w B RT rad data sup l idx cur best P N'
  let t:=words b R N a w B RT rad data sup l idx 0 0 [] []
  have hb (k:Clean):(cleanWords cur best P N' k).length≤V:=by cases k <;> simpa [cleanWords,RowLookup.tokens]
  obtain ⟨n,hn,z,hc,hl,hv,hs⟩:=FiniteDrain.actual_clear keep (cleanWords cur best P N') none V hb
  have hz:z=FiniteDrain.cfg none none (fun _=>[]):=by
    rcases z with ⟨p,r,stk⟩;change p=none at hl;change r=none at hv
    subst p;subst r;congr 1;funext k
    simpa [keep] using hs k
  rw [hz] at hc
  have hr:Related (cleanLayout d a) .clean (fun _=>Phase.done)
      (FiniteDrain.cfg (some (FiniteDrain.start D)) none (cleanWords cur best P N'))
      (cfg (some (.clean (FiniteDrain.start D))) none s []):=⟨rfl,rfl,clean_project b R N a w B RT rad data sup l idx cur best P N'⟩
  obtain ⟨q,hq,hrel,hframe⟩:=relocate_run (cleanLayout d a) Phase.clean (fun _=>Phase.done)
    (FiniteDrain.machine (FiniteDrain.scratchSlots keep)) (machine axis ha) (fun _=>rfl) hc hr
  have hq':q=cfg (some .done) none t []:=by
    rcases q with ⟨p,r,stk⟩
    obtain ⟨hp,hv,hpr⟩:=hrel
    change p=some .done at hp;change r=none at hv
    subst p;subst r;congr 1
    have eh:project (cleanLayout d a) stk=(fun _=>[]):=hpr
    have eqq:=relocated_after (cleanLayout d a) (owners s []) stk (fun _=>[]) (fun _=>rfl) eh hframe
    rw [eqq]
    apply match_stage _ _ _ _ (fun _=>rfl)
    · rw [clean_project];funext k;cases k <;> rfl
    · intro k hk
      cases k with
      | inr k=>cases k <;> rfl
      | inl k=>cases k with
        | inl k=>rfl
        | inr k=>cases k with
          | choose k=>cases k with
            | inl k=>cases k with
              | arg k=>cases k with
                | c=>exact False.elim (hk .pos rfl)
                | d=>exact False.elim (hk .neg rfl)
                | _=>rfl
              | _=>rfl
            | inr k=>cases k with
              | current=>exact False.elim (hk .current rfl)
              | best=>exact False.elim (hk .best rfl)
              | work=>rfl
          | write k=>cases k with
            | inl k=>cases k <;> rfl
            | inr k=>cases k <;> rfl
          | _=>rfl
  rw [hq'] at hq
  exact ⟨n+1,by omega,ticks_join hq (ticks_one rfl)⟩
end SharpSparseBases.Algorithm.Binary.GridRankLoop
