module
public import SharpSparseBases.AlgorithmMachineGridPrepOutside
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPrep
open Turing ConditionalTM2 StackLinker GridJobs GridOnline GridCandidateMaster GridDynamicOwners GridInitCommand GridSlotsLoop GridSharedScore GridSupportLookup
noncomputable abbrev Ncmd (d a:ℕ):=Fintype.card (Index d a)
inductive Phase (d a:ℕ)
  | prep (q:GridInitPlan.Phase (Ncmd d a))
  | choose (q:GridSlotsLoop.Phase d a)
  | done
abbrev Bank (d a:ℕ):=GridInitCommand.Bank (Host d a)
abbrev Alphabet {d a:ℕ} (_:Bank d a):=Bool
def prepLayout (d a:ℕ):Layout (GridInitCommand.Alphabet (H:=Host d a)) (Alphabet (d:=d) (a:=a)):=GridInitPlan.sameLayout _
def chooseLayout (d a:ℕ):Layout (GridSlotsLoop.Alphabet (d:=d) (a:=a)) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (d a:ℕ) (ha:0<a):Phase d a→TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool)
  | .prep q=>relocate (prepLayout d a) .prep (fun _=>.choose (beginSlots d a)) (GridInitPlan.machine (commands d a) q)
  | .choose q=>relocate (chooseLayout d a) .choose (fun _=>.done) (GridSlotsLoop.machine ha q)
  | .done=>.halt
def cfg {d a:ℕ} (p:Option (Phase d a)) (r:Option Bool) (s:Host d a→List Bool):TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool):=
  ⟨p,r,GridInitCommand.owners s⟩
noncomputable def startPhase (d a:ℕ):Phase d a:=.prep (GridInitPlan.atIndex (commands d a) 0)
theorem prepared_run {d a:ℕ} (ha:0<a) (s z:Host d a→List Bool) (n:ℕ)
    (hc:Ticks (TM2.step (GridInitPlan.machine (commands d a))) n
      (GridInitPlan.cfg (some (GridInitPlan.atIndex (commands d a) 0)) none s) (GridInitPlan.cfg none none z)):
    Ticks (TM2.step (machine d a ha)) n (cfg (some (startPhase d a)) none s)
      (cfg (some (.choose (beginSlots d a))) none z):=by
  have hb:Related (prepLayout d a) Phase.prep (fun _=>.choose (beginSlots d a))
      (GridInitPlan.cfg (some (GridInitPlan.atIndex (commands d a) 0)) none s) (cfg (some (startPhase d a)) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (GridInitCommand.owners s k).map id=_;simp [GridInitPlan.cfg]
  obtain ⟨c,h,hrel,_⟩:=relocate_run (prepLayout d a) Phase.prep (fun _=>.choose (beginSlots d a))
    (GridInitPlan.machine (commands d a)) (machine d a ha) (fun _=>rfl) hc hb
  have e:c=cfg (some (.choose (beginSlots d a))) none z:=by
    rcases c with ⟨p,r,stk⟩
    obtain ⟨hp,hr,hs⟩:=hrel
    change p=some (.choose (beginSlots d a)) at hp;change r=none at hr;subst p;subst r;congr 1
    funext k;have hh:=congrFun hs k;change (stk k).map id=GridInitCommand.owners z k at hh;simpa using hh
  exact e ▸ h
theorem chosen_run {d a:ℕ} (ha:0<a) (s z:Host d a→List Bool) (n:ℕ)
    (hc:Ticks (TM2.step (GridSlotsLoop.machine ha)) n
      ⟨some (beginSlots d a),none,s⟩ ⟨none,none,z⟩):
    Ticks (TM2.step (machine d a ha)) (n+1) (cfg (some (.choose (beginSlots d a))) none s)
      (cfg none none z):=by
  have hb:Related (chooseLayout d a) Phase.choose (fun _=>.done)
      ⟨some (beginSlots d a),none,s⟩ (cfg (some (.choose (beginSlots d a))) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (s k).map id=s k;simp
  obtain ⟨c,h,hrel,hfr⟩:=relocate_run (chooseLayout d a) Phase.choose (fun _=>.done)
    (GridSlotsLoop.machine ha) (machine d a ha) (fun _=>rfl) hc hb
  have e:c=cfg (some .done) none z:=by
    rcases c with ⟨p,r,stk⟩
    obtain ⟨hp,hr,hs⟩:=hrel
    change p=some .done at hp;change r=none at hr;subst p;subst r;congr 1
    funext k;cases k with
    | inl k=>have hh:=congrFun hs k;change (stk (.inl k)).map id=z k at hh;simpa [GridInitCommand.owners] using hh
    | inr k=>exact hfr (.inr k) (by intro i;simp [chooseLayout])
  rw [e] at h
  exact ticks_join h (ticks_one rfl)
noncomputable def price (d a U w:ℕ):ℕ:=Ncmd d a*(2*(U+w)+5)+1+gridClockP d a U w+1
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem prepared_source (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (seed:GridDraw Z b):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    prepared b sizes R N a L.w L.B L.RT data=
      GridSlotsLoop.owners (stateWords L F alphabet ⟨fullGridSupport,fullGridSeed seed⟩ 0) b [] (fun _=>[]):=by
  dsimp only
  have h: supportCodes fullGridSupport alphabet (fullGridSeed seed)=(fun i=>List.replicate (b i) 0):=by
    funext i;exact GridSupportFullInit.supportCodes_full _ _ (fun _=>rfl) alphabet i
  unfold prepared stateWords
  rw [h]
theorem encoded_grid_raw (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (seed:GridDraw Z b) (hb:∀i,0<b i):
    let S:GridSupports Z b:=fullGridSupport
    let s:Packed Z b:=⟨S,fullGridSeed seed⟩
    let final:=outerState L F alphabet s d
    let g:=gridChoose (fun k:GridSlot b=>List.ofFn (alphabet k.1).symm) (slotsOrder b) F S s.2 a L.B L.RT
    let ranks:=fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(alphabet i (g i j)).val)
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    ∃ t≤price d a L.U L.w,Ticks (TM2.step (machine d a L.ha)) t
      (cfg (some (startPhase d a)) none (rawFrame b sizes R N L.w L.B L.RT data))
      (cfg none none (decodedFrame (stateWords L F alphabet final 0) b ranks d)):=by
  dsimp only
  obtain ⟨t,ht,hp⟩:=init_exact (a:=a) b sizes R N L.w L.B L.RT (L.U+L.w) _
    (L.hR.trans (Nat.le_add_right _ _)) (L.hN.trans (Nat.le_add_right _ _)) (fun i=>(L.hslots i).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  rw [prepared_source L F alphabet seed] at hp
  obtain ⟨m,hm,hc⟩:=GridSlotsLoop.encoded_grid_choose L F alphabet seed hb
  refine ⟨t+(m+1),?_ ,ticks_join (prepared_run L.ha _ _ _ hp) (chosen_run L.ha _ _ _ hc)⟩
  unfold price;change t≤Ncmd d a*(2*(L.U+L.w)+5)+1 at ht;omega
end SharpSparseBases.Algorithm.Binary.GridPrep
