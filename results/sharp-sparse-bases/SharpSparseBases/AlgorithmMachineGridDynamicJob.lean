module
public import SharpSparseBases.AlgorithmMachineGridDynamicOwners
public import SharpSparseBases.AlgorithmMachineGridFlagParse
public import SharpSparseBases.AlgorithmMachineStackPrefixLink
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDynamicJob
open Turing ConditionalTM2 StackLinker GridJobs GridDynamicOwners
inductive Phase (d J P:ℕ)
  | init (q:GridSupportInitLoop.Phase (L d J))
  | parse (q:GridFlagParse.Phase (L d J))
  | occ (f:Fin (L d J)→Bool) (q:GridOccurrenceBinary.Phase (L d J) P J (K d))
  | done
abbrev Reg:=Option Bool
abbrev Stmt (d J P:ℕ):=TM2.Stmt (Alphabet (d:=d) (J:=J)) (Phase d J P) Reg
abbrev Cfg (d J P:ℕ):=TM2.Cfg (Alphabet (d:=d) (J:=J)) (Phase d J P) Reg
def parseLayout (d J:ℕ):Layout GridFlagParse.Alphabet (Alphabet (d:=d) (J:=J)):=
  ⟨⟨fun _=>.inr .flags,fun i j _=>Subsingleton.elim i j⟩,fun _=>Equiv.refl Bool⟩
def axis (d J:ℕ) (j:Fin (L d J)):Fin d:=(finProdFinEquiv.symm j).2
def route (d J:ℕ) (f:Fin (L d J)→Bool):Fin (J*K d)→Fin (L d J+C d J):=
  routeFromFlags (L d J) J d f (fun j i=>finProdFinEquiv (j,i))
def entry (d J P:ℕ):GridOccurrenceBinary.Phase (L d J) P J (K d):=
  .loop (.entry (GridOccurrenceLoop.first P J (K d)))
def machine {d J P:ℕ} (hj:0<J) (flag:Bool) (pairs:Fin P→GridPairLoop.Pair (L d J)):Phase d J P→Stmt d J P
  | .init q=>relocate (supportLayout d J) .init (fun _=>.parse GridFlagParse.start) (GridSupportInitLoop.machine (axis d J) q)
  | .parse (.done f)=>.load (fun _=>none) (.goto fun _=>.occ f (entry d J P))
  | .parse q=>relocate (parseLayout d J) .parse (fun _=>.done) (GridFlagParse.machine q)
  | .occ f q=>relocate (occLayout d J) (.occ f) (fun _=>.done)
      (GridOccurrenceBinary.machine hj (by unfold K;omega) (route d J f) flag pairs q)
  | .done=>.halt
def cfg {d J P:ℕ} (q:Option (Phase d J P)) (r:Reg) (oc:Bank d J→List Bool):Cfg d J P:=⟨q,r,oc⟩

theorem init_lift {d J P:ℕ} (hj:0<J) (flag:Bool) (pairs:Fin P→GridPairLoop.Pair (L d J))
    (slots fixed high:Fin (L d J)→ℕ) (rowLast:Fin (J*2)→ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (w:ℕ) (support:Fin d→List ℕ) (flags:List Bool) (t:ℕ) (r r':Reg)
    (ht:Ticks (TM2.step (GridSupportInitLoop.machine (axis d J))) t
      (GridSupportInitLoop.cfg (some (GridSupportInitLoop.start (fun _=>false))) r
        (fun i=>rad i.castSucc.succ) support slots (fun _=>0) (fun _=>0))
      (GridSupportInitLoop.withFlags none r' (fun i=>rad i.castSucc.succ) support slots fixed high flags)):
    Ticks (TM2.step (machine (d:=d) (J:=J) (P:=P) hj flag pairs)) t
      (cfg (d:=d) (J:=J) (P:=P) (some (.init (GridSupportInitLoop.start (fun _=>false)))) r
        (combined slots (fun _=>0) (fun _=>0) rowLast rad data w support []))
      (cfg (d:=d) (J:=J) (P:=P) (some (.parse GridFlagParse.start)) r' (combined slots fixed high rowLast rad data w support flags)):=by
  let W0:=combined slots (fun _=>0) (fun _=>0) rowLast rad data w support []
  let W1:=combined slots fixed high rowLast rad data w support flags
  have hb:Related (supportLayout d J) .init (fun _=>.parse GridFlagParse.start)
      (GridSupportInitLoop.cfg (some (GridSupportInitLoop.start (fun _=>false))) r
        (fun i=>rad i.castSucc.succ) support slots (fun _=>0) (fun _=>0))
      (cfg (d:=d) (J:=J) (P:=P) (some (.init (GridSupportInitLoop.start (fun _=>false)))) r W0):=by
    refine ⟨rfl,rfl,?_⟩
    change project (supportLayout d J) W0=_
    rw [support_projection]
    have h:=GridSupportInitLoop.emptyFlags_cfg
      (some (GridSupportInitLoop.start (fun _=>false))) r (fun i=>rad i.castSucc.succ) support slots (fun _=>0) (fun _=>0)
    exact congrArg TM2.Cfg.stk h
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (supportLayout d J) .init (fun _=>.parse GridFlagParse.start)
    (GridSupportInitLoop.machine (axis d J)) (machine (d:=d) (J:=J) (P:=P) hj flag pairs) (fun _=>rfl) ht hb
  have he:z=cfg (d:=d) (J:=J) (P:=P) (some (.parse GridFlagParse.start)) r' W1:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hproj⟩:=hr
    change p=some (.parse GridFlagParse.start) at hp
    change v=r' at hv
    subst p;subst v;congr 1;funext j
    classical
    by_cases hh:∃k:GridSupportInitLoop.Bank d (L d J),supportSlot k=j
    · obtain ⟨k,rfl⟩:=hh
      have h₁:=congrFun hproj k
      have h₂:=congrFun (support_projection slots fixed high rowLast rad data w support flags) k
      change (st (supportSlot k)).map id=_ at h₁
      change (W1 (supportSlot k)).map id=_ at h₂
      simp only [List.map_id_fun,GridSupportInitLoop.withFlags] at h₁ h₂
      exact h₁.trans h₂.symm
    · have ho (k:GridSupportInitLoop.Bank d (L d J)):j≠supportSlot k:=fun he=>hh ⟨k,he.symm⟩
      exact (hf j ho).trans (unchanged_outside slots (fun _=>0) fixed (fun _=>0) high rowLast rad data w support [] flags j ho)
  exact he ▸ hz

theorem parse_lift {d J P:ℕ} (hj:0<J) (flag:Bool) (pairs:Fin P→GridPairLoop.Pair (L d J))
    (oc:GridOccurrenceBinary.Bank (L d J) (C d J) J (K d)→List Bool)
    (support:Fin d→List ℕ) (f:Fin (L d J)→Bool) (r:Reg):
    ∃ r',Ticks (TM2.step (machine (d:=d) (J:=J) (P:=P) hj flag pairs)) (L d J)
      (cfg (d:=d) (J:=J) (P:=P) (some (.parse GridFlagParse.start)) r (owners oc support (List.ofFn f)))
      (cfg (d:=d) (J:=J) (P:=P) (some (.parse (.done f))) r' (owners oc support [])):=by
  obtain ⟨r',ht⟩:=GridFlagParse.encoded f r
  let terminal:GridFlagParse.Phase (L d J)→Prop:=fun p=>∃g,p=.done g
  have hh (q:GridFlagParse.Phase (L d J)) (h:terminal q):GridFlagParse.machine q=.halt:=by obtain ⟨g,rfl⟩:=h;rfl
  have hcode (q:GridFlagParse.Phase (L d J)) (h:¬terminal q):
      machine (d:=d) (J:=J) (P:=P) hj flag pairs (.parse q)=relocate (parseLayout d J) .parse (fun _=>.done) (GridFlagParse.machine q):=by
    cases q with
    | read i g=>rfl
    | done g=>exact False.elim (h ⟨g,rfl⟩)
  have hb:Related (parseLayout d J) .parse (fun _=>.done)
      (GridFlagParse.cfg (some GridFlagParse.start) r (List.ofFn f))
      (cfg (d:=d) (J:=J) (P:=P) (some (.parse GridFlagParse.start)) r (owners oc support (List.ofFn f))):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (List.ofFn f).map id=_
    simp [GridFlagParse.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_active_prefix (parseLayout d J) .parse (fun _=>.done)
    GridFlagParse.machine (machine (d:=d) (J:=J) (P:=P) hj flag pairs) terminal hh hcode ht rfl hb
  have he:z=cfg (d:=d) (J:=J) (P:=P) (some (.parse (.done f))) r' (owners oc support []):=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hproj⟩:=hr
    change p=some (.parse (.done f)) at hp
    change v=r' at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>exact hf _ (by intro i;simp [parseLayout])
    | inr k=>cases k with
      | flags=>
        have hh:=congrFun hproj ()
        change (st (.inr .flags)).map id=[] at hh
        change st (.inr .flags)=[]
        simpa using hh
      | axis i=>exact hf (.inr (.axis i)) (by intro j;change (.inr (.axis i):Bank d J)≠.inr .flags;simp)
      | used=>exact hf (.inr .used) (by intro j;change (.inr .used:Bank d J)≠.inr .flags;simp)
      | saved=>exact hf (.inr .saved) (by intro j;change (.inr .saved:Bank d J)≠.inr .flags;simp)
      | work=>exact hf (.inr .work) (by intro j;change (.inr .work:Bank d J)≠.inr .flags;simp)
  exact ⟨r',he ▸ hz⟩

theorem occ_lift {d J P:ℕ} (hj:0<J) (flag:Bool) (pairs:Fin P→GridPairLoop.Pair (L d J))
    (f:Fin (L d J)→Bool) (a b:GridOccurrenceBinary.Bank (L d J) (C d J) J (K d)→List Bool)
    (support:Fin d→List ℕ) (t:ℕ) (r:Reg)
    (ht:Ticks (TM2.step (GridOccurrenceBinary.machine hj (by unfold K;omega) (route d J f) flag pairs)) t
      ⟨some (entry d J P),none,a⟩ ⟨none,r,b⟩):
    Ticks (TM2.step (machine (d:=d) (J:=J) (P:=P) hj flag pairs)) t
      (cfg (d:=d) (J:=J) (P:=P) (some (.occ f (entry d J P))) none (owners a support []))
      (cfg (d:=d) (J:=J) (P:=P) (some .done) r (owners b support [])):=by
  have hb:Related (occLayout d J) (.occ f) (fun _=>.done)
      ⟨some (entry d J P),none,a⟩ (cfg (d:=d) (J:=J) (P:=P) (some (.occ f (entry d J P))) none (owners a support [])):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (a k).map id=a k;simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (occLayout d J) (.occ f) (fun _=>.done)
    (GridOccurrenceBinary.machine hj (by unfold K;omega) (route d J f) flag pairs)
    (machine (d:=d) (J:=J) (P:=P) hj flag pairs) (fun _=>rfl) ht hb
  have he:z=cfg (d:=d) (J:=J) (P:=P) (some .done) r (owners b support []):=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hproj⟩:=hr
    change p=some .done at hp
    change v=r at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>
      have hh:=congrFun hproj k
      change (st (.inl k)).map id=b k at hh
      change st (.inl k)=b k
      simpa using hh
    | inr k=>
      have H:=hf (.inr k) (by intro j;change (.inr k:Bank d J)≠.inl j;simp)
      cases k <;> exact H
  exact he ▸ hz

end SharpSparseBases.Algorithm.Binary.GridDynamicJob
