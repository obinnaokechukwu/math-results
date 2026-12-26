module
public import SharpSparseBases.AlgorithmMachineGridRawClassProvisionOwners
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank (d:ℕ) | core (k:GridRawClassProvisionLink.Bank d) | targets | quota | saved | rev
deriving DecidableEq,Fintype
inductive Phase (d:ℕ) | copy (i:Fin (d+4)) (p:CopyWord.Phase) | run (p:GridRawClassProvisionLink.Phase d) | done
abbrev Alphabet {d:ℕ} (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
abbrev Cfg d:=TM2.Cfg (Alphabet (d:=d)) (Phase d) Reg
abbrev Stmt d:=TM2.Stmt (Alphabet (d:=d)) (Phase d) Reg
def source {d:ℕ} (i:Fin (d+4)):Bank d:=
  if h:i.val<d+2 then .core (GridRawClassProvisionLink.classRawAxis ⟨i.val,h⟩) else if i.val=d+2 then .targets else .quota
def dest {d:ℕ} (i:Fin (d+4)):Bank d:=
  if h:i.val<d+2 then .core (GridRawClassProvisionLink.sizeOwner ⟨i.val,h⟩) else if i.val=d+2 then .core (GridRawClassProvisionLink.targetCountOwner d) else .core (GridRawClassProvisionLink.quotaOwner d)
def negEquiv:Bool≃Bool:=⟨Bool.not,Bool.not,by decide,by decide⟩
def slot {d:ℕ} (i:Fin (d+4)):CopyWord.Bank→Bank d
 | .source=>source i | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>dest i
theorem slot_inj {d:ℕ} (i:Fin (d+4)):Function.Injective (slot i):=by
  intro a b e
  by_cases h:i.val < d+2 <;> by_cases h2:i.val=d+2 <;>
    cases a <;> cases b <;> first | rfl | simp [slot,source,dest,h,h2,GridRawClassProvisionLink.classRawAxis,GridRawClassProvisionLink.sizeOwner,GridRawClassProvisionLink.targetCountOwner,GridRawClassProvisionLink.quotaOwner] at e
def copyLayout {d:ℕ} (i:Fin (d+4)):Layout CopyWord.Alphabet (Alphabet (d:=d)):=⟨⟨slot i,slot_inj i⟩,fun k=>if k=.forwardCopy then negEquiv else Equiv.refl Bool⟩
def coreLayout (d:ℕ):Layout (GridRawClassProvisionLink.Alphabet (d:=d)) (Alphabet (d:=d)):=⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def next {d:ℕ} (i:Fin (d+4)):Phase d:=
  if h:i.val+1<d+4 then .copy ⟨i.val+1,h⟩ (.read false) else .run (.classData (.prep (.copy (.read true))))
noncomputable def machine (d:ℕ):Phase d→Stmt d
 | .copy i p=>relocate (copyLayout i) (Phase.copy i) (fun _=>next i) (CopyWord.machine p)
 | .run p=>relocate (coreLayout d) Phase.run (fun _=>.done) (GridRawClassProvisionLink.machine d p)
 | .done=>.halt
theorem stack_calls (d:ℕ) (p:Phase d):stackCalls (machine d p)≤5:=by
  cases p with
  | copy i p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | run p=>rw [machine,relocate_calls];exact GridRawClassProvisionLink.stack_calls d p
  | done=>simp [machine,stackCalls]

theorem copy_step {d:ℕ} (i:Fin (d+4)) (s:Bank d→List Bool) (n:ℕ) (v:Reg)
    (hs:s (source i)=List.replicate n true) (hd:s (dest i)=[]) (hw:s .saved=[]) (hr:s .rev=[]):
    Ticks (TM2.step (machine d)) (3*n+4)
      (⟨some (.copy i (.read false)),v,s⟩:Cfg d)
      ⟨some (next i),none,Function.update s (dest i) (List.replicate n false)⟩:=by
  have h:=CopyWord.encoded_forward_copy (List.replicate n true) v
  rw [List.length_replicate] at h
  have hrel:Related (copyLayout i) (Phase.copy i) (fun _=>next i) (CopyWord.cfg (some (.read false)) v (List.replicate n true) [] [] [])
        (⟨some (.copy i (.read false)),v,s⟩:Cfg d):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,copyLayout,CopyWord.cfg,CopyWord.owners,slot,hs,hd,hw,hr]
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next (copyLayout i) (Phase.copy i) (fun _=>next i) CopyWord.machine (machine d) (fun _=>rfl) h hrel
  have he:z=Function.update s (dest i) (List.replicate n false):=by
    funext k
    by_cases hk:∃ j,k=(copyLayout i).slot j
    · obtain ⟨j,rfl⟩:=hk
      have hj:=congrFun hp j
      cases j with
      | source=>
        change (z (source i)).map id=List.replicate n true at hj
        rw [List.map_id] at hj
        have hne:source i≠dest i:=fun e=>by cases slot_inj i (show slot i .source=slot i .forwardCopy from e)
        simpa [copyLayout,slot,Function.update_of_ne hne,hs] using hj
      | saved=>
        change (z .saved).map id=[] at hj
        rw [List.map_id] at hj
        have hne:Bank.saved≠dest i:=fun e=>by cases slot_inj i (show slot i .saved=slot i .forwardCopy from e)
        simpa [copyLayout,slot,Function.update_of_ne hne,hw] using hj
      | reverseCopy=>
        change (z .rev).map id=[] at hj
        rw [List.map_id] at hj
        have hne:Bank.rev≠dest i:=fun e=>by cases slot_inj i (show slot i .reverseCopy=slot i .forwardCopy from e)
        simpa [copyLayout,slot,Function.update_of_ne hne,hr] using hj
      | forwardCopy=>
        change (z (dest i)).map Bool.not=List.replicate n true at hj
        have hj':=(congrArg (List.map Bool.not) hj)
        simpa [copyLayout,slot,List.map_map,Function.comp_def] using hj'
    · rw [hf k (by simpa using hk),Function.update_of_ne]
      intro h;exact hk ⟨.forwardCopy,h⟩
  simpa [he] using hz
theorem dest_inj {d:ℕ}:Function.Injective (dest (d:=d)):=by
  intro i j e
  have hiB:=i.isLt
  have hjB:=j.isLt
  by_cases hi:i.val < d+2 <;> by_cases hj:j.val < d+2 <;> by_cases hi':i.val=d+2 <;> by_cases hj':j.val=d+2
  all_goals simp [dest,hi,hj,hi',hj',GridRawClassProvisionLink.sizeOwner,GridRawClassProvisionLink.targetCountOwner,GridRawClassProvisionLink.quotaOwner] at e
  all_goals apply Fin.ext
  all_goals omega
theorem source_not_dest {d:ℕ} (i j:Fin (d+4)):source i≠dest j:=by
  intro e
  by_cases hi:i.val < d+2 <;> by_cases hj:j.val < d+2 <;> by_cases hi':i.val=d+2 <;> by_cases hj':j.val=d+2 <;>
    simp [source,dest,hi,hj,hi',hj',GridRawClassProvisionLink.classRawAxis,GridRawClassProvisionLink.sizeOwner,GridRawClassProvisionLink.targetCountOwner,GridRawClassProvisionLink.quotaOwner] at e
theorem saved_not_dest {d:ℕ} (i:Fin (d+4)):Bank.saved≠dest i:=by
  intro e;by_cases h:i.val < d+2 <;> by_cases h2:i.val=d+2 <;> simp [dest,h,h2] at e
theorem rev_not_dest {d:ℕ} (i:Fin (d+4)):Bank.rev≠dest i:=by
  intro e;by_cases h:i.val < d+2 <;> by_cases h2:i.val=d+2 <;> simp [dest,h,h2] at e
noncomputable def filled {d:ℕ} (s:Bank d→List Bool) (counts:Fin (d+4)→ℕ) (n:ℕ) (k:Bank d):List Bool:=
  if h:∃i,dest i=k then if h.choose.val<n then List.replicate (counts h.choose) false else s k else s k
theorem filled_dest {d:ℕ} (s:Bank d→List Bool) (counts:Fin (d+4)→ℕ) (n:ℕ) (i:Fin (d+4)):
    filled s counts n (dest i)=if i.val<n then List.replicate (counts i) false else s (dest i):=by
  unfold filled
  split
  · rename_i h
    have e:h.choose=i:=dest_inj h.choose_spec
    rw [e]
  · rename_i h
    exact False.elim (h ⟨i,rfl⟩)
theorem filled_frame {d:ℕ} (s:Bank d→List Bool) (counts:Fin (d+4)→ℕ) (n:ℕ) (k:Bank d) (h:∀i,k≠dest i):
    filled s counts n k=s k:=by
  unfold filled
  split
  · rename_i e
    exact False.elim (h e.choose e.choose_spec.symm)
  · rfl
theorem filled_zero {d:ℕ} (s:Bank d→List Bool) (counts:Fin (d+4)→ℕ):filled s counts 0=s:=by
  funext k
  by_cases h:∃i,k=dest i
  · obtain ⟨i,rfl⟩:=h
    simp [filled_dest]
  · exact filled_frame s counts 0 k (by simpa using h)
theorem filled_next {d:ℕ} (s:Bank d→List Bool) (counts:Fin (d+4)→ℕ) (i:Fin (d+4)):
    filled s counts (i.val+1)=Function.update (filled s counts i.val) (dest i) (List.replicate (counts i) false):=by
  funext k
  by_cases h:∃ j,k=dest j
  · obtain ⟨j,rfl⟩:=h
    by_cases e:j=i
    · subst j;simp [filled_dest]
    · have he:dest j≠dest i:=fun x=>e (dest_inj x)
      have hj:j.val≠i.val:=fun x=>e (Fin.ext x)
      rw [Function.update_of_ne he,filled_dest,filled_dest]
      have hlt:(j.val < i.val+1)↔(j.val < i.val):=by omega
      simp [hlt]
  · rw [filled_frame s counts _ _ (by simpa using h),Function.update_of_ne,filled_frame s counts _ _ (by simpa using h)]
    intro e;exact h ⟨i,e⟩
def beginAt (d n:ℕ):Phase d:=if h:n<d+4 then .copy ⟨n,h⟩ (.read false) else .run (.classData (.prep (.copy (.read true))))
def prices {d:ℕ} (counts:Fin (d+4)→ℕ):List ℕ:=List.ofFn fun i=>3*counts i+4
def copyPrice {d:ℕ} (counts:Fin (d+4)→ℕ) (n:ℕ):ℕ:=((prices counts).take n).sum
theorem copies {d:ℕ} (s:Bank d→List Bool) (counts:Fin (d+4)→ℕ)
    (hs:∀i,s (source i)=List.replicate (counts i) true) (hd:∀i,s (dest i)=[]) (hw:s .saved=[]) (hr:s .rev=[]):
    ∀ n,n≤d+4→Ticks (TM2.step (machine d)) (copyPrice counts n)
      (⟨some (beginAt d 0),none,s⟩:Cfg d) ⟨some (beginAt d n),none,filled s counts n⟩:=by
  intro n hn
  induction n with
  | zero=>simp only [copyPrice,List.take_zero,List.sum_nil,filled_zero];exact .nil _
  | succ n ih=>
    have hi:n<d+4:=by omega
    let i:Fin (d+4):=⟨n,hi⟩
    have h0:=ih (by omega)
    have h1:=copy_step i (filled s counts n) (counts i) none
      ((filled_frame s counts n _ (source_not_dest i)).trans (hs i))
      (by rw [filled_dest];simp [i,hd])
      ((filled_frame s counts n _ saved_not_dest).trans hw)
      ((filled_frame s counts n _ rev_not_dest).trans hr)
    have hb:beginAt d n=.copy i (.read false):=by simp [beginAt,hi,i]
    have he:beginAt d (n+1)=next i:=rfl
    have hfill:filled s counts (n+1)=Function.update (filled s counts n) (dest i) (List.replicate (counts i) false):=filled_next s counts i
    rw [←hb,←he,←hfill] at h1
    have hp:copyPrice counts (n+1)=copyPrice counts n+(3*counts i+4):=by
      unfold copyPrice prices
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp;omega),List.getElem_ofFn]
      rw [List.sum_append];rfl
    rw [hp]
    exact ticks_join h0 h1
end SharpSparseBases.Algorithm.Binary.GridRawClassPrepare
