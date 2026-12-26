module
public import SharpSparseBases.AlgorithmMachineCompactWidthHorner
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactWidthSeed
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CompactWidthHorner UnaryHornerCircuit
abbrev B (L:ℕ):=UnaryHornerGate.Bank (2*L+2)
abbrev A (L:ℕ):B L→Type:=UnaryHornerGate.Alphabet
inductive Phase (L:ℕ) | seed (i:Fin L) | calc (q:UnaryHornerCircuit.Phase L) | done deriving DecidableEq,Fintype
abbrev Cfg (L:ℕ):=TM2.Cfg (A L) (Phase L) (Option Bool)
abbrev Stmt (L:ℕ):=TM2.Stmt (A L) (Phase L) (Option Bool)
def phaseAt (L i:ℕ):Phase L:=if h:i<L then .seed ⟨i,h⟩ else .calc (entry 0)
def addTokens {L:ℕ} (key:B L):ℕ→Stmt L→Stmt L
 | 0,s=>s
 | n+1,s=>.push key (fun _=>false) (addTokens key n s)
noncomputable def machine (p:Polynomial ℕ) {L:ℕ}:Phase L→Stmt L
 | .seed i=>addTokens (.source (coeffKey i)) (p.coeff (L-1-i.val)) (.goto fun _=>phaseAt L (i.val+1))
 | .calc q=>relocate (UnaryHornerGate.sameLayout (2*L+2)) Phase.calc (fun _=>.done) (UnaryHornerCircuit.machine gates q)
 | .done=>.halt
def seeded (p:Polynomial ℕ) (L S i:ℕ) (j:Fin (2*L+2)):ℕ:=
  if j.val=0 then S else if L+2 ≤ j.val ∧ j.val<L+2+i then p.coeff (2*L+1-j.val) else 0
theorem seeded_zero (p:Polynomial ℕ) (L S:ℕ):
    seeded p L S 0=fun q=>if q=sizeKey L then S else 0:=by
  funext j
  by_cases h:j.val=0
  · have he:j=sizeKey L:=Fin.ext h
    subst j;rfl
  · have he:j≠sizeKey L:=fun e=>h (congrArg Fin.val e)
    simp [seeded,h,he]
theorem seeded_end (p:Polynomial ℕ) (L S:ℕ):seeded p L S L=CompactWidthHorner.seed p L S:=by
  funext j
  have hj:j.val<L+2+L:=by omega
  simp [seeded,CompactWidthHorner.seed,hj]
theorem seeded_update (p:Polynomial ℕ) (L S:ℕ) (i:Fin L):
    Function.update (seeded p L S i.val) (coeffKey i) (p.coeff (L-1-i.val))=seeded p L S (i.val+1):=by
  funext j
  by_cases h:j=coeffKey i
  · subst j
    rw [Function.update_self]
    change p.coeff (L-1-i.val)=(if L+2+i.val=0 then S else if L+2 ≤ L+2+i.val ∧ L+2+i.val<L+2+(i.val+1) then p.coeff (2*L+1-(L+2+i.val)) else 0)
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    congr 1;omega
  · rw [Function.update_of_ne h]
    have hn:j.val≠L+2+i.val:=fun e=>h (Fin.ext e)
    have hiff:(L+2 ≤ j.val ∧ j.val<L+2+i.val)↔(L+2 ≤ j.val ∧ j.val<L+2+(i.val+1)):=by omega
    simp only [seeded,hiff]
theorem seed_blank (p:Polynomial ℕ) (L S:ℕ) (i:Fin L):seeded p L S i.val (coeffKey i)=0:=by
  change (if L+2+i.val=0 then S else if L+2 ≤ L+2+i.val ∧ L+2+i.val<L+2+i.val then p.coeff _ else 0)=_
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
def owners {L:ℕ} (v:Fin (2*L+2)→ℕ):B L→List Bool:=FiniteFanout.owners (fun _=>[]) (UnaryHornerGate.words v)
def cfg {L:ℕ} (q:Option (Phase L)) (v:Fin (2*L+2)→ℕ):Cfg L:=⟨q,none,owners v⟩
theorem add_aux {L:ℕ} (key:B L) (n:ℕ) (s:B L→List Bool) (q:Phase L):
    TM2.stepAux (addTokens key n (.goto fun _=>q)) (none:Option Bool) s=
    (⟨some q,none,Function.update s key (List.replicate n false++s key)⟩:Cfg L):=by
  induction n generalizing s with
  | zero=>simp [addTokens,Function.update_eq_self,TM2.stepAux]
  | succ n ih=>
    simp only [addTokens,TM2.stepAux.eq_1]
    rw [ih]
    congr 1
    funext j
    by_cases h:j=key
    · subst j;simp [List.replicate_succ',List.append_assoc]
    · simp [Function.update_of_ne h]
theorem owners_update {L:ℕ} (v:Fin (2*L+2)→ℕ) (j:Fin (2*L+2)) (n:ℕ):
    Function.update (owners v) (.source j) (List.replicate n false)=owners (Function.update v j n):=by
  funext k
  cases k with
  | source i=>
    by_cases h:i=j
    · subst i;simp [owners,FiniteFanout.owners,UnaryHornerGate.words,UnaryHornerGate.tok,LocalUnaryAddress.tokens]
    · simp [owners,FiniteFanout.owners,UnaryHornerGate.words,Function.update_of_ne h,show (FiniteFanout.Bank.source i:B L)≠.source j from fun e=>h (FiniteFanout.Bank.source.inj e)]
  | child k=>rfl
  | work=>rfl
theorem seed_step (p:Polynomial ℕ) (L S:ℕ) (i:Fin L):
    TM2.step (machine p) (cfg (some (.seed i)) (seeded p L S i.val))=
      some (cfg (some (phaseAt L (i.val+1))) (seeded p L S (i.val+1))):=by
  simp only [TM2.step,cfg,machine,add_aux]
  have h:owners (seeded p L S i.val) (.source (coeffKey i))=[]:=by
    change List.replicate (seeded p L S i.val (coeffKey i)) false=[]
    rw [seed_blank];rfl
  rw [h,List.append_nil,owners_update,seeded_update]
theorem seed_run (p:Polynomial ℕ) (L S i n:ℕ) (h:i+n=L):
    Ticks (TM2.step (machine p)) n (cfg (some (phaseAt L i)) (seeded p L S i))
      (cfg (some (.calc (entry 0))) (CompactWidthHorner.seed p L S)):=by
  induction n generalizing i with
  | zero=>
    have he:i=L:=by omega
    subst i
    rw [seeded_end]
    have hp:phaseAt L L=.calc (entry 0):=by simp [phaseAt]
    rw [hp];exact .nil _
  | succ n ih=>
    have hi:i<L:=by omega
    have hp:phaseAt L i=.seed ⟨i,hi⟩:=by simp [phaseAt,hi]
    rw [hp]
    exact Ticks.cons (seed_step p L S ⟨i,hi⟩) (ih (i+1) (by omega))
theorem encoded (p:Polynomial ℕ) (S:ℕ):
    let L:=p.natDegree+1
    let v:=evalFrom gates 0 (CompactWidthHorner.seed p L S)
    ∃ t≤L+priceFrom gates 0 (CompactWidthHorner.seed p L S)+1,
      Ticks (TM2.step (machine p)) t
        (cfg (some (phaseAt L 0)) (fun j=>if j=sizeKey L then S else 0)) (cfg none v) ∧
      (owners v) (.source (widthKey L))=List.replicate (p.eval S) false:=by
  intro L v
  have h1:=seed_run p L S 0 L (by omega)
  rw [seeded_zero] at h1
  obtain ⟨h2,he⟩:=CompactWidthHorner.encoded p S
  obtain ⟨s,ht,hp,_⟩:=halt_to_next (UnaryHornerGate.sameLayout (2*L+2)) Phase.calc (fun _=>.done)
    (UnaryHornerCircuit.machine gates) (machine p) (fun _=>rfl) h2
    (b:=cfg (some (.calc (entry 0))) (CompactWidthHorner.seed p L S))
    (by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have hs:s=owners v:=by
    funext k;have hx:=congrFun hp k;change List.map id (s k)=owners v k at hx;rw [List.map_id] at hx;exact hx
  rw [hs] at ht
  have h3:TM2.step (machine p) (cfg (some .done) v)=some (cfg none v):=rfl
  refine ⟨_,le_rfl,ticks_join (ticks_join h1 ht) (ticks_one h3),?_⟩
  change List.replicate (v (widthKey L)) false=_
  exact congrArg (fun n=>List.replicate n false) he
end SharpSparseBases.Algorithm.Binary.CompactWidthSeed
