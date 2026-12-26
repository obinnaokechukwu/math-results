module
public import SharpSparseBases.AlgorithmMachineLocalConjunction
public import SharpSparseBases.AlgorithmMachineLocalRouteDrain
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalRoutedAtom
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

inductive Extra (K:ℕ)
  | acc (b:Bool) | radix (k:Fin K) | scratch | data | width | work | reversed | out
deriving DecidableEq, Fintype, Repr
abbrev Bank (S J K:ℕ):=LocalRouteCopy.Bank S (J*K) ⊕ Extra K
inductive Phase (J K:ℕ)
  | route (q:LocalRouteCopy.Phase (J*K)) | conj (q:LocalConjunction.Phase J K)
  | drain (bit:Bool) (q:LocalRouteDrain.Phase (J*K)) | done (bit:Bool)
deriving DecidableEq, Fintype, Repr
abbrev Alphabet {S J K:ℕ} (_:Bank S J K):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt (S J K:ℕ):=TM2.Stmt (Alphabet (S:=S) (J:=J) (K:=K)) (Phase J K) Reg
abbrev Cfg (S J K:ℕ):=TM2.Cfg (Alphabet (S:=S) (J:=J) (K:=K)) (Phase J K) Reg

def copyLayout (S J K:ℕ):Layout (LocalRouteCopy.Alphabet (S:=S) (D:=J*K)) (Alphabet (S:=S) (J:=J) (K:=K)) where
  slot:=⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩
  symbols:=fun _=>Equiv.refl Bool

def conjSlot {S J K:ℕ}:LocalConjunction.Bank J K→Bank S J K
  | .digit j k=>.inl (.dest (finProdFinEquiv (j,k)))
  | .acc b=>.inr (.acc b) | .radix k=>.inr (.radix k) | .scratch=>.inr .scratch
  | .data=>.inr .data | .width=>.inr .width | .work=>.inr .work | .reversed=>.inr .reversed | .out=>.inr .out

theorem conjSlot_inj {S J K:ℕ}:Function.Injective (conjSlot (S:=S) (J:=J) (K:=K)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [conjSlot]

def conjLayout (S J K:ℕ):Layout (LocalConjunction.Alphabet (J:=J) (K:=K)) (Alphabet (S:=S) (J:=J) (K:=K)) where
  slot:=⟨conjSlot,conjSlot_inj⟩
  symbols:=fun _=>Equiv.refl Bool

def startConj {J K:ℕ} (hj:0<J) (hk:0<K) (flag:Bool):LocalConjunction.Phase J K :=
  .site ⟨0,hj⟩ flag (.address (.run ⟨0,hk⟩ false .outer))

def machine {S J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin S) (flag:Bool):Phase J K→Stmt S J K
  | .route q=>relocate (copyLayout S J K) .route (fun _=>.conj (startConj hj hk flag)) (LocalRouteCopy.machine route q)
  | .conj q=>relocate (conjLayout S J K) .conj (fun r=>.drain (r.getD false) (LocalRouteDrain.first (J*K))) (LocalConjunction.machine hk q)
  | .drain bit q=>relocate (copyLayout S J K) (.drain bit) (fun _=>.done bit) (LocalRouteDrain.machine q)
  | .done bit=>.load (fun _=>some bit) .halt

def routed {S J K:ℕ} (route:Fin (J*K)→Fin S) (values:Fin S→ℕ):Fin J→Fin K→ℕ :=
  fun j k=>values (route (finProdFinEquiv (j,k)))

abbrev tokens:=LocalUnaryAddress.tokens

def owners {S J K:ℕ} (src:Fin S→List Bool) (dest:Fin (J*K)→List Bool)
    (rad:Fin K→ℕ) (data:List Bool):Bank S J K→List Bool
  | .inl k=>LocalRouteCopy.owners src dest k
  | .inr (.radix k)=>tokens (rad k)
  | .inr .data=>data
  | .inr _=>[]

def cfg {S J K:ℕ} (q:Option (Phase J K)) (v:Reg) (src:Fin S→List Bool) (dest:Fin (J*K)→List Bool)
    (rad:Fin K→ℕ) (data:List Bool):Cfg S J K:=
  ⟨q,v,owners src dest rad data⟩

theorem stack_calls {S J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin S) (flag:Bool) (q:Phase J K):
    stackCalls (machine hj hk route flag q)≤4:=by
  cases q with
  | route q=>simp only [machine,relocate_calls];exact (LocalRouteCopy.stack_calls route q).trans (by decide)
  | conj q=>simp only [machine,relocate_calls];exact LocalConjunction.stack_calls hk q
  | drain bit q=>simp only [machine,relocate_calls];exact (LocalRouteDrain.stack_calls (S:=S) q).trans (by decide)
  | done=>simp [machine,stackCalls]

theorem route_run {S J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin S) (flag:Bool)
    (src:Fin S→List Bool) (rad:Fin K→ℕ) (data:List Bool):
    let hp:0<J*K:=Nat.mul_pos hj hk
    Ticks (TM2.step (machine hj hk route flag)) (LocalRouteCopy.priceFrom route ⟨0,hp⟩ src)
      (cfg (some (.route (LocalRouteCopy.firstPhase (J*K)))) none src (fun _=>[]) rad data)
      (cfg (some (.conj (startConj hj hk flag))) none src (fun j=>src (route j)) rad data) := by
  dsimp only
  let hp:0<J*K:=Nat.mul_pos hj hk
  let i:Fin (J*K):=⟨0,hp⟩
  have hc:=LocalRouteCopy.encoded_from route i src (fun _=>[]) none
  simp only [i,zero_le,ite_true,List.append_nil] at hc
  have hb:Related (copyLayout S J K) .route (fun _=>.conj (startConj hj hk flag))
      (LocalRouteCopy.cfg (some (.copy i .take)) none src (fun _=>[]))
      (cfg (some (.route (LocalRouteCopy.firstPhase (J*K)))) none src (fun _=>[]) rad data):=by
    refine ⟨?_,rfl,?_⟩
    · simp [cfg,LocalRouteCopy.firstPhase,hp,i,Label,LocalRouteCopy.cfg]
    · funext k
      change (LocalRouteCopy.owners src (fun _=>[]) k).map id=LocalRouteCopy.owners src (fun _=>[]) k
      simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (copyLayout S J K) .route (fun _=>.conj (startConj hj hk flag))
      (LocalRouteCopy.machine route) (machine hj hk route flag) (fun _=>rfl) hc hb
  have he:z=cfg (some (.conj (startConj hj hk flag))) none src (fun j=>src (route j)) rad data:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.conj (startConj hj hk flag)) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    cases k with
    | inl k=>
      have hh:=congrFun hproj k
      simp [project,copyLayout,LocalRouteCopy.cfg] at hh
      exact hh
    | inr k=>
      have hh:=hf (.inr k) (fun _=>by simp [copyLayout])
      cases k <;> simpa [cfg,owners] using hh
  exact he ▸ hz

theorem conj_run {S J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin S) (flag:Bool)
    (values:Fin S→ℕ) (rad:Fin K→ℕ) (P:List ℕ→Bool)
    (h:∀j,LocalDense.Valid (List.ofFn rad) (List.ofFn (routed route values j))) :
    let src:=fun j=>tokens (values j)
    let dest:=fun j=>src (route j)
    let digits:=routed route values
    let data:=LocalDense.table P (List.ofFn rad)
    let bit:=LocalConjunction.andFrom ⟨0,hj⟩ flag (fun j=>P (List.ofFn (digits j)))
    Ticks (TM2.step (machine hj hk route flag)) (LocalConjunction.priceFrom hk ⟨0,hj⟩ rad digits)
      (cfg (some (.conj (startConj hj hk flag))) none src dest rad data)
      (cfg (some (.drain bit (LocalRouteDrain.first (J*K)))) (some bit) src dest rad data) := by
  dsimp only
  let src:=fun j=>tokens (values j)
  let dest:=fun j=>src (route j)
  let digits:=routed route values
  let data:=LocalDense.table P (List.ofFn rad)
  let bit:=LocalConjunction.andFrom ⟨0,hj⟩ flag (fun j=>P (List.ofFn (digits j)))
  have hc:=LocalConjunction.encoded_from hk ⟨0,hj⟩ flag rad digits P h
  dsimp only at hc
  have hb:Related (conjLayout S J K) .conj (fun r=>.drain (r.getD false) (LocalRouteDrain.first (J*K)))
      (LocalConjunction.cfg (some (startConj hj hk flag)) none rad digits data [])
      (cfg (some (.conj (startConj hj hk flag))) none src dest rad data):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,conjLayout,conjSlot,cfg,owners,LocalRouteCopy.owners,LocalConjunction.cfg,LocalConjunction.owners,LocalConjunction.tokens,src,dest,digits,routed]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (conjLayout S J K) .conj (fun r=>.drain (r.getD false) (LocalRouteDrain.first (J*K)))
      (LocalConjunction.machine hk) (machine hj hk route flag) (fun _=>rfl) hc hb
  have he:z=cfg (some (.drain bit (LocalRouteDrain.first (J*K)))) (some bit) src dest rad data:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.drain bit (LocalRouteDrain.first (J*K))) at hq
    change r=some bit at hr
    subst q;subst r
    congr 1
    funext k
    have hs (c:LocalConjunction.Bank J K):st (conjSlot c)=LocalConjunction.owners rad digits data [] c:=by
      have hh:=congrFun hproj c
      simp [project,conjLayout,LocalConjunction.cfg] at hh
      exact hh
    cases k with
    | inl k=>
      cases k with
      | source s=>exact hf (.inl (.source s)) (by intro c;cases c <;> simp [conjLayout,conjSlot])
      | work=>exact hf (.inl .work) (by intro c;cases c <;> simp [conjLayout,conjSlot])
      | dest l=>
        let p:=finProdFinEquiv.symm l
        have he:finProdFinEquiv p=l:=finProdFinEquiv.apply_symm_apply l
        rw [←he]
        exact hs (.digit p.1 p.2)
    | inr k=>
      cases k with
      | acc b=>exact hs (.acc b)
      | radix k=>exact hs (.radix k)
      | scratch=>exact hs .scratch
      | data=>exact hs .data
      | width=>exact hs .width
      | work=>exact hs .work
      | reversed=>exact hs .reversed
      | out=>exact hs .out
  exact he ▸ hz

theorem drain_run {S J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin S) (flag bit:Bool)
    (src:Fin S→List Bool) (dest:Fin (J*K)→List Bool) (rad:Fin K→ℕ) (data:List Bool):
    let hp:0<J*K:=Nat.mul_pos hj hk
    Ticks (TM2.step (machine hj hk route flag)) (LocalRouteDrain.priceFrom ⟨0,hp⟩ dest)
      (cfg (some (.drain bit (LocalRouteDrain.first (J*K)))) (some bit) src dest rad data)
      (cfg (some (.done bit)) none src (fun _=>[]) rad data) := by
  dsimp only
  let hp:0<J*K:=Nat.mul_pos hj hk
  let i:Fin (J*K):=⟨0,hp⟩
  have hc:=LocalRouteDrain.encoded_from i src dest (some bit)
  simp only [i,zero_le,ite_true] at hc
  have hb:Related (copyLayout S J K) (.drain bit) (fun _=>.done bit)
      (LocalRouteDrain.cfg (some (.clear i)) (some bit) src dest)
      (cfg (some (.drain bit (LocalRouteDrain.first (J*K)))) (some bit) src dest rad data):=by
    refine ⟨?_,rfl,?_⟩
    · simp [cfg,LocalRouteDrain.first,hp,i,Label,LocalRouteDrain.cfg]
    · funext k
      change (LocalRouteCopy.owners src dest k).map id=LocalRouteCopy.owners src dest k
      simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (copyLayout S J K) (.drain bit) (fun _=>.done bit)
      LocalRouteDrain.machine (machine hj hk route flag) (fun _=>rfl) hc hb
  have he:z=cfg (some (.done bit)) none src (fun _=>[]) rad data:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.done bit) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    cases k with
    | inl k=>
      have hh:=congrFun hproj k
      simp [project,copyLayout,LocalRouteDrain.cfg] at hh
      exact hh
    | inr k=>
      have hh:=hf (.inr k) (fun _=>by simp [copyLayout])
      cases k <;> simpa [cfg,owners] using hh
  exact he ▸ hz

def clock {S J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin S)
    (values:Fin S→ℕ) (rad:Fin K→ℕ):ℕ :=
  LocalRouteCopy.priceFrom route ⟨0,Nat.mul_pos hj hk⟩ (fun j=>tokens (values j))+
    LocalConjunction.priceFrom hk ⟨0,hj⟩ rad (routed route values)+
    LocalRouteDrain.priceFrom ⟨0,Nat.mul_pos hj hk⟩ (fun j=>tokens (values (route j)))+1

theorem encoded_atom {S J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin S) (flag:Bool)
    (values:Fin S→ℕ) (rad:Fin K→ℕ) (P:List ℕ→Bool)
    (h:∀j,LocalDense.Valid (List.ofFn rad) (List.ofFn (routed route values j))) :
    let src:=fun j=>tokens (values j)
    let data:=LocalDense.table P (List.ofFn rad)
    let bit:=LocalConjunction.andFrom ⟨0,hj⟩ flag (fun j=>P (List.ofFn (routed route values j)))
    Ticks (TM2.step (machine hj hk route flag)) (clock hj hk route values rad)
      (cfg (some (.route (LocalRouteCopy.firstPhase (J*K)))) none src (fun _=>[]) rad data)
      (cfg none (some bit) src (fun _=>[]) rad data) := by
  dsimp only
  let src:=fun j=>tokens (values j)
  let dest:=fun j=>src (route j)
  let data:=LocalDense.table P (List.ofFn rad)
  let bit:=LocalConjunction.andFrom ⟨0,hj⟩ flag (fun j=>P (List.ofFn (routed route values j)))
  have h₁:=route_run hj hk route flag src rad data
  have h₂:=conj_run hj hk route flag values rad P h
  have h₃:=drain_run hj hk route flag bit src dest rad data
  have h₄:TM2.step (machine hj hk route flag) (cfg (some (.done bit)) none src (fun _=>[]) rad data)=
      some (cfg none (some bit) src (fun _=>[]) rad data):=rfl
  exact ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)

end SharpSparseBases.Algorithm.Binary.LocalRoutedAtom
