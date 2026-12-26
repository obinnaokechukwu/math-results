module
public import SharpSparseBases.AlgorithmMachineGridScaledAcc
public import SharpSparseBases.AlgorithmMachineFieldParse
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridScoreLoop
open Turing CountedStackCompiler StackLinker ConditionalTM2
abbrev Flags:=Bool×Bool
def bankFlag (f:Flags) (sign:Bool):Bool:=if sign then f.1 else f.2
def toggle (f:Flags) (sign:Bool):Flags:=if sign then (!f.1,f.2) else (f.1,!f.2)
inductive Extra | queue | count | rev | running (sign parity:Bool)
deriving DecidableEq,Fintype,Repr
abbrev Bank:=GridScaledAcc.Bank⊕Extra
inductive Phase
  | head (f:Flags) | sign (f:Flags)
  | parse (f:Flags) (s factors:Bool) (q:FieldParse.Phase)
  | accumulate (f:Flags) (s:Bool) (q:GridScaledAcc.Phase)
  | done (f:Flags) | error
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg

def parseSlot (factors:Bool):FieldParse.Bank→Bank
  | .stream=>.inr .queue | .count=>.inr .count | .rev=>.inr .rev
  | .out=>if factors then .inl (.inl MultiplierProduct.stream) else .inl (.inr .num)
def parseLayout (factors:Bool):Layout FieldParse.Alphabet Alphabet where
  slot:=⟨parseSlot factors,by intro k l h;cases factors <;> cases k <;> cases l <;> simp_all [parseSlot]⟩
  symbols:=fun _=>Equiv.refl Bool

def accSlot (f:Flags) (s:Bool):GridScaledAcc.Bank→Bank
  | .inr .old=>.inr (.running s (bankFlag f s))
  | .inr .new=>.inr (.running s (!(bankFlag f s)))
  | k=>.inl k

def accLayout (f:Flags) (s:Bool):Layout GridScaledAcc.Alphabet Alphabet where
  slot:=⟨accSlot f s,by
    intro k l h
    cases k with
    | inl k=>
      cases l with
      | inl l=>simpa [accSlot] using h
      | inr l=>cases l <;> simp_all [accSlot]
    | inr k=>
      cases l with
      | inl l=>cases k <;> simp_all [accSlot]
      | inr l=>cases k <;> cases l <;> cases s <;> cases f <;> simp_all [accSlot,bankFlag]⟩
  symbols:=fun _=>Equiv.refl Bool

def go (q:Phase):Stmt:=.goto fun _=>q

def machine:Phase→Stmt
  | .head f=>.pop (.inr .queue) (fun _ x=>x) (.goto fun | some true=>.sign f | some false=>.done f | none=>.error)
  | .sign f=>.pop (.inr .queue) (fun _ x=>x) (.goto fun | some s=>.parse f s false (.length false) | none=>.error)
  | .parse f s b q=>relocate (parseLayout b) (.parse f s b)
      (fun _=>if b then .accumulate f s (.rev .move) else .parse f s true (.length false)) (FieldParse.machine q)
  | .accumulate f s q=>relocate (accLayout f s) (.accumulate f s) (fun _=>.head (toggle f s)) (GridScaledAcc.machine q)
  | .done _=>.halt
  | .error=>.halt

def runWord (w p n:ℕ) (f:Flags) (s parity:Bool):List Bool:=
  if parity=bankFlag f s then bits w (if s then p else n) else []

def owners (w p n:ℕ) (f:Flags) (queue num factors:List Bool):Bank→List Bool
  | .inl (.inr .num)=>num
  | .inl (.inl k)=>MultiplierProduct.owners [] [] [] factors [] k
  | .inl _=>[]
  | .inr .queue=>queue
  | .inr (.running s b)=>runWord w p n f s b
  | .inr _=>[]

def cfg (q:Option Phase) (r:Reg) (w p n:ℕ) (f:Flags) (queue num factors:List Bool):Cfg:=
  ⟨q,r,owners w p n f queue num factors⟩

structure Term where
  pos:Bool
  num:ℕ
  factors:List ℕ
deriving Repr
def wire (w:ℕ) (t:Term):List Bool:=
  true::t.pos::(FieldParse.wire (bits w t.num)++FieldParse.wire (MultiplierProduct.wire w t.factors))

def stream (w:ℕ) (ts:List Term):List Bool:=ts.flatMap (wire w)++[false]

theorem parse_num {w p n:ℕ} (f:Flags) (t:Term) (tail:List Bool) (v:Reg):
    Ticks (TM2.step machine) (4*w+4)
      (cfg (some (.parse f t.pos false (.length false))) v w p n f
        (FieldParse.wire (bits w t.num)++FieldParse.wire (MultiplierProduct.wire w t.factors)++tail) [] [])
      (cfg (some (.parse f t.pos true (.length false))) none w p n f
        (FieldParse.wire (MultiplierProduct.wire w t.factors)++tail) (bits w t.num) []) := by
  have hc:=FieldParse.encoded_forward_field (bits w t.num) (FieldParse.wire (MultiplierProduct.wire w t.factors)++tail) v
  simp only [bits_length] at hc
  have hb:Related (parseLayout false) (.parse f t.pos false) (fun _=>.parse f t.pos true (.length false))
      (FieldParse.cfg (some (.length false)) v (FieldParse.wire (bits w t.num)++(FieldParse.wire (MultiplierProduct.wire w t.factors)++tail)) [] [] [])
      (cfg (some (.parse f t.pos false (.length false))) v w p n f
        (FieldParse.wire (bits w t.num)++FieldParse.wire (MultiplierProduct.wire w t.factors)++tail) [] []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,parseLayout,parseSlot,cfg,owners,FieldParse.cfg,FieldParse.owners,List.append_assoc]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (parseLayout false) (.parse f t.pos false) (fun _=>.parse f t.pos true (.length false))
      FieldParse.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.parse f t.pos true (.length false))) none w p n f
        (FieldParse.wire (MultiplierProduct.wire w t.factors)++tail) (bits w t.num) []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.parse f t.pos true (.length false)) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    have hs (c:FieldParse.Bank):st (parseSlot false c)=FieldParse.owners
        (FieldParse.wire (MultiplierProduct.wire w t.factors)++tail) [] [] (bits w t.num) c:=by
      have hh:=congrFun hproj c
      simp [project,parseLayout,FieldParse.cfg] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | queue=>exact hs .stream
      | count=>exact hs .count
      | rev=>exact hs .rev
      | running s b=>exact hf (.inr (.running s b)) (by intro c;cases c <;> simp [parseLayout,parseSlot])
    | inl k=>
      by_cases hk:k=.inr .num
      · subst k;exact hs .out
      · have hh:=hf (.inl k) (by intro c;cases c <;> simp [parseLayout,parseSlot,hk])
        cases k with
        | inl k=>exact hh
        | inr k=>cases k <;> first | exact hh | exact False.elim (hk rfl)
  exact he ▸ hz

theorem parse_factors {w p n:ℕ} (f:Flags) (t:Term) (tail:List Bool):
    Ticks (TM2.step machine) (4*(MultiplierProduct.wire w t.factors).length+4)
      (cfg (some (.parse f t.pos true (.length false))) none w p n f
        (FieldParse.wire (MultiplierProduct.wire w t.factors)++tail) (bits w t.num) [])
      (cfg (some (.accumulate f t.pos (.rev .move))) none w p n f
        tail (bits w t.num) (MultiplierProduct.wire w t.factors)) := by
  have hc:=FieldParse.encoded_forward_field (MultiplierProduct.wire w t.factors) tail none
  have hb:Related (parseLayout true) (.parse f t.pos true) (fun _=>.accumulate f t.pos (.rev .move))
      (FieldParse.cfg (some (.length false)) none (FieldParse.wire (MultiplierProduct.wire w t.factors)++tail) [] [] [])
      (cfg (some (.parse f t.pos true (.length false))) none w p n f
        (FieldParse.wire (MultiplierProduct.wire w t.factors)++tail) (bits w t.num) []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,parseLayout,parseSlot,cfg,owners,FieldParse.cfg,FieldParse.owners,MultiplierProduct.stream,MultiplierProduct.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (parseLayout true) (.parse f t.pos true) (fun _=>.accumulate f t.pos (.rev .move))
      FieldParse.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.accumulate f t.pos (.rev .move))) none w p n f
        tail (bits w t.num) (MultiplierProduct.wire w t.factors):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.accumulate f t.pos (.rev .move)) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    have hs (c:FieldParse.Bank):st (parseSlot true c)=FieldParse.owners tail [] [] (MultiplierProduct.wire w t.factors) c:=by
      have hh:=congrFun hproj c
      simp [project,parseLayout,FieldParse.cfg] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | queue=>exact hs .stream
      | count=>exact hs .count
      | rev=>exact hs .rev
      | running s b=>exact hf (.inr (.running s b)) (by intro c;cases c <;> simp [parseLayout,parseSlot])
    | inl k=>
      by_cases hk:k=.inl MultiplierProduct.stream
      · subst k;exact hs .out
      · have hh:=hf (.inl k) (by intro c;cases c <;> simp [parseLayout,parseSlot,hk])
        cases k with
        | inr k=>cases k <;> simpa [cfg,owners,GridScaledAcc.owners] using hh
        | inl k=>
          cases k with
          | inl k=>cases k <;> exact hh
          | inr b=>cases b <;> first | exact hh | exact False.elim (hk rfl)
  exact he ▸ hz

def newPos (p:ℕ) (t:Term):ℕ:=if t.pos then t.num*t.factors.prod+p else p
def newNeg (n:ℕ) (t:Term):ℕ:=if t.pos then n else t.num*t.factors.prod+n

theorem acc_run {w p n:ℕ} (f:Flags) (t:Term) (tail:List Bool)
    (hx:t.num<2^w) (hy:∀y∈t.factors,0<y ∧ y<2^w)
    (h:t.num*t.factors.prod+(if t.pos then p else n)<2^w):
    ∃ u≤t.factors.length*(20*w^2+21*w+9)+11*w+13,∃ v,
      Ticks (TM2.step machine) u
        (cfg (some (.accumulate f t.pos (.rev .move))) none w p n f
          tail (bits w t.num) (MultiplierProduct.wire w t.factors))
        (cfg (some (.head (toggle f t.pos))) v w (newPos p t) (newNeg n t)
          (toggle f t.pos) tail [] []) := by
  obtain ⟨u,hu,v,hc⟩:=GridScaledAcc.encoded_scaled_add w t.num (if t.pos then p else n) t.factors hx hy h
  have hb:Related (accLayout f t.pos) (.accumulate f t.pos) (fun _=>.head (toggle f t.pos))
      (GridScaledAcc.cfg (some (.rev .move)) none
        (MultiplierProduct.owners [] [] [] (MultiplierProduct.wire w t.factors) []) (bits w t.num)
        (bits w (if t.pos then p else n)) [])
      (cfg (some (.accumulate f t.pos (.rev .move))) none w p n f tail
        (bits w t.num) (MultiplierProduct.wire w t.factors)):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | inl k=>simp [project,accLayout,accSlot,cfg,owners,GridScaledAcc.cfg,GridScaledAcc.owners]
    | inr k=>cases k <;> cases f <;> cases t with | mk s x ys=>cases s <;> simp [project,accLayout,accSlot,cfg,owners,GridScaledAcc.cfg,GridScaledAcc.owners,runWord,bankFlag]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (accLayout f t.pos) (.accumulate f t.pos) (fun _=>.head (toggle f t.pos))
    GridScaledAcc.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.head (toggle f t.pos))) v w (newPos p t) (newNeg n t)
      (toggle f t.pos) tail [] []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.head (toggle f t.pos)) at hq
    change r=v at hr
    subst q;subst r
    congr 1
    funext k
    have hs (c:GridScaledAcc.Bank):st (accSlot f t.pos c)=GridScaledAcc.owners
        (MultiplierProduct.owners [] [] [] [] []) [] [] (bits w (t.num*t.factors.prod+(if t.pos then p else n))) c:=by
      have hh:=congrFun hproj c
      simp [project,accLayout,GridScaledAcc.cfg] at hh
      exact hh
    cases k with
    | inl k=>
      cases k with
      | inl k=>exact hs (.inl k)
      | inr k=>
        cases k with
        | old=>have hh:=hf (.inl (.inr .old)) (by intro c;cases c <;> simp [accLayout,accSlot]; rename_i c;cases c <;> simp); exact hh
        | new=>have hh:=hf (.inl (.inr .new)) (by intro c;cases c <;> simp [accLayout,accSlot]; rename_i c;cases c <;> simp); exact hh
        | num=>exact hs (.inr .num)
        | work=>exact hs (.inr .work)
        | packet=>exact hs (.inr .packet)
        | scratch=>exact hs (.inr .scratch)
    | inr k=>
      cases k with
      | queue=>exact hf (.inr .queue) (by intro c;cases c <;> simp [accLayout,accSlot]; rename_i c;cases c <;> simp)
      | count=>exact hf (.inr .count) (by intro c;cases c <;> simp [accLayout,accSlot]; rename_i c;cases c <;> simp)
      | rev=>exact hf (.inr .rev) (by intro c;cases c <;> simp [accLayout,accSlot]; rename_i c;cases c <;> simp)
      | running s b=>
        by_cases hsign:s=t.pos
        · subst s
          by_cases hp:b=bankFlag f t.pos
          · subst b
            have hh:=hs (.inr .old)
            cases f;cases t with | mk s x ys=>cases s <;> simpa [cfg,owners,runWord,accSlot,bankFlag,toggle,newPos,newNeg,GridScaledAcc.owners] using hh
          · have hb':b= !(bankFlag f t.pos):=by cases b <;> cases hq:bankFlag f t.pos <;> simp [hq] at hp ⊢
            subst b
            have hh:=hs (.inr .new)
            cases f;cases t with | mk s x ys=>cases s <;> simpa [cfg,owners,runWord,accSlot,bankFlag,toggle,newPos,newNeg,GridScaledAcc.owners] using hh
        · have hh:=hf (.inr (.running s b)) (by intro c;cases c <;> simp [accLayout,accSlot]; rename_i c; cases c <;> simp [hsign])
          change st (.inr (.running s b)) = runWord w p n f s b at hh
          rw [hh]
          change runWord w p n f s b = runWord w (newPos p t) (newNeg n t) (toggle f t.pos) s b
          cases s <;> cases hsg:t.pos <;> simp [runWord,bankFlag,toggle,newPos,newNeg,hsg] at hsign ⊢
  exact ⟨u,hu,v,he ▸ hz⟩

def termPrice (w:ℕ) (t:Term):ℕ:=
  2+(4*w+4)+(4*(MultiplierProduct.wire w t.factors).length+4)+
  (t.factors.length*(20*w^2+21*w+9)+11*w+13)

theorem queue_update (w p n:ℕ) (f:Flags) (q r a b:List Bool):
    Function.update (owners w p n f q a b) (.inr .queue) r=owners w p n f r a b := by
  funext k
  cases k with
  | inl k=>cases k with
    | inl k=>simp [Function.update,owners]
    | inr k=>cases k <;> simp [Function.update,owners]
  | inr k=>cases k <;> simp [Function.update,owners]

theorem term_run {w p n:ℕ} (f:Flags) (t:Term) (tail:List Bool) (v:Reg)
    (hx:t.num<2^w) (hy:∀y∈t.factors,0<y ∧ y<2^w)
    (h:t.num*t.factors.prod+(if t.pos then p else n)<2^w):
    ∃ u≤termPrice w t,∃ v',
      Ticks (TM2.step machine) u
        (cfg (some (.head f)) v w p n f (wire w t++tail) [] [])
        (cfg (some (.head (toggle f t.pos))) v' w (newPos p t) (newNeg n t)
          (toggle f t.pos) tail [] []) := by
  let rest:=FieldParse.wire (bits w t.num)++FieldParse.wire (MultiplierProduct.wire w t.factors)++tail
  have h₁:TM2.step machine (cfg (some (.head f)) v w p n f (wire w t++tail) [] [])=
    some (cfg (some (.sign f)) (some true) w p n f (t.pos::rest) [] []):=by
      simp [machine,cfg,owners,wire,rest,List.append_assoc,TM2.step,TM2.stepAux,queue_update]
  have h₂:TM2.step machine (cfg (some (.sign f)) (some true) w p n f (t.pos::rest) [] [])=
    some (cfg (some (.parse f t.pos false (.length false))) (some t.pos) w p n f rest [] []):=by
      cases hp:t.pos <;> simp [machine,cfg,owners,TM2.step,TM2.stepAux,queue_update]
  have h₃:=parse_num (w:=w) (p:=p) (n:=n) f t tail (some t.pos)
  have h₄:=parse_factors (w:=w) (p:=p) (n:=n) f t tail
  obtain ⟨u,hu,v',h₅⟩:=acc_run f t tail hx hy h
  refine ⟨_, ?_,v',ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) h₃) h₄) h₅⟩
  unfold termPrice
  omega

def finalFlags : Flags→List Term→Flags
  | f,[]=>f
  | f,t::ts=>finalFlags (toggle f t.pos) ts
def totalPos : ℕ→List Term→ℕ
  | p,[]=>p
  | p,t::ts=>totalPos (newPos p t) ts
def totalNeg : ℕ→List Term→ℕ
  | n,[]=>n
  | n,t::ts=>totalNeg (newNeg n t) ts
def valid (w:ℕ) : ℕ→ℕ→List Term→Prop
  | _,_,[]=>True
  | p,n,t::ts=>t.num<2^w ∧ (∀y∈t.factors,0<y ∧ y<2^w) ∧
    t.num*t.factors.prod+(if t.pos then p else n)<2^w ∧
    valid w (newPos p t) (newNeg n t) ts
def price (w:ℕ) (ts:List Term):ℕ:=(ts.map (termPrice w)).sum+2

theorem encoded_terms (w p n:ℕ) (f:Flags) (ts:List Term) (v:Reg)
    (hv:valid w p n ts):
    ∃ u≤price w ts,∃ v',
      Ticks (TM2.step machine) u (cfg (some (.head f)) v w p n f (stream w ts) [] [])
        (cfg none v' w (totalPos p ts) (totalNeg n ts) (finalFlags f ts) [] [] []) := by
  induction ts generalizing p n f v with
  | nil=>
    have h₁:TM2.step machine (cfg (some (.head f)) v w p n f [false] [] [])=
      some (cfg (some (.done f)) (some false) w p n f [] [] []):=by
        simp [machine,cfg,owners,TM2.step,TM2.stepAux,queue_update]
    have h₂:TM2.step machine (cfg (some (.done f)) (some false) w p n f [] [] [])=
      some (cfg none (some false) w p n f [] [] []):=rfl
    exact ⟨2,by simp [price],_,ticks_join (ticks_one h₁) (ticks_one h₂)⟩
  | cons t ts ih=>
    obtain ⟨hx,hy,h,hrest⟩:=hv
    obtain ⟨u,hu,v',h₁⟩:=term_run f t (stream w ts) v hx hy h
    obtain ⟨q,hq,v'',h₂⟩:=ih (newPos p t) (newNeg n t) (toggle f t.pos) v' hrest
    refine ⟨u+q,?_,v'',?_⟩
    · simp [price] at hq ⊢; omega
    · simpa [stream,List.append_assoc,totalPos,totalNeg,finalFlags] using ticks_join h₁ h₂

end SharpSparseBases.Algorithm.Binary.GridScoreLoop
