module
public import SharpSparseBases.AlgorithmMachineGridAtomScaleSource
public import SharpSparseBases.AlgorithmMachineGridOnlineRetire
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridScaleOnlineJoin
open Turing ConditionalTM2 StackLinker GridOnline
abbrev Bank:=GridAtomScale.Bank⊕GridOnlineRetire.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | scale (q:GridAtomScale.Phase) | fold (q:GridOnlineRetire.Phase) | done
deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def scaleLayout:Layout GridAtomScale.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def foldSlot:GridOnlineRetire.Bank→Bank
  | .inl .num=>.inl (.inl .numOut)
  | .inl .den=>.inl (.inl .denOut)
  | .inl .zero=>.inl (.inl .zero)
  | k=>.inr k
def foldLayout:Layout GridOnlineRetire.Alphabet Alphabet:=
  ⟨⟨foldSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def foldStart:GridOnlineRetire.Phase:=.run (.copy .dCopy .take)
def machine (mode:GridAtomScale.Mode) (sign:Bool):Phase→Stmt
  | .scale q=>relocate scaleLayout .scale (fun _=>.fold foldStart) (GridAtomScale.machine mode q)
  | .fold q=>relocate foldLayout .fold (fun _=>.done) (GridOnlineRetire.machine sign q)
  | .done=>.halt

def separate (a:GridAtomScale.Words) (b:GridOnlineStep.Words):Bank→List Bool
  | .inl k=>GridAtomScale.owners a k
  | .inr (.inl .num) | .inr (.inl .den) | .inr (.inl .zero)=>[]
  | .inr k=>GridOnlineStep.owners b k
def cfg (p:Option Phase) (r:Reg) (a:GridAtomScale.Words) (b:GridOnlineStep.Words):Cfg:=⟨p,r,separate a b⟩

theorem scale_run (mode:GridAtomScale.Mode) (sign:Bool) (w n den B RT:ℕ) (r:Reg) (b:GridOnlineStep.Words)
    (hn:n<2^w) (hd:den<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hp:n*GridAtomScale.coeff mode B RT false<2^w) (hq:den*GridAtomScale.coeff mode B RT true<2^w):
    ∃ t≤40*w^2+58*w+37,∃ v,
      Ticks (TM2.step (machine mode sign)) t
        (cfg (some (.scale (.copy false .take))) r (GridAtomScale.initial w n den B RT) b)
        (cfg (some (.fold foldStart)) v (GridAtomScale.output mode w n den B RT) b):=by
  obtain ⟨t,ht,v,hc⟩:=GridAtomScale.encoded mode w n den B RT r hn hd hB hRT h1 hp hq
  have hb:Related scaleLayout .scale (fun _=>.fold foldStart)
      (GridAtomScale.cfg (some (.copy false .take)) r (GridAtomScale.initial w n den B RT))
      (cfg (some (.scale (.copy false .take))) r (GridAtomScale.initial w n den B RT) b):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (GridAtomScale.owners (GridAtomScale.initial w n den B RT) k).map id=_
    simp [GridAtomScale.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run scaleLayout .scale (fun _=>.fold foldStart)
    (GridAtomScale.machine mode) (machine mode sign) (fun _=>rfl) hc hb
  have he:z=cfg (some (.fold foldStart)) v (GridAtomScale.output mode w n den B RT) b:=by
    rcases z with ⟨p,v',st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.fold foldStart) at hp;change v'=v at hv
    subst p;subst v';congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hpr k
             change (st (.inl k)).map id=GridAtomScale.owners (GridAtomScale.output mode w n den B RT) k at hh
             simpa [separate] using hh
    | inr k=>have hh:=hf (.inr k) (by intro i;simp [scaleLayout])
             cases k with
             | inl k=>cases k <;> exact hh
             | inr k=>exact hh
  exact ⟨t,ht,v,he ▸ hz⟩

def clearedScale (w B RT:ℕ):GridAtomScale.Words
  | .RT=>bits w RT | .B=>bits w B | .zero=>bits w 0 | .one=>bits w 1 | _=>[]

theorem projection {s:State} {q:Atom} (w n den B RT:ℕ) (m:GridAtomScale.Mode)
    (hn:q.num=n*GridAtomScale.coeff m B RT false)
    (hd:q.den=den*GridAtomScale.coeff m B RT true):
    project foldLayout (separate (GridAtomScale.output m w n den B RT) (GridOnlineStep.inputWords w s q))=
      GridOnlineStep.owners (GridOnlineStep.inputWords w s q):=by
  funext k
  cases k with
  | inl k=>cases k <;> simp [project,foldLayout,foldSlot,separate,GridAtomScale.owners,GridOnlineStep.owners,GridAtomScale.output,GridOnlineStep.inputWords,hn,hd]
  | inr k=>simp [project,foldLayout,foldSlot,separate,GridOnlineStep.owners]


theorem fold_projection (w B RT:ℕ) (s:State) (q:Atom):
    project foldLayout (separate (clearedScale w B RT) (GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s q)))=
      GridOnlineStep.owners (GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s q)):=by
  funext k
  cases k with
  | inl k=>cases k <;> simp [project,foldLayout,foldSlot,separate,GridAtomScale.owners,GridOnlineStep.owners,clearedScale,GridOnlineRetire.retireWords,GridOnlineStep.outputWords]
  | inr k=>simp [project,foldLayout,foldSlot,separate,GridOnlineStep.owners]

theorem fold_run (m:GridAtomScale.Mode) (w n den B RT:ℕ) (s:State) (q:Atom) (r:Reg)
    (hnum:q.num=n*GridAtomScale.coeff m B RT false)
    (hden:q.den=den*GridAtomScale.coeff m B RT true)
    (hD:s.den<2^w) (hP:s.pos<2^w) (hN:s.neg<2^w)
    (hn:q.num<2^w) (hd:q.den<2^w) (hterm:s.den*q.num<2^w)
    (hD':(step s q).den<2^w) (hP':(step s q).pos<2^w) (hN':(step s q).neg<2^w):
    ∃ t≤GridOnlineStep.price w+2*w+3,
      Ticks (TM2.step (machine m q.positive)) t
        (cfg (some (.fold foldStart)) r (GridAtomScale.output m w n den B RT) (GridOnlineStep.inputWords w s q))
        (cfg (some .done) none (clearedScale w B RT) (GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s q))):=by
  obtain ⟨t,ht,hc⟩:=GridOnlineRetire.encoded w s q r hD hP hN hn hd hterm hD' hP' hN'
  have hb:Related foldLayout .fold (fun _=>.done)
      (GridOnlineRetire.cfg (some foldStart) r (GridOnlineStep.inputWords w s q))
      (cfg (some (.fold foldStart)) r (GridAtomScale.output m w n den B RT) (GridOnlineStep.inputWords w s q)):=by
    refine ⟨rfl,rfl,?_⟩
    exact projection w n den B RT m hnum hden
  obtain ⟨z,hz,hr,hf⟩:=relocate_run foldLayout .fold (fun _=>.done)
    (GridOnlineRetire.machine q.positive) (machine m q.positive) (fun _=>rfl) hc hb
  let b:=GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s q)
  have he:z=cfg (some .done) none (clearedScale w B RT) b:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some .done at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    have H:project foldLayout (separate (clearedScale w B RT) b)=GridOnlineStep.owners b:=fold_projection w B RT s q
    have Hk (k:GridOnlineRetire.Bank):st (foldSlot k)=separate (clearedScale w B RT) b (foldSlot k):=by
      have hh:=congrFun hpr k
      change project foldLayout st k=GridOnlineStep.owners b k at hh
      rw [←H] at hh
      change (st (foldSlot k)).map id=(separate (clearedScale w B RT) b (foldSlot k)).map id at hh
      simpa using hh
    classical
    by_cases hk:∃j,k=foldSlot j
    · obtain ⟨j,rfl⟩:=hk;exact Hk j
    · have hne:∀j,k≠foldSlot j:=fun j e=>hk ⟨j,e⟩
      have h:=hf k hne
      cases k with
      | inl k=>cases k with
        | inl k=>
          cases k with
          | zero=>exact False.elim (hne (.inl .zero) rfl)
          | numOut=>exact False.elim (hne (.inl .num) rfl)
          | denOut=>exact False.elim (hne (.inl .den) rfl)
          | num=>exact h
          | den=>exact h
          | RT=>exact h
          | B=>exact h
          | one=>exact h
          | scratch=>exact h
        | inr k=>exact h
      | inr k=>cases k with
        | inl k=>
          cases k with
          | oldD=>exact False.elim (hne (.inl .oldD) rfl)
          | oldP=>exact False.elim (hne (.inl .oldP) rfl)
          | oldN=>exact False.elim (hne (.inl .oldN) rfl)
          | dCopy=>exact False.elim (hne (.inl .dCopy) rfl)
          | zM=>exact False.elim (hne (.inl .zM) rfl)
          | zD=>exact False.elim (hne (.inl .zD) rfl)
          | zOther=>exact False.elim (hne (.inl .zOther) rfl)
          | term=>exact False.elim (hne (.inl .term) rfl)
          | newD=>exact False.elim (hne (.inl .newD) rfl)
          | newP=>exact False.elim (hne (.inl .newP) rfl)
          | newN=>exact False.elim (hne (.inl .newN) rfl)
          | num=>exact h
          | den=>exact h
          | zero=>exact h
        | inr k=>exact False.elim (hne (.inr k) rfl)
  exact ⟨t,ht,he ▸ hz⟩


def atom (m:GridAtomScale.Mode) (sign:Bool) (n den B RT:ℕ):Atom:=
  ⟨sign,n*GridAtomScale.coeff m B RT false,den*GridAtomScale.coeff m B RT true⟩

theorem encoded (m:GridAtomScale.Mode) (sign:Bool) (w n den B RT:ℕ) (s:State) (r:Reg)
    (hn:n<2^w) (hd:den<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hD:s.den<2^w) (hP:s.pos<2^w) (hN:s.neg<2^w)
    (hp:(atom m sign n den B RT).num<2^w) (hq:(atom m sign n den B RT).den<2^w)
    (hterm:s.den*(atom m sign n den B RT).num<2^w)
    (hD':(step s (atom m sign n den B RT)).den<2^w)
    (hP':(step s (atom m sign n den B RT)).pos<2^w)
    (hN':(step s (atom m sign n den B RT)).neg<2^w):
    let q:=atom m sign n den B RT
    ∃ t≤40*w^2+58*w+37+GridOnlineStep.price w+2*w+4,
      Ticks (TM2.step (machine m sign)) t
        (cfg (some (.scale (.copy false .take))) r (GridAtomScale.initial w n den B RT)
          (GridOnlineStep.inputWords w s q))
        (cfg none none (clearedScale w B RT) (GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s q))):=by
  dsimp only
  let q:=atom m sign n den B RT
  obtain ⟨t,ht,v,h₁⟩:=scale_run m sign w n den B RT r (GridOnlineStep.inputWords w s q) hn hd hB hRT h1 hp hq
  obtain ⟨u,hu,h₂⟩:=fold_run m w n den B RT s q v rfl rfl hD hP hN hp hq hterm hD' hP' hN'
  let ws:=GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s q)
  have h₃:TM2.step (machine m sign) (cfg (some .done) none (clearedScale w B RT) ws)=
      some (cfg none none (clearedScale w B RT) ws):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩
end SharpSparseBases.Algorithm.Binary.GridScaleOnlineJoin
