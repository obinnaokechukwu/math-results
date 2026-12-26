module
public import SharpSparseBases.AlgorithmMachinePivotRawClass
public import SharpSparseBases.AlgorithmMachinePivotTokenFields
public import SharpSparseBases.AlgorithmMachinePivotRankMaskLoop
public import SharpSparseBases.AlgorithmMachinePivotQuotaWords
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAtomicCore
open Turing CountedStackCompiler StackLinker ConditionalTM2
open SharpSparseBases.Algorithm
inductive Bank (d:ℕ) | tokens (b:PivotTokenFields.Bank (d+4)) | eligible (b:PivotRankMask.Bank)
 | middle (b:PivotRankMaskLoop.Bank d) | quota (b:PivotQuotaWords.Bank) | cls (b:PivotRawClass.Bank (d+2))
deriving DecidableEq,Repr,Fintype
inductive Phase (d:ℕ) | tokens (p:PivotTokenFields.Phase (d+4)) | eligible (p:PivotRankMask.Phase)
 | middle (p:PivotRankMaskLoop.Phase d) | quota (p:PivotQuotaWords.Phase) | cls (p:PivotRawClass.Phase (d+2)) | done
deriving DecidableEq,Repr
abbrev Alphabet {d:ℕ} (_:Bank d):Type:=Bool
abbrev Register:=Option Bool
abbrev Store (d:ℕ):=Bank d→List Bool
abbrev Cfg (d:ℕ):=TM2.Cfg (@Alphabet d) (Phase d) Register
abbrev Stmt (d:ℕ):=TM2.Stmt (@Alphabet d) (Phase d) Register
def countIndex (d:ℕ):Fin (d+4):=(Fin.last (d+2)).castSucc
def levelIndex (d:ℕ):Fin (d+4):=Fin.last (d+3)
def axisIndex {d:ℕ} (i:Fin (d+2)):Fin (d+4):=i.castAdd 2
def pol (d:ℕ) (i:Fin (d+4)):Bool:=decide (i=levelIndex d)
def tokenLayout (d:ℕ):Layout (@PivotTokenFields.Alphabet (d+4)) (@Alphabet d):=
 ⟨⟨Bank.tokens,fun _ _ h=>Bank.tokens.inj h⟩,fun _=>Equiv.refl Bool⟩
def eligibleLayout (d:ℕ):Layout PivotRankMask.Alphabet (@Alphabet d):=
 ⟨⟨Bank.eligible,fun _ _ h=>Bank.eligible.inj h⟩,fun _=>Equiv.refl Bool⟩
def middleLayout (d:ℕ):Layout (@PivotRankMaskLoop.Alphabet d) (@Alphabet d):=
 ⟨⟨Bank.middle,fun _ _ h=>Bank.middle.inj h⟩,fun _=>Equiv.refl Bool⟩
def quotaLayout (d:ℕ):Layout PivotQuotaWords.Alphabet (@Alphabet d):=
 ⟨⟨Bank.quota,fun _ _ h=>Bank.quota.inj h⟩,fun _=>Equiv.refl Bool⟩
def levelKey (d:ℕ):Bank d:=.tokens (.field (levelIndex d) .mask)
def classSlot {d:ℕ} (b:PivotRawClass.Bank (d+2)):Bank d:=
 if b=.cls .target then levelKey d else .cls b
def classInv {d:ℕ}:Bank d→PivotRawClass.Bank (d+2)
 | .cls b=>b | _=>.cls .target
theorem class_inj (d:ℕ):Function.Injective (@classSlot d):=by
 apply Function.LeftInverse.injective (g:=classInv)
 intro b;by_cases h:b=.cls .target
 · subst b;rfl
 · simp [classSlot,classInv,h]
def classLayout (d:ℕ):Layout (@PivotRawClass.Alphabet (d+2)) (@Alphabet d):=
 ⟨⟨classSlot,class_inj d⟩,fun _=>Equiv.refl Bool⟩
def machine {d:ℕ}:Phase d→Stmt d
 | .tokens p=>relocate (tokenLayout d) Phase.tokens (fun _=>.eligible .low) (PivotTokenFields.machine (pol d) p)
 | .eligible p=>relocate (eligibleLayout d) Phase.eligible (fun _=>.middle (PivotRankMaskLoop.phaseAt d d)) (PivotRankMask.machine true p)
 | .middle p=>relocate (middleLayout d) Phase.middle (fun _=>.quota (.copy (.read false))) (PivotRankMaskLoop.machine (fun _=>false) p)
 | .quota p=>relocate (quotaLayout d) Phase.quota (fun _=>.cls (.cls (.prep (.copy (.read true))))) (PivotQuotaWords.machine p)
 | .cls p=>relocate (classLayout d) Phase.cls (fun _=>.done) (PivotRawClass.machine p)
 | .done=>.load (fun _=>none) .halt
def cfg {d:ℕ} (p:Option (Phase d)) (v:Register) (s:Store d):Cfg d:=⟨p,v,s⟩
def owners {d:ℕ} (tokens:PivotTokenFields.Bank (d+4)→List Bool) (eligible:PivotRankMask.Bank→List Bool)
 (middle:PivotRankMaskLoop.Bank d→List Bool) (quota:PivotQuotaWords.Bank→List Bool)
 (cls:PivotRawClass.Bank (d+2)→List Bool):Store d
 | .tokens j=>tokens j | .eligible j=>eligible j | .middle j=>middle j | .quota j=>quota j
 | .cls j=>if j=.cls .target then [] else cls j
theorem stack_calls {d:ℕ} (p:Phase d):stackCalls (machine p)≤4:=by
 cases p with
 | tokens p=>rw [machine,relocate_calls];exact PivotTokenFields.stack_calls _ p
 | eligible p=>rw [machine,relocate_calls];exact (PivotRankMask.stack_calls _ p).trans (by decide)
 | middle p=>rw [machine,relocate_calls];exact (PivotRankMaskLoop.stack_calls _ p).trans (by decide)
 | quota p=>rw [machine,relocate_calls];exact (PivotQuotaWords.stack_calls p).trans (by decide)
 | cls p=>rw [machine,relocate_calls];exact PivotRawClass.stack_calls p
 | done=>simp [machine,stackCalls]
theorem childRun {d:ℕ} {J P:Type} [DecidableEq J] (e:Layout (fun _:J=>Bool) (@Alphabet d))
 (tag:P→Phase d) (finish:Register→Phase d) (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
 (code:∀p,machine (tag p)=relocate e tag finish (child p))
 {n:ℕ} {p:P} {q r:Register} {a b:J→List Bool} {s:Store d}
 (h:Ticks (TM2.step child) n ⟨some p,q,a⟩ ⟨none,r,b⟩)
 (hsym:∀j,e.symbols j=Equiv.refl Bool)
 (ha:∀j,s (e.slot j)=a j):
 ∃u,Ticks (TM2.step machine) n (cfg (some (tag p)) q s) (cfg (some (finish r)) r u) ∧
    (∀j,u (e.slot j)=b j) ∧ (∀j,(∀k,j≠e.slot k)→u j=s j):=by
 have hrel:Related e tag finish (⟨some p,q,a⟩:TM2.Cfg (fun _:J=>Bool) P Register) (cfg (some (tag p)) q s):=by
   refine ⟨rfl,rfl,?_⟩
   -- All child alphabet maps here are identity, but generic equivalences
   -- need an explicit preservation hypothesis. 
   funext j
   change (s (e.slot j)).map (e.symbols j).symm=a j
   rw [ha,hsym];simp
 obtain ⟨u,hu,hp,hf⟩:=halt_to_next e tag finish child machine code h hrel
 refine ⟨u,hu,?_,hf⟩
 intro j;have H:=congrFun hp j
 change List.map (e.symbols j).symm _=_ at H
 rw [hsym] at H;simpa using H


open LocalOdometer (initialState capacity)
def init {d:ℕ} (tokenSrc:Fin (d+4)→List Bool) (p R s w v:ℕ)
 (lo hi:Fin d→ℕ) (r:Fin (d+2)→ℕ) (req:List Recount.Request) (res:List Bool):Store d:=
 owners (PivotTokenFields.owners (pol d) tokenSrc 0)
   (PivotRankMask.cfg (some .low) none (List.replicate p false) (List.replicate (R-1) false) [] []).stk
   (PivotRankMaskLoop.cfg (some (PivotRankMaskLoop.phaseAt d d)) none (fun i=>List.replicate (lo i) false) (fun i=>List.replicate (lo i+hi i) false) []).stk
   (PivotQuotaWords.owners (List.replicate s true) [] (bits w 0) (bits w 0))
   (PivotRawClass.owners r w v req res)
set_option maxHeartbeats 2000000 in
theorem encoded {d:ℕ} (tokenSrc:Fin (d+4)→List Bool) (p R s w v U:ℕ)
 (lo hi:Fin d→ℕ) (r:Fin (d+2)→ℕ) (req:List Recount.Request) (res:List Bool)
 (hlv:(tokenSrc (levelIndex d)).length=v) (hp:p<R) (hs:0<s) (hsw:s<2^w)
 (hr:∀i,0<r i) (hU:∀i,r i≤U) (hw:0<w) (hc:res.length<2^w)
 (ha:∀q∈req,∀c∈q,∀i∈c,i<(List.ofFn r).sum) (hres:req.length=res.length):
 ∃t≤PivotTokenFields.cost tokenSrc 0+1+(2*(R-1)+5)+(PivotRankMaskLoop.cost lo hi d+1)+
    (3*s+10+2*s*(2*w+3))+
    (ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1+
    ClassDense.clock (d+2) U (List.ofFn r).sum (capacity (initialState r)) w v req res+1+
    2*(Recount.recountWire req).length+req.length+5)+1,
 ∃out:Cfg d,Ticks (TM2.step machine) t
   (cfg (some (.tokens (PivotTokenFields.phaseAt (d+4) 0))) none (init tokenSrc p R s w v lo hi r req res)) out ∧
 out.l=none ∧ out.var=none ∧
 (∀i,out.stk (.tokens (.field i .input))=tokenSrc i) ∧
 (∀i,out.stk (.tokens (.field i .mask))=List.replicate (tokenSrc i).length (pol d i)) ∧
 (∀i,out.stk (.tokens (.field i .radix))=List.replicate ((tokenSrc i).length-1) false) ∧
 out.stk (.eligible .out)=PivotRankMask.word true p (R-p-1) ∧
 out.stk (.middle .out)=(List.ofFn fun i=>PivotRankMask.word false (lo i) (hi i)).flatten ∧
 out.stk (.quota (.convert false .word))=bits w s ∧
 out.stk (.quota (.convert true .word))=bits w (s-1) ∧
 out.stk (.cls (PivotRawClass.denseKey (d+2)))=ClassDense.denseTable r res req v ∧
 out.stk (.cls .restricted)=Recount.recountWire (PivotRestrictRequests.restrict req res):=by
 let start:=init tokenSrc p R s w v lo hi r req res
 have h1:=PivotTokenFields.encoded (pol d) tokenSrc
 have hrel1:∀j,start ((tokenLayout d).slot j)=(PivotTokenFields.cfg (some (PivotTokenFields.phaseAt (d+4) 0)) (pol d) tokenSrc 0).stk j:=fun _=>rfl
 obtain ⟨a1,r1,p1,f1⟩:=childRun (tokenLayout d) Phase.tokens (fun _=>.eligible .low) (PivotTokenFields.machine (pol d)) (fun _=>rfl) h1 (fun _=>rfl) hrel1
 have h2:=PivotRankMask.encoded true p (R-p-1) [] none
 have hcap:p+(R-p-1)=R-1:=by omega
 rw [hcap] at h2
 have hrel2:∀j,a1 ((eligibleLayout d).slot j)=(PivotRankMask.cfg (some .low) none (List.replicate p false) (List.replicate (R-1) false) [] []).stk j:=by
   intro j;exact f1 _ (by intro k e;cases e)
 obtain ⟨a2,r2,p2,f2⟩:=childRun (eligibleLayout d) Phase.eligible (fun _=>.middle (PivotRankMaskLoop.phaseAt d d)) (PivotRankMask.machine true) (fun _=>rfl) h2 (fun _=>rfl) hrel2
 have h3:=PivotRankMaskLoop.encoded (fun _=>false) lo hi []
 have hrel3:∀j,a2 ((middleLayout d).slot j)=(PivotRankMaskLoop.cfg (some (PivotRankMaskLoop.phaseAt d d)) none (fun i=>List.replicate (lo i) false) (fun i=>List.replicate (lo i+hi i) false) []).stk j:=by
   intro j;exact (f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k e;cases e))
 obtain ⟨a3,r3,p3,f3⟩:=childRun (middleLayout d) Phase.middle (fun _=>.quota (.copy (.read false))) (PivotRankMaskLoop.machine (fun _=>false)) (fun _=>rfl) h3 (fun _=>rfl) hrel3
 obtain ⟨n4,hn4,h4⟩:=PivotQuotaWords.encoded_words w s hs hsw
 have hrel4:∀j,a3 ((quotaLayout d).slot j)=(PivotQuotaWords.cfg (some (.copy (.read false))) none (List.replicate s true) [] (bits w 0) (bits w 0)).stk j:=by
   intro j;exact (f3 _ (by intro k e;cases e)).trans ((f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k e;cases e)))
 obtain ⟨a4,r4,p4,f4⟩:=childRun (quotaLayout d) Phase.quota (fun _=>.cls (.cls (.prep (.copy (.read true))))) PivotQuotaWords.machine (fun _=>rfl) h4 (fun _=>rfl) hrel4
 obtain ⟨n5,hn5,o5,h5,hh5,hv5,hdata,hinc,haxes,hrads,htarget⟩:=PivotRawClass.encoded r hr U w v hU (by omega) req res ha hres hw hc
 have hTok (j:PivotTokenFields.Bank (d+4)):a4 (.tokens j)=PivotTokenFields.owners (pol d) tokenSrc (d+4) j:=by
   exact (f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k e;cases e)).trans ((f2 _ (by intro k e;cases e)).trans (p1 j)))
 have hrel5:∀j,a4 ((classLayout d).slot j)=(PivotRawClass.input r w v req res).stk j:=by
   intro j
   by_cases hj:j=.cls .target
   · subst j
     change a4 (levelKey d)=LevelMatch.tok v
     rw [show levelKey d=.tokens (.field (levelIndex d) .mask) from rfl,hTok]
     have hlt:(levelIndex d).val<d+4:=(levelIndex d).isLt
     simp [PivotTokenFields.owners,InitialMaskField.owners,LevelMatch.tok,hlv,pol,hlt]
   · change a4 (classSlot j)=PivotRawClass.owners r w v req res j
     have he:classSlot j=.cls j:=by simp [classSlot,hj]
     rw [he]
     have H: a4 (.cls j)=start (.cls j):=(f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k e;cases e)).trans ((f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k e;cases e))))
     simpa [start,init,owners,hj] using H
 rcases o5 with ⟨q5,v5,s5⟩
 change q5=none at hh5;change v5=none at hv5;subst q5;subst v5
 obtain ⟨a5,r5,p5,f5⟩:=childRun (classLayout d) Phase.cls (fun _=>.done) PivotRawClass.machine (fun _=>rfl) h5 (fun _=>rfl) hrel5
 have h6:TM2.step machine (cfg (some .done) none a5)=some (cfg none none a5):=rfl
 have hFrame (j:Bank d) (hj:∀k,j≠(classLayout d).slot k):a5 j=a4 j:=f5 j hj
 have hUnrel (j:Bank d) (h1:j≠levelKey d) (h2:∀k,j≠.cls k):∀k,j≠(classLayout d).slot k:=by
   intro k;change j≠classSlot k
   by_cases hk:k=.cls .target <;> simp [classSlot,hk,h1,h2]
 have hToken (i:Fin (d+4)) (j:InitialMaskField.Bank) (h:(Bank.tokens (.field i j):Bank d)≠levelKey d):
   a5 (.tokens (.field i j))=PivotTokenFields.owners (pol d) tokenSrc (d+4) (.field i j):=
   (hFrame _ (hUnrel _ h (by intro k e;cases e))).trans (hTok _)
 refine ⟨_,by omega,_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join r1 r2) r3) r4) r5) (ticks_one h6),rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro i
   change a5 (.tokens (.field i .input))=tokenSrc i
   rw [hToken i .input (by simp [levelKey])]
   rfl
 · intro i
   change a5 (.tokens (.field i .mask))=List.replicate (tokenSrc i).length (pol d i)
   by_cases hi:i=levelIndex d
   · subst i
     have H:=p5 (.cls .target)
     change a5 (levelKey d)=s5 (.cls .target) at H
     change s5 (.cls .target)=LevelMatch.tok v at htarget
     simpa [levelKey,LevelMatch.tok,hlv,pol] using H.trans htarget
   · rw [hToken i .mask (by simp [levelKey,hi])]
     simp [PivotTokenFields.owners,InitialMaskField.owners,i.isLt]
 · intro i
   change a5 (.tokens (.field i .radix))=List.replicate ((tokenSrc i).length-1) false
   rw [hToken i .radix (by simp [levelKey])]
   simp [PivotTokenFields.owners,InitialMaskField.owners,i.isLt]
 · exact (hFrame _ (hUnrel _ (by intro e;cases e) (by intro k e;cases e))).trans ((f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k e;cases e)).trans (by have H:=p2 .out;change a2 (.eligible .out)=_ at H;simpa using H)))
 · exact (hFrame _ (hUnrel _ (by intro e;cases e) (by intro k e;cases e))).trans ((f4 _ (by intro k e;cases e)).trans (by have H:=p3 .out;change a3 (.middle .out)=_ at H;simpa [PivotRankMaskLoop.owners] using H))
 · exact (hFrame _ (hUnrel _ (by intro e;cases e) (by intro k e;cases e))).trans (by have H:=p4 (.convert false .word);change a4 (.quota (.convert false .word))=_ at H;simpa [PivotQuotaWords.owners,UnaryBinary.owners,PivotMissEval.rawWords] using H)
 · exact (hFrame _ (hUnrel _ (by intro e;cases e) (by intro k e;cases e))).trans (by have H:=p4 (.convert true .word);change a4 (.quota (.convert true .word))=_ at H;simpa [PivotQuotaWords.owners,UnaryBinary.owners,PivotMissEval.rawWords] using H)
 · exact (p5 (PivotRawClass.denseKey (d+2))).trans hdata
 · exact (p5 .restricted).trans hinc
end SharpSparseBases.Algorithm.Binary.PivotAtomicCore
