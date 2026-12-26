module
public import SharpSparseBases.AlgorithmMachineDirectBinaryRankMachine
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectBinaryRank
open Turing StackLinker CountedStackCompiler ConditionalTM2

theorem stage {J Q:Type} [DecidableEq J] (e:Layout (fun _:J=>Bool) Alphabet) (tag:Q→Phase) (finish:Register→Phase)
 (M:Q→TM2.Stmt (fun _:J=>Bool) Q Register) (code:∀q,machine (tag q)=relocate e tag finish (M q))
 {n:ℕ} {q:Q} {v r:Register} {a b:J→List Bool} {s t:Store}
 (h:Ticks (TM2.step M) n ⟨some q,v,a⟩ ⟨none,r,b⟩)
 (hs:∀j,e.symbols j=Equiv.refl Bool) (ha:∀j,s (e.slot j)=a j)
 (hb:∀j,t (e.slot j)=b j) (hf:∀j,(∀k,j≠e.slot k)→s j=t j):
 Ticks (TM2.step machine) n ⟨some (tag q),v,s⟩ ⟨some (finish r),r,t⟩:=by
 have rel:Related e tag finish (⟨some q,v,a⟩:TM2.Cfg (fun _:J=>Bool) Q Register) ⟨some (tag q),v,s⟩:=by
   refine ⟨rfl,rfl,?_⟩;funext j;change List.map (e.symbols j).symm (s (e.slot j))=a j
   rw [ha,hs];simp
 obtain ⟨u,hu,p,f⟩:=halt_to_next e tag finish M machine code h rel
 have he:u=t:=by
   funext j
   by_cases h:∃k,j=e.slot k
   · obtain ⟨k,rfl⟩:=h;have H:=congrFun p k;change List.map (e.symbols k).symm (u (e.slot k))=b k at H
     rw [hs] at H
     exact (by simpa using H : u (e.slot k)=b k).trans (hb k).symm
   · exact (f j (fun k hk=>h ⟨k,hk⟩)).trans (hf j (fun k hk=>h ⟨k,hk⟩))
 rw [he] at hu
 exact hu

theorem natRun (tag:DirectFieldNat.Phase→Phase) (finish:Register→Phase)
 (code:∀q,machine (tag q)=relocate natLayout tag finish (DirectFieldNat.machine q))
 (x:ℕ) (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (v:Register):
 ∃n≤DirectFieldNat.clock x,Ticks (TM2.step machine) n
 (clean (some (tag (.field (.length true)))) v (FieldParse.wire (RawPadding.compactWord x)++tail) hs rr tr out)
 (cfg (some (finish none)) none tail (List.replicate x true) hs rr tr out):=by
 obtain ⟨n,hn,h⟩:=DirectFieldNat.encoded_nat x tail v
 refine ⟨n,hn,stage natLayout tag finish DirectFieldNat.machine code h (fun _=>rfl) ?_ ?_ ?_⟩
 · intro j;cases j with
   | field k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
 · intro j;cases j with
   | field k=>cases k <;> rfl
   | unary k=>cases k <;> rfl
 · intro j h;cases j with
   | nat k=>exact False.elim (h k rfl)
   | _=>rfl

theorem moveRun (i:Fin 3) (x:ℕ) (raw rr tr out:List Bool) (hs:Fin 3→List Bool) (he:hs i=[]):
 Ticks (TM2.step machine) (x+2)
 (cfg (some (.move i .next)) none raw (List.replicate x true) hs rr tr out)
 (clean (some (nextHead i)) none raw (Function.update hs i (List.replicate x false)) rr tr out):=by
 have h:=UnaryFalseMove.encoded (List.replicate x true) [] none
 have hf:∀j,(∀k,j≠(moveLayout i).slot k)→ owners raw (List.replicate x true) hs rr tr out j=
     owners raw [] (Function.update hs i (List.replicate x false)) rr tr out j:=by
   intro j h
   cases j with
   | nat k=>cases k with
     | unary k=>cases k with
       | count=>exact False.elim (h .source rfl)
       | _=>rfl
     | field k=>cases k <;> rfl
   | header j=>
     by_cases hj:j=i
     · subst j;exact False.elim (h .out rfl)
     · simp [owners,Function.update_of_ne hj]
   | _=>rfl
 have H:=stage (moveLayout i) (Phase.move i) (fun _=>nextHead i) UnaryFalseMove.machine (fun _=>rfl) h (fun _=>rfl)
   (s:=owners raw (List.replicate x true) hs rr tr out)
   (t:=owners raw [] (Function.update hs i (List.replicate x false)) rr tr out)
   (by intro j;cases j with | source=>rfl | out=>exact he)
   (by intro j;cases j with | source=>rfl | out=>simp [moveLayout,moveSlot,owners,UnaryFalseMove.owners]) hf
 simpa only [List.length_replicate,cfg,clean] using H

def unitClock (P:ℕ):ℕ:=4*P+20
theorem natClock_le (x P:ℕ) (h:x≤P):
 DirectFieldNat.clock x+(x+2)≤unitClock P*(FieldParse.wire (RawPadding.compactWord x)).length:=by
 let l:=(RawPadding.compactWord x).length
 have hlen:l+1≤(FieldParse.wire (RawPadding.compactWord x)).length:=by simp [FieldParse.wire,l]
 have h1:l*(3*x+7)≤unitClock P*l:=by
   rw [Nat.mul_comm (unitClock P) l]
   exact Nat.mul_le_mul_left l (by unfold unitClock;omega)
 have h2:x+8≤unitClock P:=by unfold unitClock;omega
 have h3:=Nat.mul_le_mul_left (unitClock P) hlen
 rw [Nat.mul_add,Nat.mul_one] at h3
 unfold DirectFieldNat.clock
 change l*(3*x+7)+6+(x+2)≤_
 omega

theorem headRun (i:Fin 3) (x P:ℕ) (h:x≤P) (tail:List Bool) (hs:Fin 3→List Bool) (he:hs i=[]):
 ∃n≤unitClock P*(FieldParse.wire (RawPadding.compactWord x)).length,Ticks (TM2.step machine) n
 (clean (some (.head i (.field (.length true)))) none (FieldParse.wire (RawPadding.compactWord x)++tail) hs [] [] [])
 (clean (some (nextHead i)) none tail (Function.update hs i (List.replicate x false)) [] [] []):=by
 obtain ⟨n,hn,h1⟩:=natRun (Phase.head i) (fun _=>.move i .next) (fun _=>rfl) x tail hs [] [] [] none
 have h2:=moveRun i x tail [] [] [] hs he
 exact ⟨_,(Nat.add_le_add_right hn _).trans (natClock_le x P h),ticks_join h1 h2⟩

def headerWire (N r x:ℕ):List Bool:=
 FieldParse.wire (RawPadding.compactWord N)++FieldParse.wire (RawPadding.compactWord r)++FieldParse.wire (RawPadding.compactWord x)
theorem headerRun (N r x P:ℕ) (hN:N≤P) (hr:r≤P) (hx:x≤P) (tail:List Bool):
 ∃n≤unitClock P*(headerWire N r x).length,Ticks (TM2.step machine) n
 (input (headerWire N r x++tail))
 (clean (some .row) none tail (heads N r x) [] [] []):=by
 let s0:Fin 3→List Bool:=fun _=>[]
 let s1:=Function.update s0 0 (List.replicate N false)
 let s2:=Function.update s1 1 (List.replicate r false)
 obtain ⟨n,hn,h1⟩:=headRun 0 N P hN (FieldParse.wire (RawPadding.compactWord r)++(FieldParse.wire (RawPadding.compactWord x)++tail)) s0 rfl
 obtain ⟨m,hm,h2⟩:=headRun 1 r P hr (FieldParse.wire (RawPadding.compactWord x)++tail) s1 rfl
 obtain ⟨k,hk,h3⟩:=headRun 2 x P hx tail s2 rfl
 have he:Function.update s2 2 (List.replicate x false)=heads N r x:=by funext i;fin_cases i <;> rfl
 rw [he] at h3
 have H:=ticks_join (ticks_join h1 h2) h3
 refine ⟨_,?_,by simpa [input,headerWire,List.append_assoc,s0,nextHead] using H⟩
 simp only [headerWire,List.length_append,Nat.mul_add]
 omega
end SharpSparseBases.Algorithm.Binary.DirectBinaryRank
