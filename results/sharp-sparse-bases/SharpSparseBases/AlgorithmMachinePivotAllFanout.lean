module
public import SharpSparseBases.AlgorithmMachineFiniteFanout
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAllFanout
open Turing StackLinker CountedStackCompiler ConditionalTM2
variable {B S:Type} [Fintype B] [DecidableEq B] [Fintype S] [Nonempty B]
noncomputable def destIndex (B:Type) [Fintype B]:Fin (Fintype.card B)≃B:=(Fintype.equivFin B).symm
noncomputable def sourceIndex (S:Type) [Fintype S]:S≃Fin (Fintype.card S):=Fintype.equivFin S
noncomputable def routeIndex (route:B→S):Fin (Fintype.card B)→Fin (Fintype.card S):=
 fun j=>sourceIndex S (route (destIndex B j))
noncomputable def wordsIndex (src:S→List Bool):Fin (Fintype.card S)→List Bool:=fun i=>src ((sourceIndex S).symm i)
noncomputable def machine (route:B→S):FiniteFanout.Phase (Fintype.card B)→FiniteFanout.Stmt B (Fintype.card S) (Fintype.card B):=
 FiniteFanout.machine (destIndex B) (destIndex B).injective (routeIndex route)
noncomputable def price (route:B→S) (src:S→List Bool):ℕ:=
 LocalRouteCopy.priceFrom (routeIndex route) ⟨0,Fintype.card_pos⟩ (wordsIndex src)+1
theorem encoded (route:B→S) (src:S→List Bool):
 Ticks (TM2.step (machine route)) (price route src)
 (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase (Fintype.card B)))) none (fun _=>[]) (wordsIndex src))
 (FiniteFanout.cfg none none (fun j=>src (route j)) (wordsIndex src)):=by
 obtain ⟨z,hz,hl,hv,hDest,_,hSrc,hWork⟩:=FiniteFanout.encoded_active (destIndex B) (destIndex B).injective
   (routeIndex route) (fun _=>[]) (wordsIndex src) Fintype.card_pos (fun _=>rfl)
 have he:z=FiniteFanout.cfg (some .done) none (fun j=>src (route j)) (wordsIndex src):=by
   rcases z with ⟨q,v,s⟩
   change q=some .done at hl;change v=none at hv;subst q;subst v
   congr 1;funext j
   cases j with
   | child j=>obtain ⟨i,rfl⟩:=(destIndex B).surjective j
              simpa [FiniteFanout.cfg,FiniteFanout.owners,wordsIndex,routeIndex] using hDest i
   | source i=>exact hSrc i
   | work=>exact hWork
 rw [he] at hz
 exact ticks_join hz (ticks_one (show TM2.step (machine route) (FiniteFanout.cfg (some .done) none (fun j=>src (route j)) (wordsIndex src))=
   some (FiniteFanout.cfg none none (fun j=>src (route j)) (wordsIndex src)) from rfl))
end SharpSparseBases.Algorithm.Binary.PivotAllFanout
