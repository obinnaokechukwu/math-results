module
public import SharpSparseBases.AlgorithmMachineGridJobRouting
public import SharpSparseBases.AlgorithmMachineLocalAtomPrice
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open Turing ConditionalTM2
variable {d a R N:ℕ} {b:Fin d→ℕ}

theorem routed_rank_bound {K J:ℕ} (route:Fin J→Fin K) (digits:Fin K→ℕ)
    (hJ:0<J) (v:LocalRouteCopy.Reg) (U:ℕ) (hU:∀i,digits i≤U):
    let src:=fun i=>RowLookup.tokens (digits i)
    ∃ t≤J*(2*U+4)+1,
      Ticks (TM2.step (LocalRouteCopy.machine route)) t
        (LocalRouteCopy.cfg (some (LocalRouteCopy.firstPhase J)) v src (fun _=>[]))
        (LocalRouteCopy.cfg none none src (fun i=>RowLookup.tokens (digits (route i)))):=by
  dsimp only
  have hh:=routed_rank_copy route digits hJ v
  have hp:=LocalRoutedAtom.copy_price_bound route ⟨0,hJ⟩ (fun i=>RowLookup.tokens (digits i)) U (by intro i;simpa [RowLookup.tokens] using hU i)
  exact ⟨_,by simpa using hp,hh⟩

theorem raw_route_copy (x:∀i:Fin (1+1*(d+1)),Fin (blockRadix b R N 1 1 i))
    (v:LocalRouteCopy.Reg) (U:ℕ) (hU:∀i,(x i).val≤U):
    let q:Job (Fin R) (Fin N) b a:=.inl (rawRankEquiv b R N x)
    let src:=fun i=>RowLookup.tokens (x i).val
    ∃ t≤(d+2)*(2*U+4)+1,
      Ticks (TM2.step (LocalRouteCopy.machine (rawRoute d))) t
        (LocalRouteCopy.cfg (some (LocalRouteCopy.firstPhase (1*(d+2)))) v src (fun _=>[]))
        (LocalRouteCopy.cfg none none src (fun i=>RowLookup.tokens (cellRank q i))) :=by
  dsimp only
  obtain ⟨t,ht,h⟩:=routed_rank_bound (rawRoute d) (fun i=>(x i).val) (by omega) v U hU
  have he:(fun i=>RowLookup.tokens (x (rawRoute d i)).val)=
      (fun i=>RowLookup.tokens (cellRank (a:=a) (.inl (rawRankEquiv b R N x)) i)):=by funext i;rw [rawRoute_exact x i]
  rw [he] at h
  exact ⟨t,by simpa using ht,h⟩

theorem within_route_copy (x:∀i:Fin (1+2*(d+1)),Fin (blockRadix b R N 1 2 i))
    (v:LocalRouteCopy.Reg) (U:ℕ) (hU:∀i,(x i).val≤U):
    let q:Job (Fin R) (Fin N) b a:=.inr (.inl (withinRankEquiv b R N x))
    let src:=fun i=>RowLookup.tokens (x i).val
    ∃ t≤2*(d+2)*(2*U+4)+1,
      Ticks (TM2.step (LocalRouteCopy.machine (withinRoute d))) t
        (LocalRouteCopy.cfg (some (LocalRouteCopy.firstPhase (2*(d+2)))) v src (fun _=>[]))
        (LocalRouteCopy.cfg none none src (fun i=>RowLookup.tokens (cellRank q i))) :=by
  dsimp only
  obtain ⟨t,ht,h⟩:=routed_rank_bound (withinRoute d) (fun i=>(x i).val) (by omega) v U hU
  have he:(fun i=>RowLookup.tokens (x (withinRoute d i)).val)=
      (fun i=>RowLookup.tokens (cellRank (a:=a) (.inr (.inl (withinRankEquiv b R N x))) i)):=by funext i;rw [withinRoute_exact x i]
  rw [he] at h
  exact ⟨t,ht,h⟩

theorem cross_route_copy (x:∀i:Fin (2+a*(d+(d+1))),Fin (rankedBlockRadix (crossRadix b N) R 2 a i))
    (i:Fin d) (ha:0<a) (v:LocalRouteCopy.Reg) (U:ℕ) (hU:∀i,(x i).val≤U):
    let z:=crossRankEquiv b R N a x
    let q:Job (Fin R) (Fin N) b a:=.inr (.inr (z.1,z.2.1,i,z.2.2))
    let src:=fun i=>RowLookup.tokens (x i).val
    ∃ t≤a*2*(d+2)*(2*U+4)+1,
      Ticks (TM2.step (LocalRouteCopy.machine (crossRoute d a))) t
        (LocalRouteCopy.cfg (some (LocalRouteCopy.firstPhase ((a*2)*(d+2)))) v src (fun _=>[]))
        (LocalRouteCopy.cfg none none src (fun i=>RowLookup.tokens (cellRank q i))) :=by
  dsimp only
  obtain ⟨t,ht,h⟩:=routed_rank_bound (crossRoute d a) (fun i=>(x i).val) (by positivity) v U hU
  have he:(fun i=>RowLookup.tokens (x (crossRoute d a i)).val)=
      (fun c=>RowLookup.tokens (cellRank (.inr (.inr ((crossRankEquiv b R N a x).1,(crossRankEquiv b R N a x).2.1,i,(crossRankEquiv b R N a x).2.2))) c)):=by
    funext c;rw [crossRoute_exact x i c]
  rw [he] at h
  exact ⟨t,ht,h⟩

end SharpSparseBases.Algorithm.Binary.GridJobs
